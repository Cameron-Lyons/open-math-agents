"""Finite cross-checks of the search bounds, independent of the symbolic proof."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, groupby, product
from math import comb
from argparse import ArgumentParser

from frontier import loss, parameters, path, reconstruct, require, second_bounds


@lru_cache(None)
def potential(t, h):
    return sum(min(t, r) for r in range(2, h + 1))


def profile(H, F):
    """Top two terms in the binomial basis at the scale of H."""
    d, P, q, z, _ = parameters(H)
    Y = sum(F)
    require(Y <= H and all(x > 0 for x in F))
    if Y <= P:
        return 0, max(0, Y - q)
    t = min(Y - P, q + 2)
    return Y - P, Y - q - sum(potential(t, r) for r in F)


def terminal_pair(F, q):
    """At the scale of one fewer degree, for 0 <= sum(F) <= 2*q."""
    Y = sum(F)
    require(Y <= 2 * q)
    return max(Y - q, 0), max(Y - q // 2, 0) - sum(
        potential(max(Y - q, 0), r) for r in F)


def join(depth, *terms):
    a, b = map(sum, zip(*terms))
    return a, b - a * depth


def parts(n, top):
    if n == 0:
        yield ()
    for r in range(1, min(n, top) + 1):
        for rest in parts(n - r, r):
            yield (r,) + rest


def cuts(F):
    """One representative for permutations of equal blocks."""
    groups = []
    for r, group in groupby(F):
        count = len(list(group))
        groups.append(combinations_with_replacement(range(r + 1), count))
    for pieces in product(*groups):
        yield sum(pieces, ())


def audit_profiles(last):
    visits = Counter()
    for H in range(5, last + 1):
        d, P, q, z, _ = parameters(H)
        for F in parts(H, H):
            visits["profiles"] += 1
            a, b = profile(H, F)
            if len(F) == 2 and min(F) > q and z <= q + 1:
                b += 1
            for cut in cuts(F):
                A, B, M, pairs = [], [], [], []
                for h, p in zip(F, cut):
                    if p == h:
                        A.append(h)
                        M.append(h)
                    elif p == 0:
                        B.append(h)
                        M.append(h)
                    else:
                        M.extend((p, h - p))
                        pairs.append((p, h - p))
                if not pairs:
                    visits["no split"] += 1
                    if max(sum(A), sum(B)) > P:
                        continue
                    old = join(0, terminal_pair(A, q), terminal_pair(B, q))
                    require(old >= (a, b), H, F, A, B, old)
                    continue
                visits["split"] += 1
                old = join(1, profile(H, A), profile(H, B), profile(H, M))
                if old < (a, b):
                    visits["restriction"] += 1
                    alternatives = [old]
                    for x, y in pairs:
                        # The copy of x on mixed shares its column piece
                        # with y on the other pure answer, and conversely.
                        for r, s, group in ((x, y, B), (y, x, A)):
                            rest = M.copy()
                            rest.remove(r)
                            alternatives.append(join(1, profile(H, rest), profile(H, [s] + group)))
                    require(max(alternatives) >= (a, b), H, F, cut, old)
    print("Row profiles through", last, dict(visits))


def audit_openings(last):
    visits = Counter()
    for H in range(5, last + 1):
        d, P, q, z, first = parameters(H)
        lo, hi = second_bounds(H)
        t = min(z, q + 2)
        require(lo == H - q - t * H + (t - 1) ** 2 + 1 + (t - z) - int(z == q + 2))
        if z <= q + 1:
            require(lo == hi == q - z * P - z + 2)
        else:
            require(hi - lo == z - 2 + (z == q + 2))
        for j in range(1, H // 2 + 1):
            visits["first cuts"] += 1
            R = H - j
            m = profile(H, (R, j))
            if z <= q + 1 and j > q:
                m = (m[0], m[1] + 1)
            v = profile(H, (R,))
            if z <= q + 1 and R > P:
                # Apply the already established formula at the smaller size.
                v = R - P, second_bounds(R)[0]
            best = max(join(1, m), join(1, v, v))
            if best < (z, lo) or (best == (z, lo) and j < first):
                both = []
                for u in range(R // 2 + 1):
                    visits["second cuts"] += 1
                    if u == 0:
                        both.append(join(2, m, v))
                    else:
                        # Ignoring any further split of the small block
                        # can only make either profile estimate smaller.
                        a = profile(H, (R - u, u, j))
                        b = profile(H, (R - u, j))
                        c = profile(H, (R - u,))
                        both.append(max(join(2, a), join(2, b, c)))
                best = max(best, min(both))
            require(best >= (z, lo), H, j, best, lo)
            if z <= q + 1:
                exceptional = q >= 4 and z == q + 1 and j == q - 1
                attained = first <= j <= q or exceptional
                require((best == (z, lo)) == attained, H, j, best, lo)
                visits["admissible"] += int(attained)
    print("Opening checks through", last, dict(visits))


def coefficients(values, start):
    diffs = []
    while values:
        diffs.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    # Convert from binom(k-start,i) to binom(k,i) by Vandermonde.
    return tuple(sum(v * (-1)**(i-j) * comb(start+i-j-1, i-j)
                     for i, v in enumerate(diffs) if i >= j)
                 for j in range(len(diffs)))


def audit_constructions(last):
    visits = Counter()
    for H in range(5, last + 1):
        d, P, q, z, first = parameters(H)
        lo, hi = second_bounds(H)
        start = 16 * H**4
        span = list(range(first, max(q, first) + 1))
        if z == q + 1 and q >= 4:
            span.insert(0, q - 1)
        for j in span:
            visits["openings"] += 1
            chain = list(path(H, j))
            # Measure the second coefficient from actual old group sizes.
            raw = H - q - (H - 1) * z
            for s, X, Y, A, B in chain:
                a = sum(v - u for u, v in A)
                b = sum(v - u for u, v in B)
                require(s == len(A) + len(B) + 1)
                require(Y[0] == X[1] and a + b + Y[1] - X[0] == H)
                raw += max(0, a - q) + max(0, b - q)
            exceptional = j < z - 1
            require(raw + exceptional == hi)
            values = [loss(H, k, j) for k in range(start, start + d + 2)]
            c = coefficients(values, start)
            require(c[-3:] == (hi, z, 0), H, j, c)
            if H in (22, 23, 24, 25, 26, 32) and j == first:
                print("Attained polynomial", H, j, c[:-1])
            if H <= 32 or (H in (33, 37, 49, 50, 64) and j in (first, q - 1)):
                visits["reconstructions"] += 1
                a, cuts0 = reconstruct(H, start, j)
                require(a == values[0] and len(cuts0) == H - 1)
    print("Construction checks through", last, dict(visits))
    for H, k, j in [(22, 400, 5), (25, 400, 8), (25, 20000, 7), (32, 500, 15)]:
        x, plan = reconstruct(H, k, j)
        print("Example", H, k, j, "attained deficit", x, "selected deficit", plan[0][1][0][2])
    require(reconstruct(22, 400, 5)[0] == 5627132757)


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--profiles", type=int, default=17)
    args = arg.parse_args()
    require(args.profiles >= 5)
    audit_profiles(args.profiles)
    audit_openings(160)
    audit_constructions(64)
    print("All checks passed.")


if __name__ == "__main__":
    main()

