"""A polynomial deficit attained by a fixed pattern of row cuts.

Compute both coefficient bounds in the paper and a matching construction
through the first half of each dyadic interval, including the next size.
The construction also applies throughout the second half. In this range
its second coefficient is only an upper bound on the optimal deficit.
Python 3.9 or later, standard library only.
"""

from argparse import ArgumentParser
from functools import lru_cache
from math import comb


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def parameters(H, opening=None):
    require(H >= 5, "at least five rows")
    d = (H - 1).bit_length() - 1
    P = 1 << d
    q = P // 2
    z = H - P
    first = 2 if z == 2 else max(1, z - 1)
    j = first if opening is None else opening
    low = first - int(q >= 4 and z == q + 1)
    high = max(first, q)
    require(low <= j <= high, "supported openings", (low, high))
    return d, P, q, z, j


def second_bounds(H):
    _, _, q, z, _ = parameters(H)

    def value(t):
        return H - q - t * H + t * (t - 1) + 2 - z

    return value(min(z, q + 2)) - int(z == q + 2), value(min(z, q + 1))


def G(rank, t):
    require(rank > 0 and t >= 0)
    return sum(comb(t, i) for i in range((rank - 1).bit_length()))


def L(rows, t):
    return sum((rows - (1 << i)) * comb(t, i)
               for i in range((rows - 1).bit_length()))


def path(H, j):
    """Yield the successive cuts along the history consisting of ones.

    Row indices start at zero. Blocks are half-open intervals.
    The first child of the divided block goes with the old blocks in A.
    """
    _, _, q, z, j = parameters(H, j)
    X, Y = (0, j), (j, H)
    yield 1, X, Y, [], []
    forest = [X, Y]
    for s in range(2, H):
        forest.sort(key=lambda b: (b[0] - b[1], b[0]))
        lo, hi = forest.pop(0)
        h = hi - lo
        require(h >= 2 and len(forest) == s - 1)
        X, Y = (lo, lo + 1), (lo + 1, hi)
        exceptional = j < z - 1
        if exceptional:
            forest.sort(key=lambda u: u == (j, j + 1))
        wanted = z - 1 if z > q + 1 else min(q, H - h)
        used, end = 0, 0
        while used < wanted:
            a, b = forest[end]
            used += b - a
            end += 1
        require(used == wanted and (used >= z - 1 or (exceptional and s == 2)))
        A, B = forest[:end], forest[end:]
        require(all(b == a + 1 for a, b in B))
        yield s, X, Y, A, B
        forest.extend([X, Y])
    require(sorted(forest) == [(i, i + 1) for i in range(H)])


def loss(H, k, j=None):
    """Evaluate the deficit from the cut heights and the exceptional top-up."""
    d, P, q, z, j = parameters(H, j)
    require(k >= H - 1 + d)
    result = L(H, k - H + 1)
    exceptional = j < z - 1
    reserved = G(H, k - H + 1) if exceptional else 0
    for s, X, Y, _, _ in path(H, j):
        height = Y[1] - X[0]
        t = k - s - d
        result += (s - 1) * P * G(q, t)
        excess = max(0, z - min(height, q + 1)) if s > 1 else 0
        result += excess * comb(t, d - 1)
        if exceptional and s > 2:
            reserved += P * G(q, t) + int(height <= q) * comb(t, d - 1)
    if exceptional:
        result += max(0, loss(P + 1, k - 2) - reserved)
    return result


def reconstruct(H, k, opening=None):
    """Compute the actual charges of all main-path pieces backwards.

    Return the attained loss and a list of cuts. Each cut gives the
    selected rows and the two column deficits in every block.
    Capacities and the reserves for the two pure replies are checked
    directly, so a budget below the uniform bound can also succeed.
    """
    d, P, q, z, j = parameters(H, opening)
    w = k - H + 1
    special = int(j < z - 1)
    rounds = (2 * P + z - special - 1) // (z - special)
    N = (H - special) * rounds
    require(w >= N, "increase the test budget", k)
    require(w - N >= 0 and k - H + 1 >= d)

    @lru_cache(None)
    def rankcost(i, t):
        return G(i, t)

    def cap(x, t):
        require(x >= 0 and t >= 0)
        require(x.bit_length() <= t or (x.bit_length() == t + 1 and x == 1 << t),
                "capacity", t, x)
        return x

    # In the exceptional case the detached singleton always receives
    # the last pure rank. The other rows rotate through the other slots.
    rows = [i for i in range(H) if not special or i != j]
    order = [j] + rows if special else rows
    charges = [0] * H
    for r, i in enumerate(order):
        charges[i] = rankcost(H - r, w - N)
    require(sum(charges) == L(H, w - N))
    a, b = H // 2, H - H // 2
    ranks = [*range(1, a + 1), *range(1, b + 1)]
    if special:
        reserved_rank = ranks.pop()
    for u in range(N - 1, -1, -1):
        t = w - 1 - u
        if special:
            charges[j] = cap(charges[j] + rankcost(reserved_rank, t), t + 1)
        for pos, i in enumerate(rows):
            slot = ranks[(pos + u) % len(rows)]
            charges[i] = cap(charges[i] + rankcost(slot, t), t + 1)
        require(sum(charges) == L(H, t + 1))
    require(min(charges) >= P * G(P, k), "insufficient individual reserve", k)
    pieces = {(i, i + 1): value for i, value in enumerate(charges)}

    def labelled(blocks, v, extra):
        # The old rows use the initial ranks. Only the complementary
        # word of the appropriate row needs the higher price.
        require(sum(b - a for a, b in blocks) + extra <= P)
        t = v - d
        lower = rankcost(q, t)
        out, rank = {}, 0
        for u in blocks:
            a, b = u
            price = (P - b + a) * lower
            for _ in range(b - a):
                rank += 1
                price += max(lower, rankcost(rank, t))
            out[u] = cap(price, v)
        return out

    def opening_price(h, v):
        bits = (h - 1).bit_length()
        if not bits:
            return 0
        n = 1 << bits
        t = v - bits
        return n * G(n // 2, t) + (h - n // 2) * comb(t, bits - 1)

    cuts = []
    for s, X, Y, A, B in reversed(list(path(H, j))):
        v = k - s
        left, right = pieces.pop(X), pieces.pop(Y)
        if special and s == 2:
            require(not B and X == (j, j + 1) and Y[1] - Y[0] == P + 1)
            additional, _ = reconstruct(P + 1, v, 1)
            left = cap(max(left, additional), v)
        u = X[0], Y[1]
        # In the block that splits, all selected columns are paired
        # with the unselected row part on the mixed reply.
        row = [(u, X, right, left)]
        if s == 1:
            require(right >= opening_price(j, v), "small pure child", right)
            require(left >= opening_price(H - j, v), "large pure child", left)
        else:
            need = P * G(P, v - d)
            require(left >= need and right >= need)
            for group, extra, selected in ((A, X, True), (B, Y, False)):
                if special and s == 2 and not selected:
                    require(not group)
                    continue
                prices = labelled(group, v, extra[1] - extra[0])
                for block, fee in prices.items():
                    old = pieces[block]
                    args = (block, fee, old) if selected else (None, old, fee)
                    row.append((block, *args))
                    pieces[block] = cap(old + fee, v + 1)
        pieces[u] = cap(left + right, v + 1)
        require(len(pieces) == s == len(row))
        require(all(0 <= a <= b <= H for (a, b) in pieces))
        cuts.append((s, tuple(sorted(row))))
    value = pieces[(0, H)]
    require(value == loss(H, k, j), "rank sum and construction disagree")
    return value, list(reversed(cuts))


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("rows", type=int)
    arg.add_argument("tests", type=int)
    arg.add_argument("--opening", type=int)
    arg.add_argument("--path", action="store_true", help="print all main-path cuts")
    args = arg.parse_args()
    H, k = args.rows, args.tests
    d, P, q, z, j = parameters(H, args.opening)
    cost, cuts = reconstruct(H, k, j)
    print("Rows", H, "tests", k, "opening", j, "+", H - j)
    lo, hi = second_bounds(H)
    print("Leading coefficient", (d, z))
    print("Bounds at degree", d - 1, lo, hi)
    print("Attained width", f"2^{k} - {cost}")
    selected = cuts[0][1][0][2]
    print("First test selects", j, "rows and", f"2^{k-1} - {selected}", "columns")
    if args.path:
        print("row intervals are half-open and start at 0")
        print("step, block, selected rows, selected deficit, unselected deficit")
        for s, plan in cuts:
            for entry in plan:
                print(s, *entry)


if __name__ == "__main__":
    main()

