"""An integer-only upper bound on searchable width, for every k >= 33."""

from itertools import combinations_with_replacement, groupby, product
from math import comb

T = 100
ORDER = 4


def check(test, *detail):
    if not test:
        raise ValueError(detail)


def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b - a for a, b in zip(v, v[1:])]
    return tuple(out)


def coefficients(f, base):
    return differences([f(base + j) for j in range(ORDER + 1)])


# Smaller side of the first cut and the polynomial in C(k,i), i = 0,...,4.
RULES = {
    17: (1, (313, -111, 33, -7, 1)),
    18: (2, (5926, -1183, 194, -24, 2)),
    19: (2, (10942, -2170, 348, -41, 3)),
    20: (3, (16718, -3258, 510, -58, 4)),
    21: (4, (22502, -4347, 672, -75, 5)),
}
LOWER = 33


def goal(h, k):
    return sum(c * comb(k, i) for i, c in enumerate(RULES[h][1]))


def target(h, base):
    return coefficients(lambda k: goal(h, k), base)


def advance(a):
    return tuple(x + y for x, y in zip(a, a[1:] + (0,)))


def slack(a, b):
    check(len(a) == len(b) == ORDER + 1)
    return tuple(x - y for x, y in zip(a, b))


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def partitions(n, cap):
    if n == 0:
        yield ()
    for r in range(1, min(n, cap) + 1):
        for tail in partitions(n - r, r):
            yield (r,) + tail


def row_choices(h):
    """Nondecreasing counts within each group of equal heights.

    Complementing all counts at once exchanges the two pure answers.
    Sort those counts in each group again before comparing representatives.
    """
    groups = []
    for r, it in groupby(h):
        n = len(list(it))
        groups.append(
            [
                (p, tuple(r - u for u in reversed(p)))
                for p in combinations_with_replacement(range(r + 1), n)
            ]
        )
    for blocks in product(*groups):
        p = tuple(v for v, _ in blocks)
        q = tuple(v for _, v in blocks)
        if p <= q:
            yield sum(p, ())


def children(h, p):
    """Heights used for the once-only deficit charge."""
    a, b, m = [], [], []
    for r, u in zip(h, p):
        v = r - u
        if u:
            m.append(u)
        else:
            b.append(r)
        if v:
            m.append(v)
        else:
            a.append(r)
    return tuple(a), tuple(b), tuple(sorted(m, reverse=True))


def prove_series():
    finite = {}
    tail = {}
    total = 0
    choices = 0
    # Every strict cut produces a longer mixed list and two smaller pure totals.
    for size in range(22):
        for h in sorted(partitions(size, size), key=len, reverse=True):
            actions = set()
            for p in row_choices(h):
                choices += 1
                actions.add(children(h, p))
            # The dynamic program uses each distinct triple just once.
            total += len(actions)
            v = [len(h) - int(1 in h)]
            candidates = []
            delay = []
            for a, b, m in actions:
                if m == h:
                    delay.append((a, b))
                else:
                    candidates.append((finite[a], finite[b], finite[m]))
            # The only appearance of this profile on the right uses t-1.
            finite[h] = v
            for t in range(1, T + ORDER + 1):
                j = t - 1
                best = min(v[j] + finite[a][j] + finite[b][j] for a, b in delay)
                for x, y, z in candidates:
                    best = min(best, x[j] + y[j] + z[j])
                if h == (4,):
                    # At least three rows on one side, or exactly two on each.
                    best = min(2 * finite[(3,)][j], finite[(2, 2)][j])
                v.append(best)
            # A candidate polynomial is inferred from five samples. It is
            # justified by the inequalities below, independently of the fit.
            f = differences(v[T:])
            tail[h] = f
            check(f[0] == v[T])
            if h == (4,):
                for price in (add(tail[(3,)], tail[(3,)]), tail[(2, 2)]):
                    check(min(slack(price, advance(f))) >= 0)
                continue
            for a, b, m in actions:
                margin = slack(add(tail[a], tail[b], tail[m]), advance(f))
                check(min(margin) >= 0, h, a, b, m, margin)
    print(
        "Profiles",
        len(tail),
        "cuts",
        choices,
        "distinct triples across profiles",
        total,
    )
    return finite, tail


def openings(finite, tail):
    """Prove a strict penalty away from each designated first split.

    At k = 102+x use a five-term vector. At each smaller k use one
    constant followed by four zeros. The same comparisons then apply.
    """
    for h, (split, _) in RULES.items():
        worst = []
        for k in range(LOWER, T + 3):
            use_tail = k == T + 2
            g = target(h, k) if use_tail else (goal(h, k), 0, 0, 0, 0)

            def price(z, depth, k=k, use_tail=use_tail):
                check(depth in (1, 2))
                if use_tail:
                    return advance(tail[z]) if depth == 1 else tail[z]
                return (finite[z][k - depth], 0, 0, 0, 0)

            margins = []
            for j in range(h // 2 + 1):
                if (h, j) == (21, 3):
                    # For each second cut choose a valid way to charge
                    # each column piece once. Complement symmetry is global.
                    prices = []
                    for p in row_choices((18, 3)):
                        if p in ((1, 0), (1, 3)):
                            lists = ((17, 3), (17,), (3,))
                        else:
                            lists = children((18, 3), p)
                        prices.append(add(*(price(z, 2) for z in lists)))
                    check(len(prices) == 38)
                elif j < split:
                    # Both pieces can be restricted to the larger row group.
                    w = price((h - j,), 1)
                    prices = [add(w, w)]
                else:
                    prices = [price((h - j, j), 1)]
                for cost in prices:
                    d = slack(cost, g)
                    check(min(d) >= 0 and d[0] >= int(j != split), h, k, j, d)
                    if j != split:
                        margins.append(d[0])
                    elif use_tail:
                        check(not any(d), h, k, j, d)
            worst.append(min(margins))
        print(
            "Lower",
            h,
            "target at",
            T + 2,
            g,
            "smallest off-split margins",
            min(worst[:-1]),
            "finite and",
            worst[-1],
            "on the tail",
        )


if __name__ == "__main__":
    openings(*prove_series())
