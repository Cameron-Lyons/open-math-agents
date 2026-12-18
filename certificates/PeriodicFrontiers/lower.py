"""Finite recurrence and simultaneous induction at arbitrary test budgets."""

from itertools import combinations_with_replacement, groupby, product

from common import (
    LOWER,
    ORDER,
    PERIOD,
    RULES,
    T,
    add,
    advance,
    check,
    coefficients,
    differences,
    goal,
    partitions,
    slack,
    target,
)
from weights import BASE, BOUNDS, bound
from corner import PAIR, START, pair_cost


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


def dominates(x, y, z, f):
    for j in range(ORDER + 1):
        if x[j] + y[j] + z[j] < f[j]:
            return False
    return True


# All allocations are used for just these three lists.
SPECIAL = {(9, 1, 1), (9, 1, 1, 1), (18, 5, 2)}


def eight(k):
    # Karpelevitch, arXiv:2611.09076v2, Theorem 1, for k >= 13.
    return 2 * k**2 - 16 * k + 44 - (k - 13) // 3


def series(limit, base):
    finite, tail = {}, {}
    count = total = 0
    for size in range(limit + 1):
        for h in sorted(partitions(size, size), key=len, reverse=True):
            actions = set()
            for p in row_choices(h):
                count += 1
                actions.add(children(h, p))
            total += len(actions)
            # A strict cut increases mixed length. Pure totals do not increase.
            # A reference to this same list uses only the preceding budget.
            v = finite[h] = [len(h) - int(1 in h)]
            costs = [(finite[a], finite[b], finite[m]) for a, b, m in actions]
            if h in SPECIAL:
                groups = [list(allocations(h, p)) for p in row_choices(h)]
                options = [
                    [(finite[a], finite[b], finite[m]) for a, b, m in group]
                    for group in groups
                ]
            for k in range(1, base + PERIOD * (ORDER + 1)):
                j = k - 1
                if h == (4,):
                    best = min(2 * finite[(3,)][j], finite[(2, 2)][j])
                elif h in SPECIAL:
                    best = min(
                        max(a[j] + b[j] + m[j] for a, b, m in group)
                        for group in options
                    )
                else:
                    best = min(a[j] + b[j] + m[j] for a, b, m in costs)
                if h == (8,) and k >= 13:
                    best = max(best, eight(k))
                if h in BOUNDS and k >= BASE:
                    best = max(best, bound(h, k))
                if h == PAIR and k >= START:
                    best = max(best, pair_cost(k))
                v.append(best)
            # For q in [0,5], the polynomial uses budget base+q+6x.
            f = tail[h] = [differences(v[base + q :: PERIOD]) for q in range(PERIOD)]
            for q in range(PERIOD):
                check(len(f[q]) == ORDER + 1 and f[q][0] == v[base + q])
            if h in BOUNDS or h == PAIR or h == (8,):
                check(base >= max(13, BASE, START))
                if h in BOUNDS:
                    cost = lambda k, z=h: bound(z, k)
                else:
                    cost = pair_cost if h == PAIR else eight
                for q in range(PERIOD):
                    check(f[q] == coefficients(cost, base + q), h, q)
                continue

            # For a step across the last residue, shift the target by one.
            targets = f[1:] + [advance(f[0])]
            if h in SPECIAL:
                for q, g in enumerate(targets):
                    for group in groups:
                        check(
                            any(
                                dominates(tail[a][q], tail[b][q], tail[m][q], g)
                                for a, b, m in group
                            ), h, q, g,
                        )
                print("All allocations", h, "cuts", len(groups), "base values",
                      [w[0] for w in f], flush=True)
                continue
            for a, b, m in actions:
                u, w, z = tail[a], tail[b], tail[m]
                for q, g in enumerate(targets):
                    if not dominates(u[q], w[q], z[q], g):
                        raise ValueError((h, a, b, m, q, g, u[q], w[q], z[q]))
    print(
        "Profiles",
        len(tail),
        "cuts",
        count,
        "distinct triples",
        total,
        "start",
        base,
        flush=True,
    )
    return finite, tail


def allocations(h, p):
    # Put the selected column piece on either reply where it occurs.
    # Do the same independently for the unselected piece in each block.
    options = []
    for r, x in zip(h, p):
        y = r - x
        group = []
        for i, j in product((0, 1), repeat=2):
            if (not x and (i or not j)) or (not y and (j or not i)):
                continue
            group.append((i * x, j * y, (1 - j) * x, (1 - i) * y))
        options.append(group)
    for pieces in product(*options):
        a, b, c, d = zip(*pieces)
        yield tuple(
            tuple(sorted((v for v in u if v), reverse=True)) for u in (a, b, c + d)
        )


def openings(finite, tail, h, proved):
    split = RULES[h][0]
    worst = []
    for k in range(LOWER[h], T + 2 + PERIOD):
        large = k >= T + 2
        g = target(h, k) if large else (goal(h, k), 0, 0, 0, 0)

        def price(z, depth, k=k, large=large):
            if large:
                a, p = divmod(k - depth - T, PERIOD)
                check(0 <= a <= 1)
                f = tail[z][p]
                return advance(f) if a else f
            return (finite[z][k - depth], 0, 0, 0, 0)

        other = []
        for j in range(h // 2 + 1):
            if j == split:
                d = slack(price((h - j, j), 1), g)
                check(min(d) >= 0 and (not large or not any(d)), h, k, j, d)
                continue
            # If one vector suffices, no second cut needs to be examined.
            m = (h - j, j) if j else (h,)
            w = price((h - j,), 1)
            cheap = [add(w, w), price(m, 1)]
            if h - j in proved and k - 1 >= LOWER[h - j]:
                r = h - j
                check(k - 1 >= LOWER[r])
                u = target(r, k - 1) if large else (goal(r, k - 1), 0, 0, 0, 0)
                cheap.append(add(u, u))

            def margin(v, g=g):
                d = slack(v, g)
                return d[0] if min(d) >= 0 else -1

            direct = max(map(margin, cheap))
            if direct > 0:
                other.append(direct)
                continue
            for p in row_choices(m):
                scores = [
                    margin(add(*(price(z, 2) for z in triple)))
                    for triple in allocations(m, p)
                ]
                check(max(scores) > 0, h, k, j, p, max(scores))
                other.append(max(scores))
        worst.append(min(other))
    print(
        "Lower",
        h,
        "from",
        LOWER[h],
        "off-split margins at least",
        min(worst[:-PERIOD]),
        "then",
        worst[-PERIOD:],
        flush=True,
    )


def lower_bounds():
    f, t = series(max(RULES), T)
    proved = set()
    for h in sorted(RULES):
        openings(f, t, h, proved)
        proved.add(h)


if __name__ == "__main__":
    lower_bounds()

