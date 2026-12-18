"""Finite recurrence and simultaneous induction at arbitrary test budgets."""

from itertools import combinations_with_replacement, groupby, product

from common import (
    LOWER,
    ORDER,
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
            for k in range(1, base + 2 * ORDER + 2):
                j = k - 1
                if h == (4,):
                    best = min(2 * finite[(3,)][j], finite[(2, 2)][j])
                else:
                    best = min(a[j] + b[j] + m[j] for a, b, m in costs)
                if h in BOUNDS and k >= BASE:
                    best = max(best, bound(h, k))
                v.append(best)
            # For q=0,1, the polynomial uses budget base+q+2x.
            f = tail[h] = [differences(v[base + q :: 2]) for q in (0, 1)]
            for q in (0, 1):
                check(f[q][0] == v[base + q])
            if h in BOUNDS:
                check(base >= BASE)
                for q in (0, 1):
                    check(f[q] == coefficients(lambda k, h=h: bound(h, k), base + q))
                continue
            # If children use base+2x, target base+1+2x.
            # If children use base+1+2x, target base+2(x+1).
            odd, even = f[1], advance(f[0])
            for a, b, m in actions:
                u, w, z = tail[a], tail[b], tail[m]
                if not (
                    dominates(u[0], w[0], z[0], odd)
                    and dominates(u[1], w[1], z[1], even)
                ):
                    raise ValueError((h, a, b, m, odd, even, u, w, z))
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


def openings(finite, tail, h):
    split = RULES[h][0]
    worst = []
    for k in range(LOWER[h], T + 4):
        large = k >= T + 2
        g = target(h, k) if large else (goal(h, k), 0, 0, 0, 0)

        def price(z, depth, k=k, large=large):
            if large:
                a, p = divmod(k - depth - T, 2)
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
        min(worst[:-2]),
        "then",
        worst[-2:],
        flush=True,
    )


if __name__ == "__main__":
    f, t = series(max(RULES), T)
    for h in RULES:
        openings(f, t, h)
