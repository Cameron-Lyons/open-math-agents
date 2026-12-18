"""Two units of weight per deficit suffice for the small auxiliary bounds."""

from itertools import product
from math import comb

from common import advance, check, differences, partitions

BASE = 24
STEPS = 2

# Each triple is in the basis 1, k, C(k,2).
BOUNDS = {
    (4,): (-2, 2, 0),
    (5, 1, 1): (19, -6, 3),
    (5, 1, 1, 1): (22, -7, 4),  # add floor((k-2)/2)
    (6,): (21, -6, 2),
    (6, 1): (23, -8, 3),
    (6, 1, 1): (30, -10, 4),
    (7,): (37, -11, 3),
}


def bound(h, k):
    a, b, c = BOUNDS[h]
    price = a + b * k + c * comb(k, 2)
    if h == (5, 1, 1, 1):
        price += (k - 2) // 2
    return price


def ordered(seq):
    return tuple(sorted(((r, w) for r, w in seq if r and w), reverse=True))


def profiles():
    for m in range(9):
        for h in partitions(m, m):
            # The second layer is a submultiset of heights.
            seen = set()
            for w in product((1, 2), repeat=len(h)):
                t = ordered(zip(h, w))
                if t not in seen:
                    seen.add(t)
                    yield t


def layers(z):
    a = tuple((r, 1) for r, w in z)
    b = tuple((r, 1) for r, w in z if w == 2)
    return a, b


def allocations(r, w, p):
    # Column deficits u (selected) and v (other) each have w units.
    # Give i units of u to reply 2, j of v to reply 0.
    q = r - p
    for i in range(w + 1):
        if (p == 0 and i) or (q == 0 and i != w):
            continue
        for j in range(w + 1):
            if (q == 0 and j) or (p == 0 and j != w):
                continue
            yield (p, i), (q, j), (p, w - j), (q, w - i)


def actions(z):
    # Enumerate every ordered row choice, even at repeated heights.
    for cut in product(*(range(r + 1) for r, w in z)):
        parts = [list(allocations(r, w, p)) for (r, w), p in zip(z, cut)]
        choices = set()
        for pick in product(*parts):
            a, b, m, n = zip(*pick)
            choices.add((ordered(a), ordered(b), ordered(m + n)))
        yield tuple(choices)


def forest(z, k):
    cost = 0
    for group in layers(z):
        n = len(group)
        cost += sum(max(n - 2**i, 0) * comb(k, i) for i in range(3))
    return cost


def certify():
    states = list(profiles())
    stars = [z for z in states if all(r == 1 for r, w in z)]
    cuts = {z: list(actions(z)) for z in states if z not in stars}
    ones = [z for z in cuts if all(w == 1 for r, w in z)]
    double = {z: tuple((r, 2) for r, w in z) for z in ones}
    values = {}
    for z in states:
        # At most one nonempty block, necessarily a star of width one.
        values[z] = [sum(w for r, w in z) - max([0] + [w for r, w in z if r == 1])]
    for k in range(1, BASE + 2 * (STEPS + 1)):
        i = k - 1
        for z in stars:
            values[z].append(forest(z, k))
        for z, options in cuts.items():
            x = min(
                max(values[a][i] + values[b][i] + values[c][i] for a, b, c in group)
                for group in options
            )
            values[z].append(x)
        # Divide a uniform weight-two inequality, rounding upward.
        for z in ones:
            row = values[z]
            row[k] = max(row[k], (values[double[z]][k] + 1) // 2)
        # The two layers refer only to uniform weight-one bounds.
        for z in cuts:
            a, b = layers(z)
            row = values[z]
            row[k] = max(row[k], values[a][k] + values[b][k])

    series = {
        z: [differences(values[z][BASE + p :: 2]) for p in (0, 1)] for z in states
    }
    for z in states:
        for p in (0, 1):
            check(series[z][p][0] == values[z][BASE + p])
    for z in stars:
        # Up to eight stars the displayed loss has degree at most two.
        for p in (0, 1):
            check(
                series[z][p]
                == differences([forest(z, BASE + p + 2 * j) for j in range(3)])
            )

    for p in (0, 1):
        child = {z: series[z][p] for z in states}
        parent = {z: (series[z][1] if not p else advance(series[z][0])) for z in states}

        def direct(z, target, child=child):
            for group in cuts[z]:
                if not any(
                    all(
                        child[a][j] + child[b][j] + child[c][j] >= target[j]
                        for j in range(3)
                    )
                    for a, b, c in group
                ):
                    return False
            return True

        # Prove the unit prices first, without using any at the new budget.
        for z in ones:
            g = parent[z]
            twice = (2 * g[0] - 1, 2 * g[1], 2 * g[2])
            check(direct(z, g) or direct(double[z], twice), z, p, g)
        for z in cuts:
            if z in ones:
                continue
            a, b = layers(z)
            g = parent[z]
            projected = all(x + y >= t for x, y, t in zip(parent[a], parent[b], g))
            check(projected or direct(z, g), z, p, g)

    for h in BOUNDS:
        z = tuple((r, 1) for r in h)
        for p in (0, 1):
            check(
                series[z][p]
                == differences([bound(h, BASE + p + 2 * j) for j in range(3)]),
                h,
            )
    print(
        "Weighted profiles",
        len(states),
        "cuts",
        sum(map(len, cuts.values())),
        "allocations after sorting",
        sum(len(g) for x in cuts.values() for g in x),
    )
    print("Auxiliary bounds", len(BOUNDS), "from", BASE, flush=True)
    return series


if __name__ == "__main__":
    certify()

