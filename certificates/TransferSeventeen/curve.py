"""Check the polynomial upper and lower certificates on entire infinite intervals."""

import json
from collections import Counter
from itertools import combinations
from math import comb

from core import ROOT, ensure, known, loss, project, relaxed

# k = first + x. Entries multiply 1, x, C(x,2), C(x,3).
START = {9: 48, 10: 36, 11: 48, 12: 38, 13: 34, 14: 48, 15: 48, 16: 48}
RULE = {
    10: (8600, 886, 60, 2),
    11: (32809, 2480, 123, 3),
    12: (17990, 1828, 122, 4),
    13: (14285, 1686, 131, 5),
    14: (64171, 4885, 244, 6),
    15: (77165, 5805, 291, 7),
    16: (96163, 7327, 366, 9),
}
FILE = {
    10: "ten",
    11: "eleven",
    12: "twelve",
    13: "thirteen",
    14: "fourteen",
    15: "fifteen",
    16: "sixteen",
}
ZERO = (0, 0, 0, 0)


def poly(r, t):
    if r == 9:
        return t + comb(t - 2, 2) + comb(t - 4, 3)
    x = t - START[r]
    ensure(x >= 0)
    return sum(c * comb(x, j) for j, c in enumerate(RULE[r]))


def newton(f, size=4):
    v = [f(j) for j in range(size)]
    out = []
    while v:
        out.append(v[0])
        v = [v[j + 1] - v[j] for j in range(len(v) - 1)]
    return tuple(out)


def add(*xs):
    return tuple(sum(q) for q in zip(*xs)) if xs else ZERO


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b))


def advance(a):
    return add(a, a[1:] + (0,))


def dominates(a, b):
    ensure(len(a) == len(b) and len(a) in (4, 5) and min(subtract(a, b)) >= 0, a, b)


def vector(x):
    ensure(len(x) == 4 and all(type(q) == int for q in x))
    return tuple(x)


def profiles(n, cap):
    if n == 0:
        yield ()
    for r in range(1, min(n, cap) + 1):
        for h in profiles(n - r, r):
            yield (r,) + h


def first_split(r, j, T, proposed):
    k0 = START[r]
    # A first split sends both column pieces to a block
    # on r-j rows, in different answers. On a genuine split
    # both pieces also occur in a single mixed answer.
    g = (r - j,)
    b = (r - j, j) if j else (r,)

    def costs(t):
        return 2 * relaxed(t, g), relaxed(t, b)

    margin = int(r == 10 and j != 2)
    for k in range(k0, T + 1):
        ensure(max(costs(k - 1)) >= poly(r, k) + margin, r, j, k)
    shift = max(0, k0 - T - 1)
    a = newton(
        lambda x: 2 * sum(c * comb(x + shift, i) for i, c in enumerate(proposed[g]))
    )
    v = newton(lambda x: sum(c * comb(x + shift, i) for i, c in enumerate(proposed[b])))
    needed = newton(lambda x: poly(r, T + 1 + shift + x) + margin)
    ensure(any(min(subtract(w, needed)) >= 0 for w in (a, v)), r, j, a, v, needed)


def lower(max_height=12):
    # A profile polynomial is a proposed lower bound, not an assumption
    # of polynomiality. At x = 0 we use the exact relaxed induction.
    T = 40
    proposed = {
        h: newton(lambda i, h=h: relaxed(T + i, h), 5 if max_height == 17 else 4)
        for n in range(max_height + 1)
        for h in profiles(n, n)
    }
    count = 0
    for h, p in proposed.items():
        ensure(p[0] == relaxed(T, h))
        if sum(h) <= 16:
            ensure(len(p) == 4 or p[4] == 0)
        for options in project(h):
            dominates(add(*(proposed[g] for g in options)), advance(p))
            count += 1
    print(len(proposed), "profiles and", count, "polynomial transitions")
    for r in range(9, 13):
        for j in range(r // 2 + 1):
            first_split(r, j, T, proposed)
        print("All first divisions covered at", r, "rows from", START[r], "tests")
    return proposed


def certificate(r, start):
    """Check a polynomial action at each internal node, following all three answers."""
    step = 3 if r == 9 else 1
    full = newton(lambda x: poly(r, start + step * x))
    raw = json.loads(
        (
            ROOT / "formulas" / (f"nine-{start}.json" if r == 9 else FILE[r] + ".json")
        ).read_text()
    )
    if r == 10:
        ensure(raw[0][0] == 2)
    sequence = iter(raw) if r > 9 else None
    counts = Counter()
    depths = []

    def visit(t, requested, node=None):
        depths.append(t)
        ensure(t >= 14 and max(full) < (1 << t), r, start, t, full)
        blocks = requested
        if node is not None:
            blocks = [(h, vector(d)) for h, d in node[0]]
            ensure(sorted(blocks) == sorted(requested), t, blocks, requested)
        ensure(sum(h for h, d in blocks) <= r)
        for h, d in blocks:
            ensure(type(h) == int and h >= 1)
            dominates(full, d)
            dominates(d, ZERO)
        if node is not None and node[1] == "restrict":
            counts["restrictions"] += 1
            sub = [(h, vector(d)) for h, d in node[2][0]]
            ensure(len(sub) == len(blocks))
            for (a, large), (b, small) in zip(blocks, sub):
                ensure(a == b)
                dominates(large, small)
            visit(t, sub, node[2])
            return
        if node is not None:
            ensure(node[1] in ("query", "end"))
        forest = all(h == 1 for h, d in blocks)
        single = len(blocks) == 1 and blocks[0][0] <= (10 if r >= 14 else 9)
        if (node is not None and node[1] == "end") or (
            node is None and (single or forest)
        ):
            if forest:
                counts["forests"] += 1
                for j in range(1, len(blocks) + 1):
                    need = newton(lambda x, j=j: loss(j, t + step * x))
                    for sub in combinations(blocks, j):
                        dominates(add(*(d for h, d in sub)), need)
                        counts["subsets"] += 1
                return
            ensure(single, t, blocks)
            h, d = blocks[0]
            if h == 10:
                ensure(r >= 14 and t >= START[10] and step == 1)
                need = newton(lambda x: poly(10, t + x))
            elif h == 9:
                # At t = 33,...,47 use the finite nine-row records.
                # At t >= 48 use the three certificates checked here.
                ensure(r > 9 and t >= 33 and step == 1)
                bonus = 97 if t < 37 else 95 if t < 47 else 1 if t == 47 else 0
                for v in range(t, 48):
                    ensure(int(NINE[str(v)][1][0]) <= poly(9, v) + bonus)
                need = newton(lambda x: poly(9, t + x) + bonus)
            elif h == 8 and step == 1:
                # Dropping the nonpositive floor correction gives a
                # sufficient quadratic on all residues.
                need = newton(lambda x: 2 * (t + x) ** 2 - 16 * (t + x) + 44)
            else:
                # If h = 8, step = 3 keeps a single residue.
                need = newton(lambda x: (1 << (t + step * x)) - known(h, t + step * x))
            dominates(d, need)
            counts["rectangles"] += 1
            return
        if node is not None:
            ensure(node[1] == "query" and len(node) == 5 and len(node[4]) == 3)
            ensure(len(node[2]) == len(node[3]) == len(blocks))
            instructions = iter(zip(node[2], node[3]))
        else:
            instructions = sequence
        children = [[], [], []]
        counts["tests"] += 1
        for h, d in blocks:
            a, left = next(instructions)
            ensure(type(a) == int and 0 <= a <= h)
            left = vector(left)
            right = subtract(d, left)
            dominates(left, ZERO)
            dominates(right, ZERO)
            if a:
                children[2].append((a, left))
                children[1].append((a, right))
            if a < h:
                children[1].append((h - a, left))
                children[0].append((h - a, right))
        for j in (2, 1, 0):
            visit(t - 1, children[j], node[4][j] if node is not None else None)

    visit(start, [(r, full)], raw if r == 9 else None)
    if sequence is not None:
        ensure(not list(sequence))
    print(
        "Polynomial strategy",
        r,
        start,
        "step",
        step,
        "minimum remaining",
        min(depths),
        dict(counts),
    )
    return counts


NINE = json.loads((ROOT / "plans" / "nine-rows.json").read_text())


def check_series(max_height=12):
    proposed = lower(max_height)
    for k in (48, 49, 50):
        certificate(9, k)
    for r in range(10, max(13, max_height)):
        certificate(r, START[r])
    return proposed


if __name__ == "__main__":
    check_series()
