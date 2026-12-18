"""Finite arithmetic in the uniform lower bound for five extra rows.

Run python3 -B gains.py. The reduction of the infinite index ranges to
these checks and the two uses of Pascal's identity are in the proof.
No external tables or libraries are used.
"""

from functools import lru_cache
from itertools import product


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def partitions(n, cap=12):
    """Nonincreasing positive parts. The only partition of zero is ()."""
    if not n:
        yield ()
    for a in range(1, min(n, cap) + 1):
        for rest in partitions(n - a, a):
            yield (a,) + rest


def ordered(xs):
    return tuple(sorted((a for a in xs if a), reverse=True))


def transitions(h):
    rows = set()
    for u in product(*(range(a + 1) for a in h)):
        v = tuple(r - a for r, a in zip(h, u))
        left = ordered(a for a, b in zip(u, v) if b == 0)
        right = ordered(b for a, b in zip(u, v) if a == 0)
        rows.add((ordered(u + v), min(left, right), max(left, right)))
    return rows


@lru_cache(None)
def shifts(z, c, e, n):
    """The multiset of delays in A. e is excess outside a largest block,
    n the number of nonstars. z above 5 has the same bonus as 5.
    """
    if c == 0 or z <= 2:
        return ()
    out = [c] * (n >= 3)
    if z == 3:
        out += [c] + [1] * (e >= 1)
    elif z == 4:
        out += [c, c] + [c - 1] * (c >= 2)
        if e >= 1:
            out += [c] + [1] * (c >= 3)
        if e >= 2:
            out += [2] * (c >= 4)
    else:
        out += [c] * 3 + [c - 1] * (2 * (c >= 2)) + [c - 2] * (c >= 3)
        if e >= 1:
            out += [c] + [c - 1] * (c >= 3) + [1] * (c >= 4)
        if e >= 2:
            out += [c - 1] * (c >= 4) + [2] * (c >= 5)
        if e >= 3:
            out += [3] * (c >= 6)
    require(all(1 <= d <= c for d in out))
    return tuple(out)


def linear_cases():
    states = {h: transitions(h) for hgt in range(13) for h in partitions(hgt)}
    table = {h: len(h) - int(1 in h) for h in states}
    count = 0
    for k in range(9):
        if k:
            table = {
                h: min(table[m] + table[a] + table[b] for m, a, b in cuts)
                for h, cuts in states.items()
            }
        for h, bound in table.items():
            if sum(h) < 5:
                continue
            s = len(h)
            c = sum(h) - s
            e = c - h[0] + 1
            n = s - h.count(1)
            base = s - 1 + min(k, c) + (sum(h) - 2) * max(0, k - c)
            extra = sum(i <= k for i in shifts(sum(h) - 2, c, e, n))
            require(bound >= base + extra, h, k, bound, base, extra)
            count += 1
    print(
        "Linear base",
        len(states),
        "profiles,",
        sum(map(len, states.values())),
        "transitions,",
        count,
        "comparisons",
    )


def prefixes(d, *context):
    total = 0
    for j, a in enumerate(d, 1):
        total += a
        require(total >= 0, *context, d, j)


def outside(p):
    return sum(p) - max(p, default=0)


def no_split(z):
    count = copies = 0
    for f in range(3):
        for g in range(f, 10):
            for x, y, u in product(partitions(f), partitions(g), range(z + 1)):
                w = z - u
                f1 = shifts(u, f, outside(x), len(x))
                f2 = shifts(w, g, outside(y), len(y))
                c = f + g
                target = shifts(z, c, outside(x + y), len(x + y))
                d = [
                    (i <= f)
                    - (i > g)
                    + u * (i > f)
                    + w * (i > g)
                    + f1.count(i)
                    + f2.count(i)
                    - target.count(i)
                    for i in range(1, c + 1)
                ]
                prefixes(d, z, x, y, u)
                if g == 9:
                    require(d[3] >= 0, z, x, y, u)
                    copies += 1
                count += 1
    return count, copies


def split(z):
    count = copies = 0
    for j in range(1, z - 1):
        for f, r in product(range(10), range(j, 10)):
            for x, y in product(partitions(f), partitions(r)):
                if len(y) != j:
                    continue
                c = f + r
                e = outside(x + y)
                mixed_e = c - j - max(max(x, default=0), y[0] - 1)
                # If r > j at least one split block leaves a nonstar.
                mixed_n = len(x) + (r > j)
                pos = [0] * (j - 1)
                pos += [c - i for i in range(1, j) for _ in range(z - 1)]
                pos += shifts(z, c - j, mixed_e, mixed_n)
                neg = [i - 1 for i in shifts(z, c, e, len(x) + j)]
                # The pure profiles contribute b_0 - b_f plus the
                # excess-row bound and, in one case, a_f.
                pos += [0] + [f] * max(0, z - r - j)
                neg += [f]
                extra = z == 5 and r + j == 2 and f > 0
                require(len(pos) >= len(neg), z, x, y)
                d = [
                    sum(i > a for a in pos)
                    - sum(i > a for a in neg)
                    + (extra and i == f)
                    for i in range(1, c + 1)
                ]
                prefixes(d, z, x, y)
                if f == 9:
                    require(d[3] >= 0, z, x, y, d)
                    copies += 1
                if r == 9:
                    require(d[c - 6] >= 0, z, x, y, d)
                    copies += 1
                count += 1
    return count, copies


if __name__ == "__main__":
    linear_cases()
    for z in (3, 4, 5):
        a, b = no_split(z)
        c, d = split(z)
        print("z =", z, "no split", a, "split", c, "extension checks", b + d)
    print("All lower-bound checks passed.")
