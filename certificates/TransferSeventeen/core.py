"""Input tables, star bounds and the projection recurrence on row counts.

The widths through eight rows use arXiv:2611.09076v2, Supplement S1.
The rectangular input through nine tests is identified in the paper.
"""

from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def ensure(test, *args):
    if not test:
        raise ArithmeticError(args)


def key(items):
    return tuple(sorted(items, reverse=True))


def tables():
    result = []
    for i, line in enumerate((ROOT / "bounds.txt").read_text().splitlines()):
        k, n, *widths = map(int, line.split())
        ensure(i == k and len(widths) == n and widths[0] == 2**k)
        ensure(widths == sorted(widths, reverse=True) and widths[-1] >= n)
        result.append(widths)
    ensure(len(result) == 10)
    return result


WIDTHS = tables()
# The four lines are for 10, 11, 12 and 13 tests.
EXTRA = [
    (1024, 1023, 1014, 1006, 985, 973, 954, 939),
    (2048, 2047, 2037, 2028, 2001, 1983, 1960, 1938),
    (4096, 4095, 4084, 4074, 4039, 4015, 3988, 3956),
    (8192, 8191, 8179, 8168, 8124, 8093, 8062, 8018),
]


def known(h, k):
    ensure(h > 0 and k >= 0)
    if k <= 9:
        row = WIDTHS[k]
        return row[h - 1] if h <= len(row) else sum(x >= h for x in row)
    if h > 8:
        return None
    if k <= 13:
        return EXTRA[k - 10][h - 1]
    return (
        2**k
        - (
            0,
            1,
            k,
            2 * k - 2,
            (k * k - 3 * k + 6) // 2,
            k * k - 7 * k + 21,
            (3 * k * k - 25 * k + 74) // 2,
            2 * k * k - 16 * k + 44 - (k - 13) // 3,
        )[h - 1]
    )


@lru_cache(None)
def loss(n, k):
    """Minimum sum of deficits of any n stars, including n = 0."""
    ensure(n >= 0 and k >= 0)
    return sum((n - 2**j) * comb(k, j) for j in range(max(0, n - 1).bit_length()))


@lru_cache(None)
def project(h):
    """All row choices. The first profile is in answer 1.
    Only the pieces of unsplit blocks are retained on the other two answers.
    """
    out = set()
    for a in product(*(range(1 + x) for x in h)):
        b = tuple(x - y for x, y in zip(h, a))
        out.add(
            (
                key(j for j in a + b if j),
                key(y for y, z in zip(a, b) if not z),
                key(z for y, z in zip(a, b) if not y),
            )
        )
    return tuple(out)


@lru_cache(None)
def relaxed(t, h):
    if not h:
        return 0
    if not t:
        return len(h) - int(1 in h)
    return min(sum(relaxed(t - 1, s) for s in action) for action in project(h))


def add(h, r):
    return key(h + (r,))


@lru_cache(None)
def marked(t, r, h):
    """Conditional minimum required on the r-block if the relaxed total is attained."""
    if not h or not t or r == 1:
        return relaxed(t, (r,))
    target = relaxed(t, add(h, r))
    k = t - 1
    costs = []
    for m, a, b in project(h):
        for u in range(r + 1):
            v = r - u
            mid = key(m + tuple(z for z in (u, v) if z))
            x = add(a, r) if v == 0 else a
            y = add(b, r) if u == 0 else b
            if sum(relaxed(k, s) for s in (mid, x, y)) != target:
                continue
            if u * v:
                left = max(
                    marked(k, v, add(m, u)), relaxed(k, add(a, u)) - relaxed(k, a)
                )
                right = max(
                    marked(k, u, add(m, v)), relaxed(k, add(b, v)) - relaxed(k, b)
                )
                costs.append(max(left + right, relaxed(k, key((u, v)))))
            else:
                costs.append(marked(k, r, m) + marked(k, r, a if u else b))
    return min(costs)
