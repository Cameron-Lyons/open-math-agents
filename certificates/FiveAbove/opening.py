"""Replay a particular opening and the shared column pieces with integer counts.

The schedule comes from checks.py. This additional check uses actual ranks,
forms all the row/column label replies, and accumulates the mixed charges
backwards. For larger degrees the symbolic check in checks.py is faster.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb

from checks import old_parts, plan
from formula import EXAMPLES, deficit
from gains import require

count = Counter()


@lru_cache(None)
def rank(i, v):
    require(i >= 1 and v >= 0)
    total = 0
    j = 0
    while (1 << j) < i:
        total += comb(v, j)
        j += 1
    return total


def canonical(m, v):
    return [rank(i + 1, v) for i in range(m)]


def stars(extra, m, v):
    """Attach additional stars to a canonical prefix of length m."""
    count["star lists"] += 1
    for i, charge in enumerate(sorted(extra), m + 1):
        require(charge >= rank(i, v), i, v, charge)
        require(charge.bit_length() <= v)


def bare_four(v):
    t = v - 1
    require(t >= 3)
    # On each side of the root there is a pair. On the 1 reply split
    # the first pair. The old pair pays 1 on pure and t on mixed.
    require(min(t - 1, t + 1) >= 1)
    # Extra singleton beside the pure pair, then split that pair.
    stars([0, 1, t - 1], 0, t - 2)
    stars([1], 1, t - 2)
    stars([0], 0, t - 2)
    # On the mixed history, split the second pair.
    stars([0, t - 1, 1, t - 1], 0, t - 2)
    for x in (1, t - 1):
        stars([x], 1, t - 2)
    return (t - 1) + (1 + 1 + (t - 1))


@lru_cache(None)
def local(h, m, v):
    """Return a charge for one height-h block beside m canonical stars."""
    if h == 1:
        return rank(m + 1, v)
    if h == 4 and not m:
        return bare_four(v)
    end = v - h + 1
    tail = {2: [1, 2], 3: [2, 1, 3], 4: [4, 3, 1, 2]}[h]
    pieces = canonical(m, end) + [rank(m + i, end) for i in tail]
    stars(pieces, 0, end)
    for depth in reversed(range(h - 1)):
        q = v - depth - 1
        n = m + depth
        a, b = pieces[n:]
        # The two column pieces occur in the reverse order on pure.
        require(a >= local(h - depth - 1, n // 2, q), h, m, v, depth, a)
        require(b >= rank((n + 1) // 2 + 1, q), h, m, v, depth, b)
        order = list(range(n))
        if h == 4 and depth == 2 and m != 1:
            order[-2:] = order[-2:][::-1]
        pieces = pieces[:n] + [a + b]
        for i, j in enumerate(order):
            pieces[j] += rank(i // 2 + 1, q)
        count["local cuts"] += 1
    require(pieces[:-1] == canonical(m, v))
    return pieces[-1]


def labels(v, m, b, p):
    """Choose an explicit label for each row, and check every possible reply."""
    if b == 1:
        return rank(m + 1, v)
    f = (b - 1).bit_length()
    r = 1 << f
    q = p // 2
    rows = [a for i in range((b + 1) // 2) for a in (i, r - 1 - i)][:b]
    require(len(set(rows)) == b)
    # For each bit a larger group of old stars goes opposite the larger
    # group of new rows. The pure split remains canonical in either order.
    more_zero = [sum((x >> i) & 1 for x in rows) * 2 >= b for i in range(f)]
    families = defaultdict(list)
    for x in rows:
        for y in range(r):
            answer = tuple(((x >> i) & 1) + ((y >> i) & 1) for i in range(f))
            families[answer].append(y)
    mixed = (1,) * f
    slots = families[mixed]
    charges = [rank(q, v - f)] * r
    if b == p + 1:
        require(m == 0)
        charges[slots[0]] = rank(p + 1, v - f)
        for i in slots[1 : q + 1]:
            charges[i] = rank(p, v - f)
        for ans, ids in families.items():
            if ans == mixed or len(ids) <= q:
                continue
            require(len(ids) == q + 1 and ans.count(1) == f - 1)
            charges[ids[0]] = max(charges[ids[0]], rank(p, v - f))
    else:
        require(b + m <= p)
        for i in slots[: max(0, b + m - q)]:
            charges[i] = rank(p, v - f)
    for ans, ids in families.items():
        require(len(set(ids)) == len(ids))
        n = m
        for i, a in enumerate(ans):
            if a != 1:
                n = (n + int((a == 0) == more_zero[i])) // 2
        stars([charges[i] for i in ids], n, v - f)
    count["label pairs"] += r * b
    return sum(charges)


def rotated(d, k, order):
    """Pay all ranks, including the lower ranks ignored by the schedule bound."""
    p = 1 << d
    h = p + 5
    q = p // 2
    w = k - h + 1
    total = canonical(h, w - len(order))
    for t, ids in reversed(list(enumerate(order, 1))):
        rest = [x for x in range(h) if x not in ids]
        groups = (rest[:q] + ids[:2], rest[q:] + ids[2:])
        require(sorted(groups[0] + groups[1]) == list(range(h)))
        for g in groups:
            for i, row in enumerate(g, 1):
                total[row] += rank(i, w - t)
        require(sum(total) == sum(canonical(h, w - t + 1)))
        count["rotations"] += 1
    return {(i,): x for i, x in enumerate(total)}


def replay(d, k):
    count.clear()
    local.cache_clear()
    rank.cache_clear()
    _, start, depth = EXAMPLES[d]
    require(k >= start)
    p = 1 << d
    h = p + 5
    fixed, _ = plan(d, start, depth)
    pieces = rotated(d, k, fixed)
    x = tuple(range(p + 1))
    y = tuple(range(p + 1, h))
    path = []
    for s in range(2, h):
        if len(x) < len(y):
            x, y = y, x
        row = x[0]
        x = x[1:]
        r, j = old_parts(p, s - 1)
        require(r == len(y))
        old = [
            i for i in range(h) if i != row and i not in x and (r == 1 or i not in y)
        ]
        split = j - int(r != 1)
        path.append((k - s, row, x, y, old[:split], old[split:]))
    saved = 0
    for v, row, many, other, left, right in reversed(path):
        a = pieces.pop((row,))
        b = pieces.pop(many)
        needed = labels(v, len(right), len(many), p)
        require(a >= needed, v, len(many))
        if row == 0:
            require(v == k - 2 and len(many) == p and not right)
            saved = a - needed
        # Extra singleton gets eight column labels while the old
        # strategy reaches canonical lists in at most three tests.
        require(b >= 8 * rank(p, k))
        if len(other) > 1:
            pieces[other] += local(len(other), len(left), v)
        for stars_here in (left, right):
            for i, x in enumerate(stars_here, 1):
                pieces[(x,)] += rank(i, v)
        pieces[(row,) + many] = a + b
        count["main cuts"] += 1
    require(len(pieces) == 2)
    a = pieces[tuple(range(p + 1))]
    b = pieces[tuple(range(p + 1, h))]
    require(saved > 0 and a - saved >= bare_four(k - 1))
    require(b >= labels(k - 1, 0, p + 1, p))
    require(a + b == deficit(d, k))
    require((a + b).bit_length() <= k - h - depth - d - 1)
    require(0 <= a <= 2 ** (k - 1) and 0 <= b <= 2 ** (k - 1))
    print("Rows", h, "tests", k, "loss", a + b)
    print(f"Select four rows and 2^{k - 1} - {a} columns.")
    print("Unselected column deficit", b)
    print("Columns gained after deleting row zero", saved)
    print(dict(count))
    return a, b


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, choices=sorted(EXAMPLES), default=5)
    parser.add_argument("--tests", type=int)
    args = parser.parse_args()
    replay(args.degree, EXAMPLES[args.degree][1] if args.tests is None else args.tests)
