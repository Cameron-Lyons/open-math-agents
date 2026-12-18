"""Check the numerical comparisons in the proof with forward differences.

The functions below use the ordinary nonnegative binomial throughout.
No table of optimal widths is an input.
"""

from functools import lru_cache
from math import comb

from formula import EXAMPLES, coefficients, deficit, differences
from gains import require, shifts


def poly(f, k, degree):
    return differences([f(k + i) for i in range(degree + 1)])


@lru_cache(None)
def G(j, k):
    return sum(comb(k, i) for i in range(max(0, j - 1).bit_length()))


@lru_cache(None)
def stars(n, k):
    return sum((n - 2**i) * comb(k, i) for i in range(max(0, n - 1).bit_length()))


@lru_cache(None)
def ranks(h, s, k):
    c = h - s
    return sum(G(j, k - min(c, max(0, j - s + 1))) for j in range(1, h + 1))


def layer(d, s, e, n, k):
    p = 1 << d
    c = p + 5 - s
    base = (
        sum((s - 2**i) * comb(k, i) for i in range(d)) + comb(k, d) + 4 * comb(k - c, d)
    )
    return base + sum(comb(k - i, d - 1) for i in shifts(5, c, e, n))


def old_parts(p, t):
    """Size of old nonstar and size of the old group containing it."""
    q = p // 2
    if t == p + 3:
        return 1, t // 2
    if t >= p + 1:
        return 2, q + 1
    if t >= p - 1:
        return 3, t - q
    if t <= 8:
        return 4, max(1, t - 4)
    r = 1 << ((t - 1).bit_length() - 1)
    return 4, max(r // 2 + 1, t - r)


def price(t, h, j, v):
    return ranks(j + h - 1, j, v) + int(j == 1 and h == 4) + stars(t - j, v)


@lru_cache(None)
def candidate(d, s, k):
    """Costs by backward addition along the proposed mixed history."""
    p = 1 << d
    if s == p + 5:
        return stars(s, k)
    if s == 1:
        return candidate(d, 2, k - 1)
    t = s - 1
    h, j = old_parts(p, t)
    return price(t, h, j, k - 1) + candidate(d, s + 1, k - 1)


def finite_lower(d, base, mult=4):
    p = 1 << d
    q = p // 2
    h = p + 5
    require(base >= h + 10)
    num = 0

    def test(label, fn, strict=False):
        nonlocal num
        delta = poly(fn, base, d)
        require(min(delta) >= 0 and delta[0] >= int(strict), label, delta)
        num += 1

    root = poly(lambda k: candidate(d, 1, k + 2) - deficit(d, k + 2), base, d)
    require(not any(root), root)
    for s in range(q + 2, p):
        delta = poly(lambda k, s=s: layer(d, s, 3, 2, k) - candidate(d, s, k), base, d)
        require(not any(delta), s, delta)
    for t in range(1, p - 1):
        a, j = old_parts(p, t)
        for i in range(1, t + 1):
            test(
                ("old", t, i),
                lambda k, t=t, i=i, a=a, j=j: price(t, 4, i, k) - price(t, a, j, k),
            )
    pen = 0
    for s in range(2, q + 2):
        c = h - s
        pen = max(pen, candidate(d, s, base) - ranks(h, s, base))
        if s > 2:
            test(
                ("three", s),
                lambda k, s=s: layer(d, s, 3, 3, k) - candidate(d, s, k),
                True,
            )
        test(
            ("both", s),
            lambda k, s=s: layer(d, s + 2, 1, 2, k) - candidate(d, s, k + 1),
            True,
        )
        test(
            ("one", s),
            lambda k, s=s: (
                layer(d, s + 1, 2, 2, k) + ranks(q + 2, 1, k) - candidate(d, s, k + 1)
            ),
            True,
        )
        for a in range(s + 1):
            b = s - a
            for f in [0, *range(3, c - 2), c]:
                g = c - f
                if a < (f > 0) + (f == c) or b < (g > 0) + (g == c):
                    continue
                test(
                    ("none", s, a, f),
                    lambda k, a=a, b=b, f=f, g=g, s=s: (
                        ranks(a + f, a, k)
                        + ranks(b + g, b, k)
                        + candidate(d, s, k)
                        - candidate(d, s, k + 1)
                        - mult * comb(k, d - 2)
                    ),
                )
    for j in range(3):
        test(
            ("root", j),
            lambda v, j=j: 2 * ranks(h - j, 1, v + 1) - candidate(d, 1, v + 2),
            True,
        )
    for s in (2, 3):
        test(
            ("intact", s),
            lambda v, s=s: ranks(p + 2, 1, v) + ranks(h, s, v) - candidate(d, 1, v + 2),
            True,
        )
    test("double", lambda v: layer(d, 4, 1, 2, v) - candidate(d, 1, v + 2), True)
    test("triple", lambda v: layer(d, 3, 3, 3, v) - candidate(d, 1, v + 2), True)
    test(
        "singleton",
        lambda v: (
            ranks(p + 4, 2, v)
            + ranks(p + 1, 1, v)
            + ranks(3, 1, v)
            - candidate(d, 1, v + 2)
        ),
        True,
    )
    test("larger opening", lambda v: ranks(5, 1, v) - (2 * v - 2), True)
    # At most q of the steps preserve the bound without a positive gain.
    k = base + q
    while mult * (comb(k - q, d - 1) - comb(base, d - 1)) < pen:
        k += 1
    print(
        "Lower bound",
        h,
        "base",
        base,
        "polynomial checks",
        num,
        "penalty",
        pen,
        "root from",
        k + 2,
    )
    return k + 2


def local_margins(j, v):
    """Gaps for the extra pieces at every cut of the local strategies."""
    l = j - 1
    small = l // 2
    large = l - small

    def pair(n, k):
        return G(n + 1, k - 1) + G(n + 2, k - 1)

    def triple(n, k):
        return sum(G(i, k - 2) for i in (n + 1, n + 2, n + 3, (n + 2) // 2))

    require(pair(l, v) + stars(l, v) == ranks(j + 1, j, v))
    require(triple(l, v) + stars(l, v) == ranks(j + 2, j, v))
    gaps = [G(j, v - 1) - G(small + 1, v - 1), G(j + 1, v - 1) - G(large + 1, v - 1)]
    # In a triple the detached singleton pays for an extra pair.
    gaps.extend(
        [
            G(j + 1, v - 2) + G((j + 1) // 2, v - 2) - pair(small, v - 1),
            G(j, v - 2) + G(j + 2, v - 2) - G(large + 1, v - 1),
            G(j, v - 2) - G(j // 2 + 1, v - 2),
            G(j + 2, v - 2) - G((j + 1) // 2 + 1, v - 2),
        ]
    )
    if j == 1:
        require(ranks(4, 1, v) + 1 == 2 * v - 2)
        return gaps
    # Four rows. Evaluate the charges on A, B and the last pair.
    w = v - 3
    a_rank, b_rank = (j + 2) // 2, (j + 1) // 2
    if j == 2:
        a_rank, b_rank = b_rank, a_rank
    a = G(j + 3, w) + G(a_rank, w) + G((j + 1) // 2, w + 1)
    b = G(j + 2, w) + G(b_rank, w)
    u, z = G(j, w), G(j + 1, w)
    require(stars(l, v) + a + b + u + z == ranks(j + 3, j, v))
    gaps.extend(
        [
            a - triple(small, v - 1),
            b + u + z - G(large + 1, v - 1),
            b - pair(j // 2, v - 2),
            u + z - G((j + 1) // 2 + 1, v - 2),
            u - G((j + 1) // 2 + 1, w),
            z - G((j + 2) // 2 + 1, w),
        ]
    )
    return gaps


def check_local(d, k):
    p = 1 << d
    h = p + 5
    count = 0
    for j in range(1, p // 2 + 2):
        values = [local_margins(j, v) for v in range(k - h, k - h + d + 1)]
        for column in zip(*values):
            require(min(differences(column)) >= 0, d, k, j, column)
            count += 1
    return count


def costs(d, k):
    """Per-star requirements and the independent root requirement in §20."""
    p = 1 << d
    q = p // 2
    h = p + 5
    x = list(range(p + 1))
    y = list(range(p + 1, h))
    fees = [0] * h
    for s in range(2, h):
        if len(x) < len(y):
            x, y = y, x
        a = x.pop(0)
        v = k - s
        r, j = old_parts(p, s - 1)
        require(len(y) == r, (p, s, r, len(y)))
        m = s - 1 - j
        b = len(x)
        f = (b - 1).bit_length()
        if b == 1:
            fees[a] = G(m + 1, v)
        else:
            need = min(b, max(0, m + b - q))
            fees[a] = (1 << f) * G(q, v - f) + need * comb(v - f, d - 1)
        require(m + b <= p and j + r <= p)
    require({x[0], y[0]} == {p, h - 1})
    fees[p] = fees[h - 1] = 8 * G(p, k)
    high = (
        G(p + 1, k - d - 2)
        + (q + d + 1) * G(p, k - d - 2)
        + (2 * p - 2 - q - d) * G(q, k - d - 2)
    )
    return fees, high


def plan(d, k, depth):
    """Choose the high pure ranks once at the first certified budget."""
    p = 1 << d
    h = p + 5
    w = k - h + 1
    target, high = costs(d, k)
    total = [G(p + 1, w - depth) * (i >= p) for i in range(h)]
    for i in range(p + 1, h):
        target[i] = max(target[i], (high + 3) // 4)
    hist = []
    for t in range(1, depth + 1):
        high_ids = sorted(range(h), key=lambda i: total[i] - target[i])[:5]
        hist.append(high_ids)
        for j in high_ids:
            total[j] += G(p, w - t)
    return hist, min(total[i] - target[i] for i in range(h))


def audit(d, k, hist):
    """Prove the same schedule works at every larger budget."""
    p = 1 << d
    h = p + 5
    vs = []
    for v in range(k, k + d + 1):
        fees, high = costs(d, v)
        z = v - h + 1
        total = [G(p + 1, z - len(hist)) * (i >= p) for i in range(h)]
        for t, ids in enumerate(hist, 1):
            require(len(set(ids)) == len(ids) == 5 and all(0 <= i < h for i in ids))
            for i in ids:
                total[i] += G(p, z - t)
        vs.append([a - b for a, b in zip(total, fees)] + [sum(total[p + 1 :]) - high])
    # The surplus on the first detached star can be released on deleting it.
    transfer = differences([row[0] for row in vs])
    require(transfer[0] > 0 and min(transfer) >= 0, transfer)
    print("First-row surplus by order", *transfer)
    diff = []
    for i in range(d + 1):
        diff.append(min(vs[0]))
        vs = [[b - a for a, b in zip(t, u)] for t, u in zip(vs, vs[1:])]
    return diff


def small_prices():
    for t in range(1, 9):
        a, j = old_parts(16, t)
        for i in range(1, t + 1):
            margin = poly(
                lambda v, t=t, a=a, i=i, j=j: price(t, a, i, v) - price(t, a, j, v),
                10,
                4,
            )
            require(min(margin) >= 0, t, i, margin)
    print("Old four, 36 small price comparisons passed.")


def case(d):
    base, k, depth = EXAMPLES[d]
    p = 1 << d
    h = p + 5
    lower = finite_lower(d, base)
    require(k >= lower)
    require(k >= 4 * (d + 4) ** 2 and k >= 2 * (h + depth + d + 1))
    local = check_local(d, k)
    hist, _ = plan(d, k, depth)
    margins = audit(d, k, hist)
    require(min(margins) >= 0, d, margins)
    print(
        "Construction", h, "from", k, "rotation length", depth, "local margins", local
    )
    print("Minimum rotation margins by order", *margins)
    value = deficit(d, k)
    require(value == sum(c * comb(k, i) for i, c in enumerate(coefficients(d))))
    print("First deficit", value)
    for f in (candidate, G, stars, ranks):
        f.cache_clear()


if __name__ == "__main__":
    import sys

    small_prices()
    cases = list(map(int, sys.argv[1:])) or list(EXAMPLES)
    for d in cases:
        require(d in EXAMPLES, d)
        case(d)
    print("All requested comparisons passed.")
