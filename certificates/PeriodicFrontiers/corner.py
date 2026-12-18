"""Carry simultaneous upper bounds down the history of answer one."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

from common import advance, check, differences
from weights import BASE, allocations, ordered

START = 32
PAIR = (7, 1)


def pair_cost(k):
    return 4 * comb(k, 2) - 12 * k + 41 - (k + 1) // 2


def certify_pair(series):
    @lru_cache(None)
    def lower(z, t):
        a, p = divmod(t - BASE, 2)
        check(a >= 0)
        v = series[z][p]
        for _ in range(a):
            v = advance(v)
        return v

    def carry(h, p, caps, t):
        # t is the base budget in the children. Preserve the order of
        # the pieces in m, including when two heights happen to agree.
        out = {}
        for w, f in caps.items():
            for factor in range(1, 1 + 2 // max(w)):
                sets = [
                    list(allocations(r, factor * c, x))
                    for r, c, x in zip(h, w, p)
                ]
                for pick in product(*sets):
                    a, b, m, n = zip(*pick)
                    left = lower(ordered(a), t)
                    right = lower(ordered(b), t)
                    z = tuple((r, c) for r, c in m + n if r)
                    v = tuple(c for r, c in z)
                    u = tuple(factor * x - y - q for x, y, q in zip(f, left, right))
                    # If every variable has even weight, divide the
                    # inequality when the nonconstant part is even.
                    if all(x % 2 == 0 for x in v + u[1:]):
                        v = tuple(x // 2 for x in v)
                        u = tuple(x // 2 for x in u)
                        z = tuple((r, c // 2) for r, c in z)
                    bound = lower(ordered(z), t)
                    if u[0] < bound[0] and all(x <= y for x, y in zip(u, bound)):
                        return None
                    # Discarding upper bounds cannot invalidate a contradiction.
                    if any(v) and (v not in out or u < out[v]):
                        out[v] = u
        return out

    def visit(h, t, caps, depth):
        check(caps and depth < 6, h, depth, t)
        for p in product(*(range(r + 1) for r in h)):
            q = tuple(r - x for r, x in zip(h, p))
            if p > q:
                continue
            counts[depth] += 1
            new = carry(h, p, caps, t - 1)
            if new is not None:
                visit(tuple(r for r in p + q if r), t - 1, new, depth + 1)

    for t in (START, START + 1):
        counts = Counter()
        cap = differences([pair_cost(t + 2 * i) - 1 for i in range(3)])
        visit(PAIR, t, {(1, 1): cap}, 0)
        print("Pair", PAIR, "from", t, "cuts by depth", dict(counts), flush=True)


if __name__ == "__main__":
    from weights import certify
    certify_pair(certify())

