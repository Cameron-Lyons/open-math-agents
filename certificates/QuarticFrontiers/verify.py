"""Check five exact formulas and antidiagonal transfer by integer arithmetic."""

import json
from collections import Counter
from math import comb
from pathlib import Path

from induction import (
    ORDER,
    RULES,
    T,
    check,
    coefficients,
    openings,
    prove_series,
    slack,
    target,
)

START = {17: 241, 18: 155, 19: 195, 20: 150, 21: 126}
DIRECTORY = Path(__file__).with_name("strategies")


def star_loss(n, k):
    return sum((n - 2**j) * comb(k, j) for j in range((n - 1).bit_length()))


def verify_strategy(h, base, data, expected=None):
    check(type(data) is list and data)
    root = data[0]
    if expected is not None:
        check(tuple(root) == target(h, base), h, root)
    instructions = iter(data[1:])
    counts = Counter()
    profile = Counter()
    thresholds = {}

    def legal(v, t):
        check(
            len(v) == ORDER + 1 and all(type(c) is int and 0 <= c <= 2**t for c in v),
            v,
            t,
        )

    def forest(state, t):
        # For each coefficient take the j cheapest stars independently.
        # The same subset need not minimize different coefficients.
        parts = [sorted(d[i] for r, d in state) for i in range(ORDER + 1)]
        partial = [0] * (ORDER + 1)
        for j in range(1, len(state) + 1):
            for i, part in enumerate(parts):
                partial[i] += part[j - 1]
            if (j, t) not in thresholds:
                thresholds[j, t] = coefficients(lambda k, n=j: star_loss(n, k), t)
            check(min(slack(partial, thresholds[j, t])) >= 0, j, t, state)
            counts["prefix checks"] += 1
        profile[len(state)] += 1
        counts["leaves"] += 1

    def visit(state, depth):
        t = base - depth
        check(depth < h and t >= 0 and sum(r for r, d in state) <= h)
        counts["max depth"] = max(counts["max depth"], depth)
        for r, d in state:
            check(type(r) is int and r > 0)
            legal(d, t)
        if all(r == 1 for r, d in state):
            forest(state, t)
            return
        a, b, m = [], [], []
        strict = False
        for r, d in state:
            row = next(instructions, None)
            check(type(row) is list and len(row) == 2)
            p, u = row
            check(type(p) is int and 0 <= p <= r and type(u) is list)
            if not depth and expected is not None:
                check(min(p, r - p) == expected)
            strict |= 0 < p < r
            legal(u, t - 1)
            v = slack(d, u)
            legal(v, t - 1)
            if p:
                a.append((p, u))
                m.append((p, v))
            if r > p:
                b.append((r - p, v))
                m.append((r - p, u))
            counts["entries"] += 1
        check(strict)
        counts["tests"] += 1
        for child in (a, b, m):
            visit(child, depth + 1)

    visit([(h, root)], 0)
    check(counts["entries"] == len(data) - 1)
    check(counts["leaves"] == 1 + 2 * counts["tests"])
    counts["max stars"] = max(profile)
    return root, counts


def read(label, h):
    return json.loads((DIRECTORY / f"{label}-{h}.json").read_text())


def exact():
    check(START.keys() == RULES.keys())
    for h, k in START.items():
        d, counts = verify_strategy(h, k, read("exact", h), RULES[h][0])
        print("Exact", h, "from", k, "root", d, dict(counts))


def transfer(tail):
    # For m=2, a single row can take 2^k columns.
    check(min(slack(tail[(2,)], (1, 0, 0, 0, 0))) >= 0)
    for h in range(2, 21):
        m = h + 1
        v, counts = verify_strategy(h, T, read("transfer", h))
        bound = target(m, T) if m in RULES else tail[(m,)]
        d = slack(bound, v)
        check(min(d) >= 0 and d[0] >= 1, h, v, bound, d)
        print("Transfer", m, "to", h, "margin", d, "cuts", counts["tests"])


if __name__ == "__main__":
    finite, tail = prove_series()
    openings(finite, tail)
    exact()
    transfer(tail)
    print("All checks passed.")
