"""Reconstruct every cut. Check the exact formulas and antidiagonal transfer."""

import json
from collections import Counter
from math import comb
from pathlib import Path

from common import ORDER, RULES, T, check, coefficients, goal, slack, target
from lower import lower_bounds
from corner import certify_pair
from weights import certify

DIR = Path(__file__).resolve().with_name("trees")


def star_loss(n, k):
    if n == 0:
        return 0
    return sum((n - 2**j) * comb(k, j) for j in range((n - 1).bit_length()))


def verify_strategy(h, base, stride, data, expected=None):
    check(type(data) is list and data)
    ht, root = data[0]
    check(type(ht) is int and ht == h and type(root) is list and stride in (2, 6))
    if expected is not None:
        check(tuple(root) == target(h, base, stride), h, root)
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
                thresholds[j, t] = coefficients(
                    lambda k, n=j: star_loss(n, k), t, stride
                )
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
    check(counts["max stars"] <= 29)
    check(all(0 <= c < 2**base for c in root))
    return root, counts


def read(name):
    return json.loads((DIR / (name + ".json")).read_text())


def examples():
    plans = {}
    for h, k, stride in [(24, 97, 2), (24, 98, 2)] + [
        (25, j, 6) for j in range(97, 103)
    ]:
        tree = read(f"exact-{h}-{k}")
        d, counts = verify_strategy(h, k, stride, tree, RULES[h][0])
        plan = tuple(p for p, u in tree)
        check(plan == plans.setdefault(h, plan), h, k)
        print("Exact", h, "budget", k, "+", stride, "x", d, dict(counts))
        t = 400 + (k - 400) % stride
        x = (t - k) // stride
        cut, vec = tree[1]
        u = sum(c * comb(x, i) for i, c in enumerate(vec))
        print(
            "Example",
            h,
            "tests",
            t,
            "deficit",
            goal(h, t),
            "selected rows",
            cut,
            "selected deficit",
            u,
        )
    for k in range(97, 103):
        gap = slack(target(25, k), target(24, k))
        check(min(gap) > 0)
        print("Transfer 25 to 24 at", k, "margin", gap)
    for k in (97, 98):
        h = 23
        tree = read(f"transfer-{h}-{k}")
        d, counts = verify_strategy(h, k, 2, tree)
        delta = slack(target(h + 1, k, 2), d)
        check(min(delta) >= 0 and delta[0] > 0)
        print("Transfer", h + 1, "to", h, "at", k, "margin", delta, "cuts", counts["tests"])


def main():
    certify_pair(certify())
    lower_bounds()
    examples()
    print("All checks passed.")


if __name__ == "__main__":
    main()

