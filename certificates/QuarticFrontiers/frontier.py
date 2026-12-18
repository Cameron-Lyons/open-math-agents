"""Evaluate the certified widths and independently replay individual budgets."""

import argparse
import json
import sys
from math import comb
from pathlib import Path

from induction import T, check, goal
from verify import START

HERE = Path(__file__).resolve().parent


def evaluate(h, k, mode):
    base = START[h] if mode == "exact" else T
    check(k >= base)
    x = k - base
    data = json.loads((HERE / "strategies" / f"{mode}-{h}.json").read_text())

    def value(v):
        return sum(a * comb(x, j) for j, a in enumerate(v))

    deficit = value(data[0])
    width = 2**k - deficit
    if mode == "exact":
        check(deficit == goal(h, k))
    # This second implementation works with actual numbers of columns.
    # For each original block, form all four row/column combinations.
    pos = 1
    stack = [(k, [(h, width)])]
    leaves = 0
    checks = 0
    while stack:
        t, blocks = stack.pop()
        check(all(0 <= w <= 2**t for _, w in blocks))
        if all(r == 1 for r, _ in blocks):
            leaves += 1
            widths = sorted((w for _, w in blocks), reverse=True)
            limit = 0
            for i in range(len(widths)):
                limit += 2**t - sum(comb(t, j) for j in range(i.bit_length()))
                check(sum(widths[: i + 1]) <= limit)
                checks += 1
            continue
        children = [[], [], []]
        for r, w in blocks:
            a, v = data[pos]
            pos += 1
            y = 2 ** (t - 1) - value(v)
            check(0 <= a <= r and 0 <= y <= w)
            for included, nrows in [(1, a), (0, r - a)]:
                for covered, ncols in [(1, y), (0, w - y)]:
                    if nrows:
                        children[included + covered].append((nrows, ncols))
        for i in [1, 0, 2]:
            stack.append((t - 1, children[i]))
    check(pos == len(data))
    opening = data[1][0], 2 ** (k - 1) - value(data[1][1])
    return deficit, width, opening, leaves, checks


def self_test():
    cases = leaves = checks = 0
    for mode, lo, hi in [("exact", 17, 21), ("transfer", 2, 20)]:
        for h in range(lo, hi + 1):
            b = START[h] if mode == "exact" else T
            for x in [0, 1, 2, 5, 17, 59, 201, 1049]:
                _, _, _, n, m = evaluate(h, b + x, mode)
                cases += 1
                leaves += n
                checks += m
    print("Fixed-budget replays", cases, "leaves", leaves, "prefix checks", checks)


def main():
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("rows", type=int, choices=sorted(START))
    p.add_argument("tests", type=int)
    a = p.parse_args()
    if a.tests < START[a.rows]:
        p.error(f"This certificate starts at {START[a.rows]} tests for {a.rows} rows.")
    d, w, (u, v), n, _ = evaluate(a.rows, a.tests, "exact")
    print("Maximum width", w)
    print("Deficit", d)
    print("First test selects", u, "rows and", v, "columns")
    print("Checked", n, "terminal states")


if __name__ == "__main__":
    main()
