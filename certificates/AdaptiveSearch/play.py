"""Run an explicit ten-test strategy. Side labels each start at 1.

Example: python3 -B play.py 170 155 --hidden 35 121
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def instructions(source):
    table = {}
    for line in source.read_text().splitlines():
        k, *ns = map(int, line.split())
        require(1 <= k <= 10 and ns and len(ns) % 4 == 0, line)
        records = sorted(zip(ns[::4], ns[1::4], ns[2::4], ns[3::4]))
        for x, y, i, j in records:
            require(x >= y >= 1 and x*y > 1 and 0 <= i <= x and 0 <= j <= y, line)
        key = k, tuple((x, y) for x, y, i, j in records)
        require(key not in table, line)
        table[key] = [(i, j) for x, y, i, j in records]
    return table


def rectangles(pairs):
    # Group equal rows of the incidence matrix. Distinct nonempty row
    # supports must be disjoint, so this recovers the components directly.
    neighbors = defaultdict(list)
    for x, y in pairs:
        neighbors[x].append(y)
    classes = defaultdict(list)
    for x, ys in neighbors.items():
        classes[tuple(sorted(ys))].append(x)
    used = set()
    blocks, units = [], []
    for cols, xs in classes.items():
        require(used.isdisjoint(cols), "overlapping column sets")
        used.update(cols)
        rows = tuple(sorted(xs))
        if len(rows) < len(cols):
            rows, cols = cols, rows
        if len(rows) == 1:
            units.append((rows[0], cols[0]))
        else:
            blocks.append((len(rows), len(cols), rows, cols))
    return sorted(blocks), sorted(units)


def verify(source, m=162, n=162):
    table = instructions(source)
    used = set()
    queries, leaves = {}, {}
    pairs = [(x, m+y) for x in range(1, m+1) for y in range(1, n+1)]

    def walk(word, current):
        k = 10 - len(word)
        require(0 < len(current) <= 3**k, word)
        if len(current) == 1:
            require(word not in leaves, word)
            leaves[word] = current[0]
            return
        require(k > 0, word)
        blocks, singles = rectangles(current)
        test = set()
        if blocks:
            key = k, tuple((a, b) for a, b, x, y in blocks)
            require(key in table, (word, key))
            used.add(key)
            for (_, _, x, y), (i, j) in zip(blocks, table[key]):
                test.update(x[:i])
                test.update(y[:j])
        # A component with a single pair has two private labels.
        # Give it the first answer with a free slot.
        count = Counter((x in test) + (y in test) for x, y in current)
        count[0] -= len(singles)
        for pair in singles:
            free = [r for r in range(3) if count[r] < 3**(k-1)]
            require(free, word)
            test.update(pair[:free[0]])
            count[free[0]] += 1
        queries[word] = frozenset(test)
        kids = [[], [], []]
        for x, y in current:
            kids[(x in test) + (y in test)].append((x, y))
        for answer, group in enumerate(kids):
            require(count[answer] == len(group), word)
            if group:
                walk(word + str(answer), group)

    walk("", pairs)
    require(len(queries) > 0 and used == table.keys(), "unused instructions")
    require(len(leaves) == m*n and set(leaves.values()) == set(pairs), "incomplete search")
    for x, y in pairs:
        word = ""
        while word in queries:
            test = queries[word]
            word += str((x in test) + (y in test))
        require(len(word) <= 10 and leaves.get(word) == (x, y), (x, y, word))
    sizes = sorted(Counter(map(len, leaves)).items())
    print(f"Replayed {len(table)} instructions on {m*n:,} pairs with {len(queries):,} queries.")
    print("Leaf depth and frequency", sizes)
    return queries, leaves


def show(test, m):
    print("Left", *sorted(x for x in test if x <= m))
    print("Right", *sorted(x-m for x in test if x > m))


CASES = {
    (162,162): (843,16129),
    (170,155): (1009,16157),
    (171,154): (1024,16154),
    (172,153): (908,16096),
    (192,137): (967,15409),
}


def filename(m, n):
    folder = ROOT / "inputs"
    if (m, n) == (192, 137):
        return folder / "damred192.txt"
    return folder / "rectangles" / f"{m}-{n}.txt"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("m", type=int, help="left side size")
    p.add_argument("n", type=int, help="right side size")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--hidden", nargs=2, type=int, metavar=("LEFT", "RIGHT"))
    mode.add_argument("--answers", help="reply prefix, e.g. 11")
    args = p.parse_args()
    m, n = args.m, args.n
    if (m,n) not in CASES:
        p.error("Available side lengths are " + ", ".join(f"{x} {y}" for x,y in CASES))
    queries, leaves = verify(filename(m,n),m,n)
    require(len(leaves) == m*n and len(queries) == CASES[m,n][1], "unexpected counts")
    if args.hidden:
        x, y = args.hidden
        if not (1 <= x <= m and 1 <= y <= n):
            p.error(f"Use a label in 1..{m} on the left and 1..{n} on the right.")
        word = ""
        while word in queries:
            test = queries[word]
            show(test, m)
            answer = str((x in test) + (m+y in test))
            print("Answer", answer)
            word += answer
        print("Answer word", word)
    elif args.answers is not None:
        word = args.answers
    else:
        return
    if word in queries:
        print("Next test")
        show(queries[word], m)
    elif word in leaves:
        x, y = leaves[word]
        print("Hidden labels", x, y-m)
    else:
        p.error("This prefix does not occur.")


if __name__ == "__main__":
    main()
