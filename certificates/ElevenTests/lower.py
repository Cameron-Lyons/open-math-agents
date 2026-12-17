"""Verify or run damred's 329-item strategy. Labels start at 1.

Examples from this folder
    python3 -B lower.py
    python3 -B lower.py --hidden 2 129
    python3 -B lower.py --answers 111
    python3 -B lower.py --source /path/to/the/original/Lean/file
"""
import argparse
import itertools
import re
from pathlib import Path

N = 329
HERE = Path(__file__).resolve().parent

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def rows(source):
    rows = [int(s, 16) for s in (HERE / "strategy.txt").read_text().splitlines()
            if s and not s.startswith("#")]
    require(len(rows) == N and all(0 <= a < (1 << 2048) for a in rows), "table shape")
    if source:
        s = Path(source).read_text().splitlines()[225:884]
        numbers = [int(a, 16) for a in re.findall(r"0x[0-9a-fA-F]+", "\n".join(s))]
        require(numbers == rows, "different numbers in source")
        print("Every row agrees with the source file.")
    return [0] + rows

def verify(table):
    # Each possible pair describes the two bits it expects at every step.
    # Check that there is one actual query consistent with all these demands
    # at every public prefix, even when many pairs share an endpoint.
    histories = {}
    terminal = {}
    for i, j in itertools.combinations(range(1, N + 1), 2):
        s = ""
        x = y = 1
        for _ in range(11):
            u = (table[i] >> x) & 1
            v = (table[j] >> y) & 1
            history = histories.setdefault(s, {})
            require(history.setdefault(i, u) == u, ("inconsistent bit", s, i))
            require(history.setdefault(j, v) == v, ("inconsistent bit", s, j))
            s += str(u + v)
            x, y = 2*x + v, 2*y + u
        require(s not in terminal, ("collision", i, j, s))
        terminal[s] = (i, j)
    require(len(terminal) == 53956, "pair count")
    queries = {s: frozenset(i for i, b in demand.items() if b)
               for s, demand in histories.items()}
    # Replay the resulting subsets without using any private registers.
    for word, (i, j) in terminal.items():
        s = ""
        for _ in range(11):
            test = queries[s]
            s += str(int(i in test) + int(j in test))
        require(s == word, ("different reply word", i, j))
    require(len(queries[""]) == 192, "opening")
    print(f"Verified {len(queries):,} adaptive queries and {len(terminal):,} distinct reply words.")
    print("The first test selects 192 of 329 items. Eleven tests suffice.")
    return queries, terminal

def run(queries, terminal, answers):
    candidates = [pair for s, pair in terminal.items() if s.startswith(answers)]
    require(candidates, "unreachable history")
    print(f"{len(candidates):,} remaining pairs.")
    if len(candidates) == 1:
        print("The two items are", *candidates[0])
    else:
        test = queries[answers]
        print(f"Test {len(answers)+1} selects {len(test)} items.")
        print(*sorted(test))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", help="check the original file specified in NOTICE")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--hidden", type=int, nargs=2)
    group.add_argument("--answers", help="sequence of 0, 1 and 2 replies")
    args = parser.parse_args()
    queries, terminal = verify(rows(args.source))
    if args.hidden is not None:
        i, j = sorted(args.hidden)
        require(1 <= i < j <= N, "choose distinct labels from 1 through 329")
        s = ""
        for _ in range(11):
            test = queries[s]
            s += str(int(i in test) + int(j in test))
        require(terminal[s] == (i, j), "incorrect decoding")
        print("Reply word", s)
        run(queries, terminal, s)
    if args.answers is not None:
        run(queries, terminal, args.answers)

if __name__ == "__main__":
    main()
