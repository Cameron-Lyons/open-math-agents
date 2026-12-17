"""Read explicit cuts, assign labels and test every possible input pair."""
from collections import Counter
from pathlib import Path
ROOT = Path(__file__).resolve().parent

def ensure(ok, message):
    if not ok:
        raise ValueError(message)

def parse(files):
    table = {}
    for file in files:
        for line in file.read_text().splitlines():
            row = list(map(int, line.split()))
            k, ns = row[0], row[1:]
            ensure(1 <= k <= 9 and ns and len(ns) % 4 == 0, line)
            entries = sorted(zip(ns[::4], ns[1::4], ns[2::4], ns[3::4]))
            for a, b, i, j in entries:
                ensure(a >= b >= 1 and 0 <= i <= a and 0 <= j <= b, line)
            key = k, tuple((a, b) for a, b, _, _ in entries)
            ensure(key not in table, key)
            table[key] = entries
    return table

def size(block):
    a, b = block
    return len(a) * len(b)

def tuples(block):
    a, b = block
    return (a, b) if len(a) >= len(b) else (b, a)

def dimensions(block):
    a, b = block
    return len(a), len(b)

def build(table, rows=112, columns=80, budget=9):
    queries = {}
    used = set()
    def expand(k, blocks, path):
        total = sum(map(size, blocks))
        ensure(total <= 3**k, (path, total))
        if total <= 1:
            return
        blocks = [tuples(r) for r in blocks if size(r)]
        labels = [x for r in blocks for group in r for x in group]
        ensure(len(labels) == len(set(labels)), path)
        nonunits = sorted((r for r in blocks if size(r)>1), key=dimensions)
        singles = [r for r in blocks if size(r)==1]
        cuts = []
        if nonunits:
            key = k, tuple(map(dimensions, nonunits))
            cuts = table[key]
            used.add(key)
        query = set()
        kids = [[], [], []]
        for (aa, bb), (a, b, i, j) in zip(nonunits, cuts):
            ensure((len(aa), len(bb)) == (a,b), path)
            query.update(aa[:i])
            query.update(bb[:j])
            kids[0].append((aa[i:], bb[j:]))
            kids[1].extend(((aa[:i], bb[j:]), (aa[i:], bb[:j])))
            kids[2].append((aa[:i], bb[:j]))
        # Each independent unit edge can take any available outcome.
        for h in range(3):
            room = 3**(k-1) - sum(map(size, kids[h]))
            ensure(room >= 0, path)
            for _ in range(min(room, len(singles))):
                aa, bb = singles.pop()
                query.update((aa+bb)[:h])
                kids[h].append((aa,bb))
        ensure(not singles and path not in queries, path)
        queries[path] = frozenset(query)
        for h, child in enumerate(kids):
            expand(k-1, child, path+str(h))
    expand(budget, [(tuple(range(rows)), tuple(range(rows,rows+columns)))], "")
    return queries, used

def replay(queries, rows=112, columns=80, budget=9):
    reached = set()
    terminal = {}
    for first in range(rows):
        for second in range(rows,rows+columns):
            path = ""
            while path in queries:
                ensure(len(path) < budget, path)
                reached.add(path)
                q = queries[path]
                path += str(int(first in q) + int(second in q))
            ensure(path not in terminal, (first,second,path))
            terminal[path] = first, second
    ensure(len(terminal) == rows*columns and reached == queries.keys(), "incomplete tree")
    print(f"Identified {len(terminal)} pairs, {len(reached)} internal histories.")
    print("Leaf depths", sorted(Counter(map(len,terminal)).items()))

def verify(filename, rows, columns, show=False):
    table = parse([filename])
    queries, used = build(table, rows, columns)
    ensure(used == table.keys(), "unused cuts")
    print(f"{rows} x {columns}, {len(used)} distinct instructions")
    replay(queries, rows, columns)
    if show:
        for hist in sorted(queries, key=lambda x: (len(x),x)):
            print(hist or "root", *sorted(queries[hist]))

if __name__ == "__main__":
    from records import ALL, strategy_path
    from shortshore import SHORT
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shore", type=int, help="only replay this smaller side")
    parser.add_argument("--queries", action="store_true", help="print the queried labels at every history")
    args = parser.parse_args()
    selected = [(a,b) for a,b in [*ALL,*SHORT] if args.shore is None or args.shore == b]
    ensure(selected, "unknown shore")
    for a,b in selected:
        verify(strategy_path(a,b), a,b,args.queries)
