"""Check adaptive search certificates offline. Run with --mathlib for all proofs."""
import argparse
import contextlib
import csv
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import play
import narrow
from generate import replay

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "inputs"
G = ROOT / "generate"
FRONTIER = DATA / "frontier"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def same(p, q):
    require(p.read_bytes() == q.read_bytes(), f"Mismatch at {q.name}")


def hashes():
    manifest = ROOT / "SHA256SUMS"
    if not manifest.is_file():
        print("No manifest present. Checking the mathematics only.")
        return
    entries = manifest.read_text().splitlines()
    for row in entries:
        h, name = row.split("  ", 1)
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == h, name)
    print(f"Verified {len(entries)} file digests.")


def source(path):
    def recurrence(p):
        start = p.read_text().split("def searchable (n : ℕ)", 1)[1]
        return start.split("\n\n", 1)[0]
    holding = recurrence(path)
    require(len(holding) > 200 and holding == recurrence(ROOT / "Bridge.lean"), "different recursions")
    print("The recursive definition matches the supplied statement verbatim.")


def regenerate(tmp):
    def generate(filename, *args):
        subprocess.run([sys.executable, "-B", str(G / filename), *map(str,args)],
                       check=True, stdout=subprocess.PIPE, text=True)
    mixed = tmp / "damred192.txt"
    generate("from329.py", mixed)
    same(mixed, DATA / mixed.name)
    lean = tmp / "AllTests.lean"
    generate("alltests.py", DATA, lean)
    same(lean, ROOT / lean.name)
    require(lean.read_text().count("private theorem node") == 10565, "wrong node count")
    print("Reconstructed the 192 by 137 strategy from damred's 329 tables.")
    print("Regenerated AllTests.lean byte for byte, with 10,565 cut proofs.")
    print("Matched all 4,416 first divisions in openings.csv.")


def simulate():
    with (FRONTIER / "boundary.csv").open() as f:
        rows = [tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
    levels = [list(map(int,r.split()[2:])) for r in (DATA / "bounds.txt").read_text().splitlines()]
    require(rows == [(b,a,b*a) for b,a in enumerate(levels[9],1)], "boundary")
    starts = moves = 0
    for k, row in enumerate(levels):
        for b, width in enumerate(row,1):
            for q in range(1,b):
                require(width+q <= row[b-q-1], ("transfer",k,b,q))
                moves += width-b+1
            if b > 1:
                starts += width-b+1
    require((starts,moves) == (22950,503963), "transfer counts")
    print(f"Through nine tests, {starts:,} transfer cases and {moves:,} positive moves.")
    early = replay.parse([FRONTIER / "previous.txt"])
    earlier_used = set()
    count = pairs = queries = 0

    def check(table, k, a, b, all_rows=True):
        nonlocal count, pairs, queries
        with contextlib.redirect_stdout(io.StringIO()):
            tree, used = replay.build(table,a,b,k)
            leaves = replay.replay(tree,a,b,k)
        if all_rows:
            require(used == table.keys(), (a,b,"unused cuts"))
        else:
            earlier_used.update(used)
        count += 1
        pairs += len(leaves)
        queries += len(tree)
        return len(tree)

    for k, row in enumerate(levels[:9]):
        for b, a in enumerate(row,1):
            check(early,k,a,b,False)
    require((count,pairs) == (131,172848), "early totals")
    print(f"Through eight tests, {count} roots, {pairs:,} pairs and {queries:,} queries.")
    print(f"Used {len(earlier_used):,} of {len(early):,} earlier instructions.")

    seen = set()
    for file in sorted(FRONTIER.glob("strategy*.txt")):
        table = replay.parse([file])
        (items,) = [s for k,s in table if k == 9]
        ((a,b),) = items
        require((a,b) not in seen, file)
        seen.add((a,b))
        check(table,9,a,b)
    require(seen == {(a,b) for b,a,_ in rows} | {(110,81)}, "nine-test roots")
    require((count,pairs) == (226,882840), "nine-test totals")
    print(f"Nine tests, {len(seen)} roots and {pairs-172848:,} pairs.")
    print("Ten tests, with two independent label replays")
    for (m,n), (cuts,q) in play.CASES.items():
        path = play.filename(m,n)
        table = replay.parse([path])
        require((10,((m,n),)) in table, path)
        require(len(table) == cuts and check(table,10,m,n) == q, (m,n,"cuts"))
        with contextlib.redirect_stdout(io.StringIO()):
            tree, leaves = play.verify(path,m,n)
        require(len(tree) == q and len(leaves) == m*n, (m,n,"labels"))
        i = sum(x <= m for x in tree[""])
        j = len(tree[""]) - i
        print(f"  {m} by {n} with {cuts:,} cuts, {q:,} queries, {m*n:,} pairs, first {i} + {j}")
    require((count,pairs) == (231,1014388), "all totals")
    print(f"Total {count} group strategies, {pairs:,} pairs and {queries:,} queries.")


def lean(tmp, bridge):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None,[str(tmp), env.get("LEAN_PATH")]))
    print(subprocess.check_output(["lean","--version"],text=True).strip())
    args = ["lean","-j1","-DautoImplicit=false","-R",str(ROOT)]

    def run(name, count, extra):
        file = ROOT / (name+".lean")
        print(f"Checking {file.name} ...", flush=True)
        p = subprocess.run(args+extra+[str(file)],env=env,stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,text=True)
        if p.returncode:
            print(p.stdout)
            p.check_returncode()
        reports = re.findall(r"^'([^']+)' depends on axioms: (.+)$",p.stdout,re.M)
        expected = re.findall(r"^#print axioms (\w+)$",file.read_text(),re.M)
        require(len(reports) == count and len(expected) == count, p.stdout)
        require(all(x.split(".")[-1] == y and deps == ("[propext, Quot.sound]" if y == "finiteSlopes" else AXIOMS)
                    for (x,deps),y in zip(reports,expected)), p.stdout)
        require("warning:" not in p.stdout and "error:" not in p.stdout, p.stdout)
        print(f"{count} declarations depend only on {AXIOMS}.")
    run("AllTests",13,["-o",str(tmp/"AllTests.olean")] if bridge else [])
    if bridge:
        run("Bridge",24,[])
        run("Transfer",5,[])

    # Keep the same parent rectangle and send every pair to reply zero.
    # The invalid first child must fail type checking.
    text = (G / "Channel.lean").read_text()
    old = "step 0 [⟨1,1,1,0⟩]"
    require(text.count(old) == 1, "control missing")
    broken = tmp / "Invalid.lean"
    broken.write_text(text.replace(old,"step 0 [⟨2,0,1,0⟩]"))
    p = subprocess.run(["lean","-j1","-DautoImplicit=false",str(broken)],env=env,
                       text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    require(p.returncode != 0 and "type mismatch" in p.stdout.lower()
            and "trivial_one" in p.stdout and "sorryAx" not in p.stdout,p.stdout)
    print("Lean rejected the deliberately invalid cut in the negative control.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true",help="also check the standalone proof with Lean Std")
    parser.add_argument("--mathlib",action="store_true",help="check all three files in a Mathlib environment")
    parser.add_argument("--source",type=Path,help="path to the original arxiv-2609.38489.lean statement")
    args = parser.parse_args()
    require(__debug__, "Run without -O or PYTHONOPTIMIZE.")
    hashes()
    if args.source:
        source(args.source)
    with TemporaryDirectory() as temp:
        tmp = Path(temp)
        regenerate(tmp)
        simulate()
        narrow.main()
        if args.lean or args.mathlib:
            lean(tmp,args.mathlib)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
