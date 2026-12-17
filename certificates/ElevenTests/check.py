"""Check the eleven-test bounds with Python 3.9+ and a C++17 compiler.

    python3 -B check.py
    python3 -B check.py --full --jobs 4

The first command takes the rectangle bounds in bounds.txt as inputs.
The second also derives each of the required rectangle upper bounds.
"""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
E = ROOT / "earlier"

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def upper_inputs():
    data = [list(map(int, s.split())) for s in (ROOT/"bounds.txt").read_text().splitlines()]
    require(len(data) == 10, "budgets")
    for k, (level, count, *widths) in enumerate(data):
        require(level == k and len(widths) == count and widths[0] == 2**k, "row header")
        require(widths == sorted(widths, reverse=True) and widths[-1] >= count, "shape")
    cpp = (E/"census.cpp").read_text()
    s = cpp.split("const State frontier[] =")[1].split(";", 1)[0].strip()
    table = ast.literal_eval(s.replace("{", "[").replace("}", "]"))
    require(table == [[0] + row[2:] for row in data[:9]], "different earlier tables")
    # Constant runs need only their first obstruction, by restriction.
    # Width 512 is the binary bound with the other item fixed.
    widths = data[9][2:]
    pairs = [(v+1, b) for b, v in enumerate(widths, 1)
             if b > 1 and v < widths[b-2]]
    pairs.append((len(widths)+1, len(widths)+1))
    require([b for a, b in pairs] == [69, 70, *range(72,93), 95], "obstruction indices")
    require(all(1 <= b <= a <= 256 for a, b in pairs), "obstruction sizes")
    return pairs

def build(tmp, src):
    binary = tmp / src.stem
    cmd = [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", str(src), "-o", str(binary)]
    subprocess.run(cmd, check=True)
    return binary

def run(cmd, last, echo=False):
    r = subprocess.run(list(map(str, cmd)), text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if r.returncode or r.stdout.splitlines()[-1:] != [last]:
        print(r.stdout[-2400:], file=sys.stderr)
        raise RuntimeError(f"verification failed in {cmd[0]}")
    if echo:
        print(r.stdout, end="", flush=True)
    return r.stdout

def rectangles(tmp, cases, jobs):
    check8 = build(tmp, E/"early8.cpp")
    summary = "Verified 130 exclusions, 4758 first cuts, 27108 distinct six-test lists."
    run([check8, E/"first.txt"], summary)
    print(summary, flush=True)
    check9 = build(tmp, E/"census.cpp")
    def exclude(pair):
        a, b = pair
        cmd = [check9, E/"first.txt", E/"second.txt", a, b]
        log = run(cmd, f"EXCLUDED {a} x {b} in nine tests")
        cuts = re.search(r"^First cuts (\d+)$", log, re.M)
        pending = re.search(r"^Six-test states to check (\d+)$", log, re.M)
        require(cuts and pending, (a, b))
        print(f"Excluded {a} x {b} with {cuts[1]} mixed lists and {pending[1]} six-test lists.",
              flush=True)
        return a, b
    priority = [85, 79, 82, 86, 77, 73, 75, 95]
    order = sorted(cases, key=lambda x: priority.index(x[1]) if x[1] in priority else 99)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        complete = list(pool.map(exclude, order))
    require(sorted(complete) == sorted(cases), "incomplete rectangle checks")
    print("Verified all 24 required nine-test exclusions.", flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="also derive the earlier upper bounds")
    mode.add_argument("--earlier", action="store_true", help="only derive the earlier upper bounds")
    parser.add_argument("--jobs", type=int, default=1, help="parallel rectangle checks")
    args = parser.parse_args()
    require(args.jobs > 0, "specify a positive job count")
    cases = upper_inputs()
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        if args.full or args.earlier:
            rectangles(tmp, cases, args.jobs)
        if args.earlier:
            return
        if not args.full:
            print("Using bounds.txt as input. Use --full to verify it from scratch.", flush=True)
        subprocess.run([sys.executable, "-B", str(ROOT/"lower.py")], check=True)
        exe = build(tmp, ROOT/"upper.cpp")
        run([exe, ROOT/"bounds.txt", ROOT/"prices.txt"], "EXCLUDED 330 items in eleven tests.", True)
    if args.full:
        print("Full check passed. The eleven-test maximum is 329.")
    else:
        print("Both checks passed with the supplied rectangle bounds.")

if __name__ == "__main__":
    main()
