"""Reproduce the finite checks and optionally check the PDF and Lean lemmas."""
from argparse import ArgumentParser
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REPORTS = ("TwoPrefix", "Chords", "PairAllocation", "Excess")
EXPECTED = """OK 64 masks 8 paths 9 cells 23 blocks 1364
OK 128 masks 24 paths 25 cells 111 blocks 5460
OK 256 masks 25 paths 80 cells 647 blocks 21844
"""


def check(ok, what):
    if not ok:
        raise ValueError(what)


def from_pdf(masks):
    import pymupdf
    pattern = r"(?:[567] [57]|[a-f0-9]{16}|[a-f0-9]{32}|[a-f0-9]{64})"
    with pymupdf.open(ROOT / "proof.pdf") as paper:
        recovered = [s.strip() for page in list(paper)[-2:]
                     for s in page.get_text().splitlines() if re.fullmatch(pattern, s.strip())]
    check(recovered == masks.splitlines() and len(recovered) == 60, "different PDF input")
    print("All 60 lines recovered in order from the manuscript.", flush=True)
    return "\n".join(recovered) + "\n"


def finite(masks):
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "blocks"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        str(ROOT / "blocks.cpp"), "-o", str(exe)], check=True)
        result = subprocess.run([str(exe)], text=True, capture_output=True, input=masks)
        check(result.returncode == 0 and result.stdout == EXPECTED, (result.stdout, result.stderr))
        print(result.stdout, end="", flush=True)
        # Toggle label zero's first decision. This destroys balance.
        tokens = masks.split()
        tokens[2] = f"{int(tokens[2], 16) ^ 1:016x}"
        result = subprocess.run([str(exe)], text=True, capture_output=True, input=" ".join(tokens))
        check(result.returncode == 1 and "cell size" in result.stderr, result.stderr)
        print("Single-bit control rejected.", flush=True)


def formal(project):
    reports = (ROOT / "axioms.txt").read_text().splitlines()
    names = [line.split()[-1] for name in REPORTS
             for line in (ROOT / (name + ".lean")).read_text().splitlines()
             if line.startswith("#print axioms ")]
    check(len(names) == len(set(names)) == len(reports) == 25, "wrong axiom report count")
    for theorem, line in zip(names, reports):
        check(line in [f"'{theorem}' depends on axioms: [{ax}]" for ax in
                       ("propext, Quot.sound", "propext, Classical.choice, Quot.sound")], line)
    if project is None:
        print("Checked the saved reports. Supply --lean PROJECT to recompile the four files.", flush=True)
        return
    output = []
    for name in REPORTS:
        source = ROOT / (name + ".lean")
        print("Checking", source.name, flush=True)
        result = subprocess.run(["lake", "env", "lean", "-j1", "-DautoImplicit=false", str(source)],
                                cwd=project, text=True, stdout=subprocess.PIPE)
        check(result.returncode == 0, result.stdout)
        output.extend(result.stdout.splitlines())
    check(output == reports, "fresh axiom reports differ from the recorded ones")
    print("Recompiled all four supplements and matched 25 reports.", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="read masks back from the PDF using PyMuPDF")
    parser.add_argument("--lean", type=Path, metavar="PROJECT",
                        help="run Lean in a prepared Lake project with Mathlib v4.33.1")
    parser.add_argument("--second", action="store_true", help="also run the independent SciPy verifier")
    args = parser.parse_args()
    data = (ROOT / "schedule.txt").read_text()
    finite(from_pdf(data) if args.pdf else data)
    formal(args.lean)
    if args.second:
        subprocess.run([sys.executable, "-B", str(ROOT / "replay.py")], check=True)
