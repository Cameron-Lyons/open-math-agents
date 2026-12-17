"""Check this archive, compare the stated question and replay the Lean supplements."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SOURCES = ("BoundaryChains", "CornerMass", "LinearScales", "LinkAverages",
           "RadialTest", "SideEquations")


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def integrity():
    names = {s + ".lean" for s in SOURCES}
    names.update(("diameter.typ", "diameter.pdf", "style.typ", "check.py", "axioms.txt", "README.md"))
    lines = (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    expected = [sha256((ROOT / name).read_bytes()).hexdigest() + "  " + name
                for name in sorted(names)]
    check(expected == lines, "SHA256SUMS differs from the files in the package")
    print("Verified all 12 file digests.", flush=True)


def compare(statement):
    upstream = statement.read_text(encoding="utf-8")
    local = (ROOT / "BoundaryChains.lean").read_text(encoding="utf-8")

    def compact(text):
        return "".join(text.split())

    for start, stop in (("abbrev E3", "/--"), ("def IsTriangleSet", "/--"),
                        ("def IsFacet", "theorem main")):
        tail = upstream[upstream.index(start):]
        check(compact(tail[:tail.index(stop)]) in compact(local), "Difference in " + start)
    claim = upstream.split("theorem main :", 1)[1].split(":= by", 1)[0]
    question = local.split("def Question : Prop :=", 1)[1].split("def Chains", 1)[0]
    check(compact(claim) == compact(question), "The propositions differ")
    print("Matched the three definitions and the full existence claim up to whitespace.", flush=True)


def formal(project):
    reports = (ROOT / "axioms.txt").read_text(encoding="utf-8").splitlines()
    names = []
    for stem in SOURCES:
        path = ROOT / (stem + ".lean")
        code = path.read_text(encoding="utf-8")
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b", code),
              "Check source for unverified steps in " + path.name)
        names.extend(line.split()[-1] for line in code.splitlines()
                     if line.startswith("#print axioms "))
    check(len(names) == len(set(names)) == len(reports) == 40, "Unexpected number of theorems")
    for name, line in zip(names, reports):
        check(line == f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]", line)
    if project is None:
        print("Validated the 40 saved axiom reports. Use --lean PROJECT to recompile.")
        return
    fresh = []
    for stem in SOURCES:
        source = ROOT / (stem + ".lean")
        print("Checking", source.name, flush=True)
        run = subprocess.run(["lake", "env", "lean", "-j1", "-DautoImplicit=false", str(source)],
                             cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check(run.returncode == 0, run.stdout)
        fresh.extend(run.stdout.splitlines())
    check(fresh == reports, "Lean produced different output\n" + "\n".join(fresh))
    print("Recompiled all six files and matched 40 axiom reports.", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--statement", type=Path, help="path to statements/mo-376462.lean")
    parser.add_argument("--lean", type=Path, metavar="PROJECT", help="prepared Lake project with Mathlib")
    args = parser.parse_args()
    integrity()
    if args.statement:
        compare(args.statement)
    formal(args.lean)
    print("The geometric diameter theorem is a written proof.")
