"""Reproduce the lower bound, the four uniform checks and numerical openings."""

import subprocess
import sys
from pathlib import Path

if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    for filename in ("gains.py", "checks.py"):
        subprocess.run([sys.executable, "-B", filename], cwd=root, check=True)
    for d in range(5, 9):
        subprocess.run(
            [sys.executable, "-B", "opening.py", "--degree", str(d)],
            cwd=root,
            check=True,
        )
    print("All checks passed.")
