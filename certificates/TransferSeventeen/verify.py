"""Replay all certificates with Python 3.9+ and its standard library."""

import argparse
import json
from collections import Counter

import upper
from core import ROOT, ensure
from curve import START, check_series
from external import fast
from opening import opening
from positive import check, check_nine
from transfer import MAX_M, transfer
from upper import unit, verify


def finite(r):
    plans = json.loads((ROOT / "plans" / f"{r}.json").read_text())
    ensure(set(plans) == set(map(str, range(10, START[r]))))
    forced = Counter()
    pos = Counter()
    neg = Counter()
    for k in range(10, START[r]):
        base, p, x = plans[str(k)]
        d, c = check(r, k, p, x, base)
        if r == 10:
            forced += opening(k, d, p[0])
        pos += c
        proof = ROOT / "proofs" / f"{r}-{k}.json.gz"
        if proof.exists():
            z = verify(r, k, d, proof)
        else:
            ensure(unit(k, (r,)) >= d, r, k, d)
            z = Counter(projection=1)
        neg += z
        print(r, k, d, (1 << k) - d, c["choices"], z["weighted"])
    print(r, "construction", dict(pos), "exclusion", dict(neg))
    print("Forced opening:", dict(forced))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--ten", action="store_true", help="verify the ten-row theorem only"
    )
    parser.add_argument(
        "--engine", type=str, help="path to your compiled weights.cpp executable"
    )
    parser.add_argument(
        "--compare",
        action="store_true",
        help="recompute and compare every table entry in Python and C++",
    )
    args = parser.parse_args()
    if args.compare and not args.engine:
        parser.error("--compare requires --engine")
    check_nine()
    proposed = check_series(12 if args.ten else MAX_M)
    h, t = (10, 35) if args.ten else (MAX_M, 47)
    if args.engine:
        upper.TABLE = fast(args.engine, h, t)
        if args.compare:
            ensure(upper.TABLE == upper.compute(h, t))
    else:
        upper.prepare(h, t)
    finite(10)
    if not args.ten:
        transfer(proposed)
    print("All checks passed.")


if __name__ == "__main__":
    main()
