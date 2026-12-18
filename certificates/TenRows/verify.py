"""Replay all certificates with Python 3.9+ and its standard library."""

import argparse
import json
from collections import Counter

from core import ROOT, ensure
from curve import START, check_series
from opening import opening
from positive import check, check_nine
from transfer import MAX_M, transfer
from upper import prepare, unit, verify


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
    args = parser.parse_args()
    check_nine()
    proposed = check_series(12 if args.ten else MAX_M)
    if args.ten:
        prepare(10, 35)
    else:
        prepare(MAX_M, 47)
    finite(10)
    if not args.ten:
        transfer(proposed)
    print("All checks passed.")


if __name__ == "__main__":
    main()
