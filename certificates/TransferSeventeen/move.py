"""Report the certified transfer bounds and a first query on 15 or 16 rows."""

import argparse
import json
from math import comb

from core import ROOT, ensure, known
from curve import FILE, poly

# Necessary loss for k=10,...,47. Checked against the live proof in transfer.py.
FINITE = {
    16: (
        231,
        322,
        443,
        590,
        785,
        1052,
        1314,
        1687,
        2078,
        2572,
        3110,
        3731,
        4503,
        5383,
        6302,
        7306,
        8516,
        9863,
        11326,
        12934,
        14607,
        16525,
        18697,
        21057,
        23613,
        26373,
        29351,
        32557,
        35992,
        39664,
        43581,
        47751,
        52182,
        56882,
        61859,
        67121,
        72676,
        78532,
    ),
    17: (
        247,
        349,
        481,
        653,
        870,
        1140,
        1458,
        1854,
        2326,
        2875,
        3512,
        4249,
        5087,
        6056,
        7176,
        8476,
        9891,
        11460,
        13223,
        15286,
        17574,
        20106,
        22917,
        25945,
        29304,
        32881,
        36851,
        41165,
        45842,
        50903,
        56366,
        62565,
        69334,
        76649,
        84879,
        93252,
        102201,
        112461,
    ),
}
TAIL = {16: (78340, 6140, 316, 8), 17: (105717, 10873, 825, 41, 1)}


def evaluate(coeff, x):
    return sum(a * comb(x, j) for j, a in enumerate(coeff))


def bound(m, k):
    ensure(m in (16, 17) and k >= 0)
    if k < 10:
        return (1 << k) - known(m, k)
    if k < 48:
        return FINITE[m][k - 10]
    return evaluate(TAIL[m], k - 48)


def opening(m, k):
    """Return attainable deficit, selected row count, selected column deficit."""
    ensure(m in (16, 17) and k >= 10)
    r = m - 1
    if k < 48:
        _, p, x = json.loads((ROOT / "plans" / f"bridge-{r}.json").read_text())[str(k)]
        return x[0], p[0], x[1]
    a, left = json.loads((ROOT / "formulas" / (FILE[r] + ".json")).read_text())[0]
    return poly(r, k), a, evaluate(left, k - 48)


def size(k, d):
    return str((1 << k) - d) if k <= 200 else f"2^{k} - {d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "rows", type=int, choices=[16, 17], help="rows before moving an item"
    )
    parser.add_argument("tests", type=int)
    args = parser.parse_args()
    m, k = args.rows, args.tests
    if k < 0:
        parser.error("the test budget must be nonnegative")
    a = bound(m, k)
    if k < 10 and known(m, k) < m:
        print("No searchable rectangle with width at least", m, "at this budget.")
        return
    print("Upper bound at", m, "rows =", size(k, a))
    if k < 10:
        b = (1 << k) - known(m - 1, k)
        print("Attained width at", m - 1, "rows =", size(k, b))
        print("Use the earlier frontier for the strategy.")
    else:
        b, r, x = opening(m, k)
        print("Attained width at", m - 1, "rows =", size(k, b))
        print("First query selects", r, "rows and", size(k - 1, x), "columns.")
    ensure(a > b)
    print("Guaranteed gain in width >=", a - b)


if __name__ == "__main__":
    main()
