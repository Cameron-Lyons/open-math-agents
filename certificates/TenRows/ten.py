"""Look up the optimal width and an opening test for ten rows."""

import argparse
import json
from math import comb

from core import ROOT, ensure, known

EARLY = json.loads((ROOT / "plans" / "10.json").read_text())
POLYNOMIAL = json.loads((ROOT / "formulas" / "ten.json").read_text())


def deficit(k):
    """Exact loss from 2**k for nonnegative integer k."""
    if k < 0:
        raise ValueError("Use a nonnegative test budget.")
    if k < 10:
        return (1 << k) - known(10, k)
    if k < 36:
        return EARLY[str(k)][2][0]
    x = k - 36
    return 8600 + 886 * x + 60 * comb(x, 2) + 2 * comb(x, 3)


def width(k):
    d = deficit(k)
    return (1 << k) - d


def first_test(k):
    """Return the selected row count and column count at maximum width."""
    if k < 10:
        raise ValueError("The opening theorem starts at ten tests.")
    if k < 36:
        _, rows, losses = EARLY[str(k)]
        return rows[0], (1 << (k - 1)) - losses[1]
    a, c = POLYNOMIAL[0]
    loss = sum(v * comb(k - 36, j) for j, v in enumerate(c))
    return a, (1 << (k - 1)) - loss


def minimum_tests(n):
    if n <= 0:
        raise ValueError("Use a positive number of columns.")
    # Fixing the row gives the lower limit. Four tests identify the row.
    lo = (n - 1).bit_length()
    return next(k for k in range(lo, lo + 5) if width(k) >= n)


def validate():
    early = (0, 0, 0, 0, 4, 12, 33, 82, 189, 419)
    ensure(tuple(map(width, range(10))) == early)
    ensure(width(10) == 898 and first_test(10) == (3, 442))
    ensure(minimum_tests(898) == 10 and minimum_tests(899) == 11)
    ensure(width(36) == 68719468136)
    for k in [*range(4, 100), 1000]:
        n = width(k)
        ensure(minimum_tests(n) == k and minimum_tests(n + 1) == k + 1)
        if k >= 10:
            a, x = first_test(k)
            ensure(a == (3 if k < 28 else 2))
            ensure(0 <= x <= (1 << (k - 1)) and 0 <= n - x <= (1 << (k - 1)))
    print("Lookup checks passed.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("tests", nargs="?", type=int, help="number of available tests")
    g.add_argument("--width", type=int, help="find the minimum budget for this width")
    g.add_argument("--check", action="store_true", help="test the lookup functions")
    args = p.parse_args()
    if args.check:
        validate()
        return
    if args.width is not None:
        if args.width <= 0:
            p.error("A width must be positive.")
        k = minimum_tests(args.width)
        print("Minimum tests", k)
    else:
        k = args.tests
        if k < 0:
            p.error("A budget must be nonnegative.")
    if k > 2000:
        print(f"Maximum width 2^{k} - {deficit(k)}")
        a, c = POLYNOMIAL[0]
        loss = sum(v * comb(k - 36, j) for j, v in enumerate(c))
        print(f"At maximum width select {a} rows and 2^{k - 1} - {loss} columns.")
        return
    print("Maximum width", width(k))
    print("Deficit", deficit(k))
    if k >= 10:
        a, x = first_test(k)
        print(f"At maximum width select {a} rows and {x} columns.")


if __name__ == "__main__":
    main()
