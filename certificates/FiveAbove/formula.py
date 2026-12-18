"""Eventual optimal widths for 2^d + 5 rows, d >= 4.

Print the full polynomial with --degree d. With --tests k, return a
symbolic width instead of constructing the integer 2^k. An evaluation
below the proved threshold is explicitly distinguished from a theorem.
"""

import argparse
from math import comb


def C(n, i):
    """Polynomial binomial, including at negative n, for extracting coefficients."""
    if n < 0:
        return (-1) ** i * comb(i - 1 - n, i)
    return comb(n, i)


def B(d, k):
    p = 1 << d
    return (
        1
        + sum(C(k - (1 << i), i + 1) for i in range(d))
        + sum(C(k - p - i, d) for i in range(1, 5))
    )


def correction(d, k):
    total = 12 * k - 60 + sum(C(k - a, 2) for a in (7, 8, 9, 11, 11, 12))
    for i in range(3, d):
        r = 1 << i
        total += sum(
            C(k - a, i) for a in (r + 2, r + 3, r + 4, 2 * r + 3, 2 * r + 3, 2 * r + 4)
        )
    return total


def deficit(d, k):
    if d < 4:
        raise ValueError("The theorem assumes d >= 4.")
    return B(d, k) + correction(d, k)


def differences(xs):
    row = []
    while xs:
        row.append(xs[0])
        xs = [b - a for a, b in zip(xs, xs[1:])]
    return tuple(row)


def coefficients(d):
    """Return the coefficients of binom(k,i) in the deficit."""
    return differences([deficit(d, k) for k in range(d + 1)])


# Rows 37, 69, 133, 261. Base for the lower bound, start, rotation length.
EXAMPLES = {
    5: (381, 600, 160),
    6: (2174, 2700, 440),
    7: (12288, 15000, 1500),
    8: (65536, 75000, 6300),
}


def threshold(d):
    return EXAMPLES[d][1] if d in EXAMPLES else 5 * ((1 << d) + 5) ** 7


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=5)
    parser.add_argument("--tests", type=int)
    args = parser.parse_args()
    d = args.degree
    if d < 4:
        parser.error("degree must be at least four")
    print("Rows", (1 << d) + 5)
    print("Opening", 4, "+", (1 << d) + 1)
    print("Deficit coefficients in binom(k,i)", coefficients(d))
    print("Sufficient starting budget", threshold(d))
    if args.tests is not None:
        k = args.tests
        if k < threshold(d):
            print(
                "Polynomial evaluation only, outside the guarantee in this paper",
                deficit(d, k),
            )
        else:
            print(f"Exact width 2^{k} - {deficit(d, k)}")
