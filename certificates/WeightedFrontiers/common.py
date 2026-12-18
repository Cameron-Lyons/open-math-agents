from math import comb

T = 150
ORDER = 4


def check(test, *detail):
    if not test:
        raise ValueError(detail)


def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b - a for a, b in zip(v, v[1:])]
    return tuple(out)


def coefficients(f, base, step=2):
    return differences([f(base + step * j) for j in range(ORDER + 1)])


# Smaller side of the first cut and the polynomial in C(k,i), i = 0,...,4.
RULES = {
    22: (5, (28332, -5461, 838, -92, 6)),
    23: (6, (34144, -6569, 1003, -109, 7)),
}
LOWER = {22: 37, 23: 58}


def goal(h, k):
    return sum(c * comb(k, i) for i, c in enumerate(RULES[h][1]))


def target(h, base, step=2):
    return coefficients(lambda k: goal(h, k), base, step)


def advance(a):
    return tuple(x + y for x, y in zip(a, a[1:] + (0,)))


def slack(a, b):
    check(len(a) == len(b) == ORDER + 1)
    return tuple(x - y for x, y in zip(a, b))


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def partitions(n, cap):
    if n == 0:
        yield ()
    for r in range(1, min(n, cap) + 1):
        for tail in partitions(n - r, r):
            yield (r,) + tail
