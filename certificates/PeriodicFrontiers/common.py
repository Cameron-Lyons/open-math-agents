from math import comb

T = 198
PERIOD = 6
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


def coefficients(f, base, step=PERIOD):
    return differences([f(base + step * j) for j in range(ORDER + 1)])


# Smaller side of the first cut and the polynomial in C(k,i), i = 0,...,4.
RULES = {
    20: (3, (16718, -3258, 510, -58, 4)),
    24: (7, (39821, -7659, 1167, -126, 8)),
    25: (8, (45295, -8724, 1330, -143, 9)),
}
LOWER = {20: 33, 24: 50, 25: 83}


def goal(h, k):
    value = sum(c * comb(k, i) for i, c in enumerate(RULES[h][1]))
    if h == 24:
        return value - k // 2
    if h == 25:
        return value - k // 6 - int(k % 6 == 4)
    return value


def target(h, base, step=PERIOD):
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

