"""Reconstruct a seven-test price inequality from 16 small integer lists."""

from functools import lru_cache

from core import ROOT, WIDTHS, ensure, known

LABEL = 2_000_000_000
UNIT = 1_000_000
FACTOR = 200


def shapes(t):
    return [(0, 0)] + sorted(
        (a, b) for b, largest in enumerate(WIDTHS[t], 1) for a in range(b, largest + 1)
    )


def layer(t):
    """The empty shape is numbered zero. Complement symmetry is local here."""
    prev = {p: j for j, p in enumerate(shapes(t - 1))}

    def slot(a, b):
        if not a or not b:
            return 0
        return prev.get((max(a, b), min(a, b)), -1)

    out = [[]]
    for a, b in shapes(t)[1:]:
        choices = []
        for i in range(1 + a // 2):
            for j in range(1 + b):
                if 2 * i == a and 2 * j > b:
                    continue
                if i * (b - j) + (a - i) * j > 3 ** (t - 1):
                    continue
                z = slot(i, j), slot(a - i, b - j), slot(i, b - j), slot(a - i, j)
                if min(z) >= 0:
                    choices.append(z)
        ensure(choices, t, a, b)
        out.append(choices)
    return out


def base_lists():
    area = [[a * b for a, b in shapes(t)] for t in range(4)]
    steps = [None] + [layer(t) for t in range(1, 4)]

    @lru_cache(None)
    def allowed(t, s):
        if sum(area[t][j] for j in s) > 3**t:
            return False
        # Deleting isolated edges preserves searchability.
        q = tuple(j for j in s if j > 1)
        if len(q) < 2:
            return True
        ensure(t > 0)
        return assign(t, q, (), (), ())

    @lru_cache(None)
    def append(s, a, b=0):
        return tuple(sorted(s + tuple(j for j in (a, b) if j)))

    @lru_cache(50000)
    def assign(t, remaining, x, y, z):
        if not remaining:
            return True
        for a, b, c, d in steps[t][remaining[-1]]:
            mixed = append(z, c, d)
            if not allowed(t - 1, mixed):
                continue
            for i, j in ((a, b), (b, a)):
                first = append(x, i)
                second = append(y, j)
                if allowed(t - 1, first) and allowed(t - 1, second):
                    u, v = sorted((first, second))
                    if assign(t, remaining[:-1], u, v, mixed):
                        return True
                if a == b or x == y:
                    break
        return False

    def extend(s, first, slack):
        if not allowed(3, s):
            return
        yield s + (1,) * slack
        for j in range(first, len(area[3])):
            if area[3][j] <= slack:
                yield from extend(s + (j,), j, slack - area[3][j])

    lists = list(extend((), 2, 27))
    allowed.cache_clear()
    assign.cache_clear()
    append.cache_clear()
    return lists


@lru_cache(None)
def tariff():
    rows = (ROOT / "prices.txt").read_text().splitlines()
    weights = [[0, *map(int, line.split())] for line in rows]
    ensure(len(weights) == 16)
    ensure(all(len(w) == len(shapes(3)) and min(w) >= 0 for w in weights))
    states = base_lists()
    ensure(len(states) == 5616)
    caps = [max(sum(w[i] for i in s) for s in states) for w in weights]
    for t in range(4, 8):
        cuts = layer(t)
        nxt = []
        for pure, mixed in zip(weights[::2], weights[1::2]):
            row = [0]
            for group in cuts[1:]:
                row.append(
                    min(pure[i] + pure[j] + mixed[a] + mixed[b] for i, j, a, b in group)
                )
            nxt.append(row)
        weights = nxt
        caps = [2 * x + y for x, y in zip(caps[::2], caps[1::2])]
    ensure(len(weights) == len(caps) == 1 and caps[0] > 0)
    cost = {p: w * UNIT // caps[0] for p, w in zip(shapes(7), weights[0])}
    print("Seven-test price cap", caps[0], "from", len(states), "three-test lists")
    return cost


@lru_cache(None)
def intercept(r, weight):
    prices = tariff()
    return min(
        FACTOR * weight * (128 - j) + prices[(max(j, r), min(j, r)) if j else (0, 0)]
        for j in range(known(r, 7) + 1)
    )


def support(t, h, code):
    ensure(t == 7)
    w = []
    for r in h:
        code, v = divmod(code, 256)
        w.append(v)
    ensure(code == 0)
    low = sum(intercept(r, v) for r, v in zip(h, w)) - UNIT
    return w, (low + FACTOR - 1) // FACTOR
