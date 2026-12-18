"""Check explicit adaptive strategies, including all base cases."""

import json
from collections import Counter

from core import ROOT, ensure, known, loss
from curve import START, poly

TEN = json.loads((ROOT / "plans" / "10.json").read_text())

NINE = json.loads((ROOT / "plans" / "nine-rows.json").read_text())
BRIDGES = {
    r: json.loads((ROOT / "plans" / f"bridge-{r}.json").read_text()) for r in (11, 12)
}


def check_nine():
    ensure(set(NINE) == set(map(str, range(9, 54))))
    counts = Counter()
    for k in range(9, 54):
        p, y = NINE[str(k)]
        _, c = check(9, k, tuple(map(int, p)), y, 8)
        counts += c
    print("Nine-row plans from 9 to 53:", dict(counts))


def check(H, k, p, X, base=8):
    ensure(base in (8, 9, 10, 11, 12) and H > base)
    rows = iter(p)
    cols = iter(X)
    d = next(cols)
    ensure(type(d) == int and 0 <= d <= 1 << k and 1 <= H <= 16)
    stats = Counter()

    def walk(q, state):
        ensure(
            q >= 0
            and all(
                type(a) == type(w) == int and a > 0 and 0 <= w <= 1 << q
                for a, w in state
            )
        )
        ensure(sum(a for a, w in state) <= H)
        if all(a == 1 for a, w in state):
            stats["forests"] += 1
            widths = sorted((w for r, w in state), reverse=True)
            for j in range(1, len(state) + 1):
                ensure(sum(widths[:j]) <= j * (1 << q) - loss(j, q), q, state, j)
            return
        if len(state) == 1 and state[0][0] <= base:
            r, w = state[0]
            if r <= 8 or q < 9 or (q == 9 and r >= 10):
                ensure(w <= known(r, q), q, r, w)
            elif r == 9:
                P, Y = NINE[str(q)]
                v, _ = check(9, q, tuple(map(int, P)), Y, 8)
                ensure(w <= 2**q - v, r, q, w, v)
            elif r == 10:
                # Finite plans and polynomial strategies are checked by verify.py.
                v = TEN[str(q)][2][0] if q < START[10] else poly(10, q)
                ensure(w <= (1 << q) - v, r, q, w, v)
            elif r in BRIDGES:
                cut, instructions, values = BRIDGES[r][str(q)]
                v, _ = check(r, q, instructions, values, cut)
                ensure(w <= (1 << q) - v, r, q, w, v)
            else:
                raise ValueError((r, q, w))
            stats["rectangle"] += 1
            return
        ensure(q > 0)
        g = [[], [], []]
        stats["choices"] += 1
        for a, w in state:
            x = next(rows)
            i = next(cols)
            j = next(cols)
            ensure(all(type(u) == int for u in (x, i, j)) and 0 <= x <= a)
            left = (1 << (q - 1)) - i
            right = (1 << (q - 1)) - j
            ensure(0 <= left <= w and left + right == w)
            if x:
                g[2].append((x, left))
                g[1].append((x, right))
            if a > x:
                g[1].append((a - x, left))
                g[0].append((a - x, right))
        for s in g[::-1]:
            walk(q - 1, s)

    walk(k, [(H, (1 << k) - d)])
    ensure(not list(rows) and not list(cols))
    return d, stats
