"""Verify transfer from (n,m) to (n+1,m-1) for a fixed range of m."""

import json
from math import comb

from core import ROOT, ensure, known
from curve import START, newton, poly, subtract
from positive import NINE, check
from upper import unit, verify

MAX_M = 15
SPECIAL = {(14, 10): 190, (15, 10): 211, (15, 11): 291}


def little(h, k):
    return (1 << k) - known(h, k)


def tail_gap(r, k, proposed):
    if r >= 15:
        # For any first split, compare a necessary bound with the
        # constructed deficit at height r-1, plus the required unit.
        needed = newton(lambda x: 1 + poly(r - 1, k + 3 * x))

        def bound(h, scale=1):
            return newton(
                lambda x: (
                    scale
                    * sum(
                        c * comb(k - 41 + 3 * x, i) for i, c in enumerate(proposed[h])
                    )
                )
            )

        for a in range(r // 2 + 1):
            b = r - a
            options = [bound((b,), 2), bound((b, a) if a else (b,))]
            if b == 12:
                options.append(newton(lambda x: 2 * poly(12, k - 1 + 3 * x)))
            ensure(any(min(subtract(v, needed)) >= 0 for v in options), r, k, a)
        return

    def d(h, x):
        t = k + 3 * x
        if h == r and h >= 13:
            return sum(c * comb(t - 40, i) for i, c in enumerate(proposed[(h,)]))
        return little(h, t) if h <= 8 else poly(h, t)

    diff = newton(lambda x: d(r, x) - d(r - 1, x))
    ensure(diff[0] > 0 and min(diff) >= 0, r, k, diff)


def transfer(proposed):
    # Through nine tests read all ordered pairs with n >= m.
    count = 0
    for k in range(10):
        for m in range(2, (1 << k) + 1):
            n = known(m, k)
            if n < m:
                break
            ensure(known(m - 1, k) >= n + 1)
            count += n - m + 1
    print("Earlier frontier, pairs with m >= 2:", count)
    plans = {}
    for h in range(10, MAX_M):
        stem = "10" if h == 10 else "bridge-" + str(h)
        plans[h] = json.loads((ROOT / "plans" / (stem + ".json")).read_text())
        ensure(set(plans[h]) == set(map(str, range(10, START[h]))))
    for (m, k), threshold in SPECIAL.items():
        proof = ROOT / "proofs" / f"{m}-{k}.json.gz"
        print("Special bound", m, k, dict(verify(m, k, threshold, proof)))
    gaps = {r: [] for r in range(2, MAX_M + 1)}
    for k in range(10, 48):
        possible = {r: little(r, k) for r in range(1, 9)}
        possible[9] = NINE[str(k)][1][0]
        for h in range(10, MAX_M):
            if k >= START[h]:
                possible[h] = poly(h, k)
            else:
                a, p, x = plans[h][str(k)]
                possible[h], _ = check(h, k, p, x, a)
        for m, group in gaps.items():
            necessary = little(m, k) if m <= 8 else unit(k, (m,))
            necessary = max(necessary, SPECIAL.get((m, k), 0))
            gap = necessary - possible[m - 1]
            ensure(gap > 0, m, k, gap)
            group.append((gap, k))
    # The largest height needs only a lower bound, available from the
    # simultaneous induction starting at t = 40. All other expressions
    # are cubic or lower along each residue class modulo three.
    for r, group in gaps.items():
        for k in (48, 49, 50):
            tail_gap(r, k, proposed)
        print("m", r, "minimum (gap, tests) over 10 to 47:", min(group))
