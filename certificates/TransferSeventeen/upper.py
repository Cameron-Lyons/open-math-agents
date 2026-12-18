"""Integer lower bounds on deficits and a reader for the finite exclusion proofs."""

import gzip
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path

import resource7
from core import ensure, key, known, loss, marked, relaxed


def profiles(room, cap):
    """Canonical tuples of positive (height, weight) with total height <= room."""
    yield ()
    for r in range(1, min(room, cap[0]) + 1):
        for w in (1, 2):
            if (r, w) <= cap:
                for tail in profiles(room - r, (r, w)):
                    yield ((r, w),) + tail


def allocations(a, b, w):
    """Distribute w units for each column piece among the answers using that piece."""
    for i in range(w + 1) if a * b else [w if a else 0]:
        for j in range(w + 1) if a * b else [w if b else 0]:
            yield (
                ((a, i),) if i else (),
                ((b, j),) if j else (),
                tuple((r, v) for r, v in ((a, w - j), (b, w - i)) if v),
            )


def splits(h):
    """One representative up to complement and permutations of identical blocks."""
    groups = Counter(h)
    variations = []
    for (r, w), n in groups.items():
        vals = list(combinations_with_replacement(range(r + 1), n))
        vals.sort(key=lambda a: sum(abs(2 * x - r) for x in a))
        variations.append(vals)
    for selected in product(*variations):
        f = tuple(a for block in selected for a in block)
        other = tuple(
            r - a for (r, w), block in zip(groups, selected) for a in reversed(block)
        )
        if f <= other:
            yield tuple((a, r - a, w) for a, (r, w) in zip(f, h))


@lru_cache(None)
def options(a, b, w):
    return list(allocations(a, b, w))


def distributions(cuts):
    triples = {((), (), ())}
    for x, y, w in reversed(cuts):
        parts = options(x, y, w)
        triples = {
            (key(p + i), key(q + j), key(m + k))
            for p, q, m in triples
            for i, j, k in parts
        }
    return triples


def profile(h, table, K):
    """All budgets for a single weighted list. See §3 for the dependency order."""
    t0 = sum(w for r, w in h) - max((w for r, w in h if r == 1), default=0)
    if h[0][0] == 1:
        s = sum(w == 2 for r, w in h)
        return [loss(len(h), t) + loss(s, t) for t in range(K + 1)]
    if len(h) == 1 and h[0][0] <= 8:
        r, w = h[0]
        return [w * ((1 << t) - known(r, t)) for t in range(K + 1)]
    whole = all(w == 2 for r, w in h)
    # A mixed profile also has the sum of its two unit-subset bounds.
    if whole:
        other = [0] * (K + 1)
    else:
        both = table[tuple((r, 1) for r, w in h)]
        focus = table[tuple((r, 1) for r, w in h if w == 2)]
        other = [x + y for x, y in zip(both, focus)]
    # best[i] is the least certificate cost for i+1 tests among
    # genuine row splits considered so far. Never store distributions
    # across row splits. The all-mixed bound can skip a full expansion.
    best = [None] * K
    no_split = []
    for cuts in splits(h):
        a = tuple((x, w) for x, y, w in cuts if not y)
        b = tuple((y, w) for x, y, w in cuts if not x)
        if len(a) + len(b) == len(h):
            if a and b:
                no_split.append((table[a], table[b]))
            continue
        m = key((i, w) for x, y, w in cuts for i in (x, y) if i)
        l, r, v = table[a], table[b], table[m]
        # Begin with the projection on the entire mixed child.
        need = [
            (i, x)
            for i, x in enumerate(best)
            if x is None or (x > other[i + 1] and l[i] + r[i] + v[i] < x)
        ]
        if not need:
            continue
        triples = [(table[p], table[q], table[s]) for p, q, s in distributions(cuts)]
        for i, current in need:
            high = other[i + 1]
            for p, q, s in triples:
                value = p[i] + q[i] + s[i]
                if value > high:
                    high = value
                    if current is not None and high >= current:
                        break
            if current is None or high < current:
                best[i] = high
    ensure(all(b is not None for b in best))
    # All unsplit choices contain the current profile in the mixed answer.
    out = [t0]
    for i, b in enumerate(best):
        x = out[i]
        for left, right in no_split:
            x = min(x, left[i] + right[i])
        now = max(other[i + 1], min(b, x + out[i]))
        if whole:
            now += now % 2
        if len(h) == 1 and i < 9:
            now = h[0][1] * ((2 << i) - known(h[0][0], i + 1))
        out.append(now)
    return out


def compute(H, K):
    # For each strict cut, every child of unchanged total height has
    # MORE blocks. Thus only unsplit choices can depend on this profile.
    # Uniform weight two precedes mixtures of the same shape.
    table = {(): [0] * (K + 1)}
    hs = sorted(
        (h for h in profiles(H, (H, 2)) if h and any(w == 2 for r, w in h)),
        key=lambda h: (sum(r for r, w in h), -len(h), any(w == 1 for r, w in h)),
    )
    for h in hs:
        table[h] = profile(h, table, K)
        if all(w == 2 for r, w in h):
            table[tuple((r, 1) for r, w in h)] = [v // 2 for v in table[h]]
    return table


def prepare(H, K):
    global TABLE
    TABLE = compute(H, K)


def W(t, h):
    return TABLE[h][t]


def unit(t, h):
    return W(t, key((a, 1) for a in h))


def cheap(t, groups):
    A, B, C = groups
    shared = {s for a, s in C}
    solo = unit(t, [a for a, s in A if s not in shared]) + unit(
        t, [a for a, s in B if s not in shared]
    )
    paid = {s for a, s in A + B}
    ma = (
        unit(t, [a for a, s in A])
        + unit(t, [a for a, s in B])
        + unit(t, [a for a, s in C if s not in paid])
    )
    return solo, max(ma, solo + unit(t, [a for a, s in C]))


def step(h, p):
    groups = [[], [], []]
    for i, (a, b) in enumerate(zip(h, p)):
        if b:
            groups[0].append((b, 2 * i))
            groups[2].append((b, 2 * i + 1))
        if a > b:
            groups[1].append((a - b, 2 * i + 1))
            groups[2].append((a - b, 2 * i))
    return groups


LABEL = 1234567891


def support(t, h, i):
    ensure(0 <= i < len(h) and h[i] > 1)
    least = relaxed(t, key(h))
    c = marked(t, h[i], key(h[:i] + h[i + 1 :]))
    prior = W(t, key((r, 1 + int(j == i)) for j, r in enumerate(h)))
    n = max(1, least + c + 1 - prior)
    return [n + int(j == i) for j in range(len(h))], n * least + c


def inequality(stack, terms):
    ensure(type(terms) == list and len(terms) > 0 and len(terms) % 4 == 0)
    need = 0
    mult = [[0] * (2 * n) for t, n, g, parent, paid in stack]
    for j in range(0, len(terms), 4):
        col, side, which, c = terms[j : j + 4]
        ensure(all(type(x) == int and x >= 0 for x in (col, side, which, c)))
        ensure(col < len(stack) and side <= 2 and which > 0 and c > 0)
        t, _, f, _, _ = stack[col]
        tar = []
        if which >= LABEL:
            h = tuple(r for r, s in f[side])
            if which >= resource7.LABEL:
                coeff, bound = resource7.support(t - 1, h, which - resource7.LABEL)
            else:
                coeff, bound = support(t - 1, h, which - LABEL)
            for w, (r, s) in zip(coeff, f[side]):
                mult[col][s] += w * c
            need += c * bound
            continue
        for h, s in f[side]:
            which, w = divmod(which, 3)
            if w:
                tar.append((h, w))
                mult[col][s] += w * c
        ensure(which == 0)
        need += W(t - 1, key(tar)) * c
    for i in range(len(stack) - 1, 0, -1):
        parent, y = divmod(stack[i][3], 3)
        group = stack[parent][2][y]
        ensure(len(mult[i]) == 2 * len(group))
        for j, (r, s) in enumerate(group):
            mult[parent][s] += max(mult[i][2 * j : 2 * j + 2])
    return need, max(mult[0])


def verify(H, k, d, name, opening=None):
    if opening is not None:
        ensure(0 <= opening <= H // 2)
    records = iter(json.loads(gzip.decompress(Path(name).read_bytes())))
    stats = Counter()

    def work(h, t, paid, stack, ptr):
        stats["internal"] += 1
        ensure(t > 0 and h)
        for p in product(*(range(r + 1) for r in h)):
            if p > tuple(r - a for r, a in zip(h, p)):
                continue
            if not stack and opening is not None and p != (opening,):
                continue
            f = step(h, p)
            fee, needed = cheap(t - 1, f)
            if needed + paid >= d:
                stats["sum"] += 1
                continue
            q = stack + [(t, len(h), f, ptr, paid + fee)]
            rec = next(records)
            if rec is None or type(rec) == int:
                if rec is None:
                    rec = 3 * (len(q) - 1) + 2
                ensure(0 <= rec < 3 * len(q) and not any(a[3] == rec for a in q))
                level, side = divmod(rec, 3)
                v, _, f0, _, cost = q[level]
                child = tuple(r for r, i in f0[side])
                work(child, v - 1, cost if side == 2 else 0, q, rec)
            else:
                n, b = inequality(q, rec)
                ensure(n > (d - 1) * b, n, d, b)
                stats["weighted"] += 1

    work((H,), k, 0, [], -1)
    ensure(not list(records))
    return stats
