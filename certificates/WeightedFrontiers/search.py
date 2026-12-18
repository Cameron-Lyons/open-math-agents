"""Run an optimal search on a hidden zero-based pair, with exact integer cuts."""

from argparse import ArgumentParser
from collections import deque
from functools import lru_cache
from math import comb

from common import RULES, check, goal
from verify import read, star_loss


def cap(j, k):
    return j * 2**k - star_loss(j, k)


def majorized(widths, k):
    s = 0
    for j, v in enumerate(sorted(widths, reverse=True), 1):
        s += v
        if v < 0 or s > cap(j, k):
            return False
    return True


def choose_centres(w, k):
    """Partition the centres using the necessary and sufficient flow cuts.

    Here k is the budget AFTER the proposed test. Process stars in
    nonincreasing order. Adding one star introduces only prefixes that
    contain it, so failed partial colourings can be discarded immediately.
    """
    order = sorted(range(len(w)), key=lambda i: -w[i])
    bound = [cap(j, k) for j in range(len(w) + 1)]
    groups = ([], [])
    pref = ([0], [0])

    def extend(t):
        if t == len(order):
            return tuple(map(tuple, groups))
        u = order[t]
        for side in sorted((0, 1), key=lambda i: len(groups[i])):
            if t == 0 and side:
                continue
            a, b = pref[side], pref[1 - side]
            i = len(a)
            z = a[-1] + w[u]
            if any(z + y > bound[i] + bound[j] + bound[i + j] for j, y in enumerate(b)):
                continue
            a.append(z)
            groups[side].append(u)
            ans = extend(t + 1)
            if ans is not None:
                return ans
            a.pop()
            groups[side].pop()
        return None

    out = extend(0)
    check(out is not None, "No feasible division of centres", k, w)
    return out


def split_stars(w, t):
    """Return (centre selected, number of leaves selected) per star."""
    check(t >= 1 and len(w) <= 29 and majorized(w, t))
    if len(w) == 1:
        return ((1, w[0] // 2),)
    k = t - 1
    a, b = choose_centres(w, k)
    n = len(w)
    source, sink = n, n + 1
    graph = [[] for _ in range(n + 2)]

    def edge(u, v, capacity):
        check(capacity >= 0)
        fwd = [v, capacity, len(graph[v])]
        back = [u, 0, len(graph[u])]
        graph[u].append(fwd)
        graph[v].append(back)
        return back

    for i, v in enumerate(w):
        edge(i, sink, v)
    mixed = [[] for _ in w]
    for side, ids in enumerate((range(n), a, b)):
        # Decompose the concave prefix bound into multiples of min(j,d).
        m = len(ids)
        inc = [cap(j, k) - cap(j - 1, k) for j in range(1, m + 1)] + [0]
        for d in range(1, m + 1):
            c = inc[d - 1] - inc[d]
            if not c:
                continue
            u = len(graph)
            graph.append([])
            edge(source, u, d * c)
            for i in ids:
                back = edge(u, i, c)
                if side == 0:
                    mixed[i].append(back)

    # Augment along shortest paths. The reverse capacity is the current flow.
    flow, total = 0, sum(w)
    while flow < total:
        parent = [None] * len(graph)
        parent[source] = (source, -1)
        queue = deque([source])
        while queue and parent[sink] is None:
            u = queue.popleft()
            for j, (v, c, _) in enumerate(graph[u]):
                if c and parent[v] is None:
                    parent[v] = (u, j)
                    queue.append(v)
        check(parent[sink] is not None, "Flow capacity exhausted")
        v, size = sink, total - flow
        while v != source:
            u, j = parent[v]
            size = min(size, graph[u][j][1])
            v = u
        v = sink
        while v != source:
            u, j = parent[v]
            graph[u][j][1] -= size
            graph[v][graph[u][j][2]][1] += size
            v = u
        flow += size
    m = [sum(row[1] for row in col) for col in mixed]
    check(majorized(m, k))
    for group in (a, b):
        check(majorized([w[i] - m[i] for i in group], k))
    # A selected centre sends its selected leaves to a pure answer.
    return tuple((1, w[i] - m[i]) if i in a else (0, m[i]) for i in range(n))


@lru_cache(None)
def pattern(h, base):
    data = read(f"exact-{h}-{base}")
    rows = iter(data[1:])

    def unpack(state):
        if all(r == 1 for r in state):
            return None
        a, b, m = [], [], []
        plan = []
        for r in state:
            p, d = next(rows)
            plan.append((p, d))
            if p:
                a.append(p)
                m.append(p)
            if p < r:
                b.append(r - p)
                m.append(r - p)
        return plan, unpack(a), unpack(b), unpack(m)

    tree = unpack([h])
    check(next(rows, None) is None)
    return tree


def prepare(h, k):
    check(h in RULES and k >= (112 if h == 22 else 106))
    step = 2 if h == 22 else 1
    base = 112 + k % 2 if h == 22 else 106
    x = (k - base) // step
    width = 2**k - goal(h, k)
    return [(0, h, 0, width)], pattern(h, base), x


def ask(state, node, t, x):
    if node is None:
        check(all(j == i + 1 for i, j, _, _ in state))
        return split_stars([d - c for _, _, c, d in state], t)
    return tuple(
        (p, 2 ** (t - 1) - sum(v * comb(x, j) for j, v in enumerate(coef)))
        for p, coef in node[0]
    )


def respond(state, node, cut, answer):
    # Each block uses two half-open intervals in the original coordinates.
    out = []
    for (i, j, c, d), (p, w) in zip(state, cut):
        check(0 <= p <= j - i and 0 <= w <= d - c)
        if p and answer == 2:
            out.append((i, i + p, c, c + w))
        if p < j - i and answer == 0:
            out.append((i + p, j, c + w, d))
        if p and answer == 1:
            out.append((i, i + p, c + w, d))
        if p < j - i and answer == 1:
            out.append((i + p, j, c, c + w))
    child = None if node is None else node[{2: 1, 0: 2, 1: 3}[answer]]
    if child is None:
        out = [b for b in out if b[2] < b[3]]
    return out, child


def recover(h, k, oracle):
    """The only access to the hidden items is via oracle(rows, columns)."""
    state, node, x = prepare(h, k)
    replies = []
    for t in range(k, 0, -1):
        if sum((j - i) * (d - c) for i, j, c, d in state) <= 1:
            break
        cut = ask(state, node, t, x)
        check(len(cut) == len(state))
        rows = [(i, i + p) for (i, _, _, _), (p, _) in zip(state, cut) if p]
        cols = [(c, c + v) for (_, _, c, _), (_, v) in zip(state, cut) if v]
        ans = oracle(rows, cols)
        check(ans in (0, 1, 2))
        replies.append(str(ans))
        state, node = respond(state, node, cut, ans)
    pairs = [(i, c) for i, j, c, d in state if (j - i) * (d - c) == 1]
    check(sum((j - i) * (d - c) for i, j, c, d in state) == 1 and len(pairs) == 1)
    return pairs[0], "".join(replies)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("height", type=int, choices=(22, 23))
    p.add_argument("tests", type=int)
    p.add_argument("row", type=int)
    p.add_argument("column", type=int, help="Use -1 for the last column")
    p.add_argument(
        "--trace",
        action="store_true",
        help="Print selected half-open intervals at each test",
    )
    a = p.parse_args()
    h, k = a.height, a.tests
    if k < (112 if h == 22 else 106):
        p.error("The verified ranges start at 112 for 22 rows and 106 for 23 rows")
    n = 2**k - goal(h, k)
    col = a.column if a.column >= 0 else n + a.column
    if not (0 <= a.row < h and 0 <= col < n):
        p.error("Hidden pair outside the rectangle")

    def oracle(rows, cols):
        reply = int(any(i <= a.row < j for i, j in rows)) + int(
            any(c <= col < d for c, d in cols)
        )
        if a.trace:
            print("Rows", rows, "columns", cols, "reply", reply)
        return reply

    found, answers = recover(h, k, oracle)
    check(found == (a.row, col))
    print("Width", n)
    print("Recovered", found, "using", len(answers), "tests")
    print("Replies", answers)


if __name__ == "__main__":
    main()
