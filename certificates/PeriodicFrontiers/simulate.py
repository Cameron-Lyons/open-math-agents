"""Additional implementation tests. The proof checker is verify.py."""

from random import Random

from common import check, goal
from search import ask, cap, majorized, prepare, recover, respond


def edge_count(state):
    return sum((j - i) * (d - c) for i, j, c, d in state)


def intervals(seq):
    end = 0
    for a, b in sorted(seq):
        check(end <= a < b)
        end = b


def replay(h, k, row, col):
    def oracle(rows, cols):
        intervals(rows)
        intervals(cols)
        return sum(a <= row < b for a, b in rows) + sum(c <= col < d for c, d in cols)

    pair, seq = recover(h, k, oracle)
    check(pair == (row, col) and len(seq) <= k)


def all_leaves(h, k):
    state, tree, x = prepare(h, k)

    def visit(s, node, t):
        check(t > 0)
        intervals([(i, j) for i, j, c, d in s])
        intervals([(c, d) for i, j, c, d in s if c < d])
        p = ask(s, node, t, x)
        check(len(p) == len(s))
        children = [respond(s, node, p, a) for a in range(3)]
        check(sum(edge_count(c) for c, _ in children) == edge_count(s))
        if node is None:
            for c, _ in children:
                check(majorized([d - a for i, j, a, d in c], t - 1))
            return 1
        return sum(visit(c, v, t - 1) for c, v in children)

    return visit(state, tree, k)


def main():
    for t in range(27):
        check(cap(0, t) == 0 and cap(1, t) == 2**t and cap(2**t, t) == 3**t)
    rng = Random(249798)
    totals = 0
    for h, k, leaves in [(24, 97, 3723), (24, 98, 3723)] + [
        (25, t, 4193) for t in range(97, 103)
    ]:
        actual = all_leaves(h, k)
        check(actual == leaves)
        totals += actual
        print("Star continuations", h, k, actual, flush=True)
    count = 0
    for h, k in [(24, t) for t in (97, 98, 99, 100, 400, 401)] + [
        (25, t) for t in (*range(97, 103), *range(400, 406))
    ]:
        n = 2**k - goal(h, k)
        for r in range(h):
            for col in (0, n - 1, rng.randrange(n)):
                replay(h, k, r, col)
                count += 1
        # The all-one answers follow the longest mixed path. Select
        # actual edges from its terminal forest to test that entire path.
        s, node, x = prepare(h, k)
        t = k
        while node is not None:
            s, node = respond(s, node, ask(s, node, t, x), 1)
            t -= 1
        for i, j, c, d in s:
            if c < d:
                replay(h, k, i, rng.randrange(c, d))
                count += 1
        print("Recovered every sample for", h, k, flush=True)
    print("Total star continuations", totals, "complete searches", count)
    print("All simulations passed.")


if __name__ == "__main__":
    main()

