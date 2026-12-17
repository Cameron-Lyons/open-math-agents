"""Independent check of the three schedules, including the first step.

Run with Python 3.10 or later, NumPy and SciPy. The standard C++ checker
is sufficient on its own. This version keeps each terminal separate.
"""
from collections import defaultdict
from itertools import combinations
from math import comb
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow


def require(ok, message):
    if not ok:
        raise ValueError(message)


def terminals(p, masks):
    """Trace individual labels. Keys are actual answer words in {0,1,2}."""
    n = 2 ** (p + 1)
    end = defaultdict(list)
    for label in range(n):
        def walk(types, word):
            if types not in masks:
                pure = len(word) - word.count("1")
                left = 2*p - len(word)
                require(left <= 5 or (pure and left >= 2*(p-pure)), "bad stop")
                end[word].append(label)
                return
            colour = (masks[types] >> label) & 1
            walk(types + "M", word + "1")
            walk(types + "P", word + str(2*colour))
        walk("", "")
    return end


def read_masks(p, tokens):
    n = 2 ** (p + 1)
    require(int(next(tokens)) == p, "unexpected p")
    memory = int(next(tokens))
    require(0 <= memory <= 2*p, "bad memory")
    seen, masks = {}, {}
    stack = [""]
    while stack:
        types = stack.pop()
        d = types.count("P")
        left = 2*p - len(types)
        if left <= 5 or (d and left >= 2*(p-d)):
            continue
        key = types[:memory], d
        if key not in seen:
            token = next(tokens)
            require(len(token)*4 == n, "wrong mask length")
            seen[key] = int(token, 16)
            require(0 <= seen[key] < 2**n, "bad mask")
        masks[types] = seen[key]
        stack.extend((types + "M", types + "P"))
    return masks


def build(p, masks):
    n = 2 ** (p + 1)
    groups = terminals(p, masks)
    steps, weights, allowed = [], [], []
    canonical = np.zeros((2*p+1, n), dtype=np.int64)
    for word, labels in groups.items():
        r = 2*p - len(word)
        d = len(word) - word.count("1")
        require(len(labels)*2**d == n, "wrong cell size")
        for j in range(r+1):
            cutoff = 2**(d+j)
            active = [i for i in labels if i < cutoff]
            require(len(active) == min(2**j, len(labels)), "bad layer")
            w = comb(r, j)
            canonical[d+j, active] += w
            if cutoff < n:
                row = np.zeros(n, dtype=bool)
                row[labels] = True
                allowed.append(row)
                weights.append(w)
                steps.append(cutoff)
    for j, amounts in enumerate(canonical):
        target = (np.arange(n) < 2**j)*comb(2*p, j)
        require(np.array_equal(amounts, target), "wrong canonical totals")
    print(n, "terminal histories", len(groups), "separate layers", len(steps), flush=True)
    return np.array(steps), np.array(weights), np.array(allowed)


def verify(p, masks):
    n = 2 ** (p + 1)
    steps, weights, allowed = build(p, masks)
    # The count in a layer that was assigned to [0,x) under the canonical plan.
    prefix = np.column_stack((np.zeros(len(weights), dtype=np.int64),
                             np.cumsum(allowed & (np.arange(n) < steps[:, None]), axis=1)))
    count = 0
    for a, b in combinations(range(n+1), 2):
        interior = (a < steps) & (steps < b)
        if not interior.any():
            continue
        D = b-a
        count += 1
        # Labels send their demands to layers. Use unmerged layers even when
        # two histories have exactly the same compatible labels and step.
        w = weights[interior]
        cap = D*w*(prefix[interior, b]-prefix[interior, a])
        S = sum(comb(2*p,j)*(2**j-a) for j in range(p+1) if a < 2**j < b)
        require(0 < S*D == cap.sum() < 2**31, "supply mismatch")
        layer, label = np.nonzero(allowed[interior, a:b])
        last = D+len(w)+1
        arcs = np.concatenate((np.full(D,S), D*w[layer], cap))
        src = np.concatenate((np.zeros(D,dtype=int), label+1, np.arange(len(w))+D+1))
        dst = np.concatenate((np.arange(D)+1, layer+D+1, np.full(len(w),last)))
        graph = csr_matrix((arcs, (src, dst)), shape=(last+1,last+1))
        result = maximum_flow(graph, 0, last)
        require(result.flow_value == S*D, (n,a,b))
        # Check a primal witness without relying on the reported max-flow value.
        signed = result.flow.astype(np.int64)
        require((signed + signed.T).nnz == 0 and (signed > graph).nnz == 0, "capacity")
        balance = np.asarray(signed.sum(axis=1)).ravel()
        require(balance[0] == S*D and balance[-1] == -S*D and not balance[1:-1].any(),
                "flow imbalance")
    require(count == {5:1365, 6:5461, 7:21845}[p], "wrong number of blocks")
    print(n, "verified block flows", count, flush=True)


if __name__ == "__main__":
    data = iter(Path(__file__).with_name("schedule.txt").read_text().split())
    for parameter in (5, 6, 7):
        verify(parameter, read_masks(parameter, data))
    require(next(data, None) is None, "unused masks")
