"""Use the optional C++17 implementation of the weighted projection table."""

import subprocess
from pathlib import Path

import upper
from core import ensure, known


def fast(engine, H, K):
    # The sole numerical inputs are known one-rectangle deficits.
    source = " ".join(
        str((1 << k) - known(r, k))
        for r in range(1, H + 1)
        for k in range(K + 1)
        if k <= 9 or r <= 8
    )
    data = subprocess.check_output(
        [str(Path(engine).resolve()), str(H), str(K)], text=True, input=source
    )
    scores = {}
    for line in data.splitlines():
        n, *v = map(int, line.split())
        ensure(n >= 0 and len(v) == 2 * n + K + 1)
        p = tuple(zip(v[: 2 * n : 2], v[1 : 2 * n : 2]))
        ensure(p not in scores)
        scores[p] = v[2 * n :]
    ensure(set(scores) == set(upper.profiles(H, (H, 2))))
    return scores
