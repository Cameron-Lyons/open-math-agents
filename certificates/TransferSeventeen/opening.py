"""Every optimum has the stated first row split, up to complement."""

from collections import Counter

from core import ROOT, ensure, key
from upper import W, unit, verify


def opening(k, d, a):
    """Rule out all row counts other than a at deficit d."""
    ensure(10 <= k <= 35 and a == (3 if k < 28 else 2))
    stats = Counter()
    for r in range(6):
        if r == a:
            continue
        b = 10 - r
        u = unit(k - 1, (b,))
        m = unit(k - 1, (r, b)) if r else u
        if max(2 * u, m) > d:
            stats["simple"] += 1
            continue
        # In the mixed child the selected piece occurs with b rows.
        # Double its weight. The other piece costs at least u in reply 0.
        w = W(k - 1, key(((b, 2), (r, 1))))
        if w + u > 2 * d:
            stats["double"] += 1
            continue
        proof = ROOT / "proofs" / f"first-{k}-{r}.json.gz"
        stats.update(verify(10, k, d + 1, proof, opening=r))
        stats["restricted"] += 1
    return stats
