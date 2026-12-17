"""Offline integer verification of antidiagonal transfer through ten fixed rows.

The numerical inputs for one through eight rows are from Karpelevitch,
arXiv:2611.09076v2, Supplement S1. For star forests we use Aigner's
inequalities and the converse through sixteen rows (arXiv:2609.38284v2,
Appendix A.2). No linear optimizer is used in this check.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
SMALL = [
    (1,0,0,0,0,0,0,0),
    (2,1,0,0,0,0,0,0),
    (4,3,2,1,0,0,0,0),
    (8,7,5,4,3,2,2,1),
    (16,15,12,10,9,7,6,5),
    (32,31,27,24,22,19,17,15),
    (64,63,58,54,50,46,42,38),
    (128,127,121,116,109,104,97,91),
    (256,255,248,242,231,225,214,206),
    (512,511,503,496,481,473,457,447),
    (1024,1023,1014,1006,985,973,954,939),
    (2048,2047,2037,2028,2001,1983,1960,1938),
    (4096,4095,4084,4074,4039,4015,3988,3956),
    (8192,8191,8179,8168,8124,8093,8062,8018),
]


def require(test, *details):
    if not test:
        raise ArithmeticError(details)


def deficit(h,k):
    require(1 <= h <= 8 and k >= 0,h,k)
    if k < len(SMALL):
        return 2**k-SMALL[k][h-1]
    return (0, 1, k, 2*k-2, (k*k-3*k+6)//2, k*k-7*k+21,
            (3*k*k-25*k+74)//2, 2*k*k-16*k+44-(k-13)//3)[h-1]


@lru_cache(None)
def loss(n,k):
    return sum((n-2**j)*comb(k,j) for j in range((n-1).bit_length()))


def key(xs):
    return tuple(sorted(xs,reverse=True))


def divisions(h):
    # The rows can be permuted inside a block. Equal-height blocks may
    # be permuted before considering any widths. We keep both global
    # orientations so this enumeration requires no complement convention.
    sizes = Counter(h)
    options = [combinations_with_replacement(range(u+1),n) for u,n in sizes.items()]
    for c in product(*options):
        yield tuple(i for part in c for i in part)


@lru_cache(None)
def rules(h):
    cuts = set()
    for p in divisions(h):
        plans = {((),(),())}
        for u,a in zip(h,p):
            b = u-a
            # The selected columns occur with a tested rows on answer 2
            # and b untested rows on answer 1. The other columns occur
            # with b on answer 0 and with a on answer 1.
            for yes,no,mixed in ((a,0,b),(0,b,a)):
                step = set()
                for x,y,z in plans:
                    if yes:
                        step.add((key(x+(yes,)),y,z))
                    if no:
                        step.add((x,key(y+(no,)),z))
                    if mixed:
                        step.add((x,y,key(z+(mixed,))))
                plans = step
        # Once both destinations have been considered, only the three
        # resulting profiles matter when adding their lower bounds.
        cuts.add(tuple(sorted({key(g) for g in plans})))
    return tuple(sorted(cuts))


@lru_cache(None)
def bound(h,k):
    if not h:
        return 0
    if h[0] == 1:
        return loss(len(h),k)
    if len(h) == 1 and h[0] <= 8:
        return deficit(h[0],k)
    if k == 0:
        return len(h)-int(h[-1] == 1)
    # For every cut and every plan all child deficits are counted once.
    projected = min(max(sum(bound(g,k-1) for g in plan) for plan in plans)
                    for plans in rules(h))
    # An independent copy of the columns for each row gives a forest.
    stars = (loss(sum(h),k)+h[0]-1)//h[0]
    return max(projected,stars)


def certificate(k,code,data):
    """Check one nine-row construction, in preorder 2, 1, 0."""
    require(all(type(v) is int for v in data))
    digits = iter(map(int,code))
    values = iter(data)
    original = next(values)
    count = Counter()

    def visit(v,state):
        require(sum(h for h,d in state) <= 9)
        require(all(h >= 1 and 0 <= d <= 2**v for h,d in state),v,state)
        if v == 0:
            require(sum(h for h,d in state if d == 0) <= 1,state)
            return
        if all(h == 1 for h,d in state):
            count["forests"] += 1
            for r in range(1,len(state)+1):
                for group in combinations(state,r):
                    require(sum(d for h,d in group) >= loss(r,v),v,state,group)
            return
        if len(state) == 1 and state[0][0] <= 8:
            h,d = state[0]
            require(d >= deficit(h,v),v,h,d)
            return
        count["tests"] += 1
        cut = [next(digits) for item in state]
        sub = [[],[],[]]
        for (h,d),p in zip(state,cut):
            x,y = next(values),next(values)
            require(0 <= p <= h and x+y == d,h,p,d,x,y)
            if p:
                sub[2].append((p,x))
                sub[1].append((p,y))
            if p < h:
                sub[1].append((h-p,x))
                sub[0].append((h-p,y))
        for group in reversed(sub):
            visit(v-1,group)

    visit(k,[(9,original)])
    require(not list(digits) and not list(values),k)
    return original,count

def main():
    # The published exact rows at the smallest budgets are also present
    # in the larger table. Recover their transposes when h is large.
    with (ROOT/"inputs/bounds.txt").open() as f:
        widths = [list(map(int,r.split()[2:])) for r in f]
    for k,xs in enumerate(widths):
        for h in range(1,9):
            w = xs[h-1] if h <= len(xs) else sum(a >= h for a in xs)
            require(w == SMALL[k][h-1],k,h,w)
    data = json.loads((ROOT/"inputs/nine-rows.json").read_text())
    require(set(map(int,data)) == set(range(9,54)))
    total = Counter()
    closest = {}
    for k in range(9,201):
        for m in range(3,9):
            require(deficit(m,k) > deficit(m-1,k),m,k)
        if k <= 53:
            w,count = certificate(k,*data[str(k)])
            total.update(count)
        else:
            # The four-bit construction of Section 5.1 at nine rows.
            t = k-4
            w = 15+14*t+12*comb(t,2)+comb(t,3)
        for m,b in [(9,deficit(8,k)),(10,w)]:
            a = bound((m,),k) if k <= 54 else loss(m,k-m+1)
            require(a > b,m,k,a,b)
            entry = a-b,k,a,b
            closest[m] = min(closest.get(m,entry),entry)
            if k in (9,10,11,53,54,55,200):
                print(f"m={m} k={k} loss at least {a}, previous loss at most {b}, gap {a-b}")
    print("Nine-row strategies",len(data),"internal nodes",total["tests"],"forest leaves",total["forests"])
    for m,(gap,k,a,b) in closest.items():
        print(f"Smallest guaranteed gap at m={m} is {gap} at k={k}.")
    require(closest == {9:(4,9,69,65),10:(3,10,110,107)},closest)
    print("Checked all gaps for 3 through 10 rows at budgets 9 through 200.")


if __name__ == "__main__":
    main()
