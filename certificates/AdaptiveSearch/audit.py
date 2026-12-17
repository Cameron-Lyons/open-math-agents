"""Independent check of the small-side calculation, including redundant cuts.

Use every ordered row choice in each fixed (possibly repeated) profile.
The values on smaller heights and the star criterion are the same
mathematical inputs as in narrow.py.
"""
from collections import deque
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import json
import narrow as ref

def check(ok, *args):
    if not ok:
        raise ValueError(args)

def partitions(total, cap=10):
    if total == 0:
        yield ()
    for h in range(1,min(cap,total)+1):
        for t in partitions(total-h,h):
            yield (h,)+t

def canonical(z):
    return tuple(sorted(z,reverse=True))

@lru_cache(None)
def minimum(stars,v):
    # Sum Aigner slot deficits as columns instead of coefficients.
    return sum(sum(comb(v,i) for i in range(j.bit_length())) for j in range(stars))

@lru_cache(None)
def small(m,v):
    if v <= 13:
        return 2**v-ref.SMALL[v][m-1]
    if m == 8:
        return 2*v*v-(49*v-145)//3
    if m == 7:
        return 3*comb(v,2)-11*v+37
    if m == 6:
        return 2*comb(v,2)-6*v+21
    if m == 5:
        return comb(v,2)-v+3
    return (0,1,v,2*(v-1))[m-1]

def all_cuts(h):
    # Directly enumerate the indexed product, including both orientations.
    for counts in product(*(range(x+1) for x in h)):
        groups = []
        for a,total in zip(counts,h):
            b = total-a
            groups.append([(r,z) for r,z in [(2,a),(1,b)] if z])
            groups.append([(r,z) for r,z in [(0,b),(1,a)] if z])
        possibilities = set()
        for assign in product(*groups):
            shapes = [[],[],[]]
            for reply,height in assign:
                shapes[reply].append(height)
            possibilities.add(tuple(canonical(s) for s in shapes))
        yield possibilities

def finite():
    profiles = [h for u in range(11) for h in partitions(u)]
    cases = {h:list(all_cuts(h)) for h in profiles if len(h)>1 and h[0]>1 or h in ((9,),(10,))}
    V = {h:len(h)-int(1 in h) for h in profiles}
    for v in range(1,55):
        W = {}
        for h in profiles:
            if not h or h[0]==1:
                a = minimum(len(h),v)
            elif len(h)==1 and h[0]<=8:
                a = small(h[0],v)
            else:
                score = min(max(V[x]+V[y]+V[z] for x,y,z in options) for options in cases[h])
                a = max(score,-(-minimum(sum(h),v)//max(h)))
            check(a == ref.bound(h,v),h,v,a,ref.bound(h,v))
            W[h] = a
        V = W
    print(f"All {len(profiles)} profiles matched through budget 54.")

def construction(k,code,values):
    # Traverse the certificate with a work list and use widths throughout.
    pending = deque([(k,[(9,2**k-values[0])])])
    pos,idx = 0,1
    while pending:
        v,blocks = pending.popleft()
        check(all(0<=w<=2**v and m>0 for m,w in blocks))
        if not v:
            check(sum(m*w for m,w in blocks)<=1)
        elif all(m==1 for m,w in blocks):
            Ws=canonical(w for m,w in blocks)
            for i in range(1,len(Ws)+1):
                check(sum(Ws[:i]) <= i*(2**v)-minimum(i,v),k,v,Ws)
        elif len(blocks)==1 and blocks[0][0]<=8:
            m,w = blocks[0]
            check(w<=2**v-small(m,v))
        else:
            descendants = [[],[],[]]
            for m,w in blocks:
                a = int(code[pos])
                x = 2**(v-1)-values[idx]
                y = 2**(v-1)-values[idx+1]
                idx += 2
                pos += 1
                check(a<=m and x+y==w and x>=0 and y>=0)
                for take,number in enumerate((m-a,a)):
                    if number:
                        for bit,size in enumerate((y,x)):
                            descendants[take+bit].append((number,size))
            # For a mixed reply the file uses tested rows first, within each block.
            # Rebuild this answer from its parent order.
            mixed=[]
            for j,(m,w) in enumerate(blocks):
                a=int(code[pos-len(blocks)+j])
                b=idx-2*(len(blocks)-j)
                if a:
                    mixed.append((a,2**(v-1)-values[b+1]))
                if a<m:
                    mixed.append((m-a,2**(v-1)-values[b]))
            check(sorted(mixed)==sorted(descendants[1]))
            descendants[1]=mixed
            pending.extendleft((v-1,x) for x in descendants)
    check((pos,idx)==(len(code),len(values)),pos,idx)

if __name__ == "__main__":
    finite()
    records=json.loads((Path(__file__).resolve().parent/"inputs/nine-rows.json").read_text())
    for k,entry in records.items():
        construction(int(k),*entry)
    check(len(records)==45)
    print("All 45 nine-row strategies passed the second replay.")
