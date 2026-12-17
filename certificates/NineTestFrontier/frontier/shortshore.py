"""Prove the short-end upper bounds from scratch through nine tests.

Entries in a row with k tests are used only AFTER verifying every entry
there as an upper bound. No optimizer, network or certificate is required.
Positive strategies at nine tests are verified separately on actual labels.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

# Each line gives the upper bounds for 1,...,9 rows at the indicated
# test budget. The last line agrees through eight rows with Karpelevitch,
# 2611.09076v2, Theorem 1 and Supplement S1. The lower rows can be
# compared with 2609.38489, Theorem 3.2 and Table C.1.
LIMITS=[
    [1,0,0,0,0,0,0,0,0],
    [2,1,0,0,0,0,0,0,0],
    [4,3,2,1,0,0,0,0,0],
    [8,7,5,4,3,2,2,1,0],
    [16,15,12,10,9,7,6,5,5],
    [32,31,27,24,22,19,17,15,14],
    [64,63,58,54,50,46,42,38,36],
    [128,127,121,116,109,104,97,91,87],
    [256,255,248,242,231,225,214,206,198],
    [512,511,503,496,481,473,457,447,432]
]
SHORT = tuple((a,b) for b,a in enumerate(LIMITS[9],1))

def check(condition,*detail):
    if not condition:
        raise ArithmeticError(detail)

def width(h,k):
    return LIMITS[k][h-1]


@lru_cache(None)
def slot(k, index):
    return sum(comb(k,j) for j in range((index-1).bit_length()))


def canonical(b):
    return tuple(sorted(((h,v) for h,v in b if h),reverse=True))


@lru_cache(None)
def alternatives(h):
    """Enumerate all tests up to complement and permutations of identical blocks.
    With h=(rows,weight) pairs, each answer also carries (rows,weight) pairs.
    Only positive weights need to be kept in the next calculation.
    """
    choices=set()
    for side in product(*(range(t+1) for t,w in h)):
        cut=tuple(sorted((p,t-p,w) for p,(t,w) in zip(side,h)))
        if cut<=tuple(sorted((b,a,w) for a,b,w in cut)):
            choices.add(cut)
    return tuple(sorted(choices))


@lru_cache(None)
def distributions(cut):
    """Split the weight on each column piece among its occurrences."""
    menus=[]
    for a,b,w in cut:
        # r of the selected piece's w tokens go to pure 2.
        # s of the unselected piece's w tokens go to pure 0.
        options=[]
        for r in range(w+1) if a*b else [w if a else 0]:
            for s in range(w+1) if a*b else [w if b else 0]:
                options.append((((a,r),),((b,s),),((b,w-r),(a,w-s))))
        menus.append(options)
    out=set()
    for parts in product(*menus):
        children=[]
        for ans in range(3):
            kids=[(h,w) for block in parts for h,w in block[ans] if w]
            check(all(h>0 for h,w in kids),cut,kids)
            children.append(canonical(kids))
        out.add(tuple(sorted(children)))
    return tuple(out)


@lru_cache(None)
def weighted(k,h):
    if not h:
        return 0
    if not k:
        return sum(w for r,w in h)-max((w for r,w in h if r==1),default=0)
    if len(h)==1:
        r,w=h[0]
        prior=width(r,k)
        if prior is not None:
            return w*((1<<k)-prior)
    if h[0][0]==1:
        return sum(slot(k,i)*w for i,(r,w) in enumerate(h,1))
    return min(max(weighted(k-1,A)+weighted(k-1,B)+weighted(k-1,E)
                   for A,B,E in distributions(cut)) for cut in alternatives(h))


@lru_cache(None)
def rules(k,rows):
    """All weights in {0,1,2}, omitting some redundant inequalities."""
    out=[]
    for w in product(range(2 if max(rows,default=0)<=1 else 3),repeat=len(rows)):
        if not any(w):
            continue
        if min(j for j in w if j)==1 and max(w)==1 and max(rows)>1:
            # A doubled vector already gives this inequality.
            continue
        included=tuple((i,j) for i,j in enumerate(w) if j)
        value=weighted(k,canonical((rows[i],j) for i,j in included))
        out.append((included,value))
    out.sort(key=lambda p:len(p[0]))
    return out


def layouts(h,p):
    """For each child list the row count, parent index and selected flag."""
    groups=[[],[],[]]
    for i,((r,d),u) in enumerate(zip(h,p)):
        if u:
            groups[2].append((u,i,True))
            groups[1].append((u,i,False))
        if u<r:
            groups[0].append((r-u,i,False))
            groups[1].append((r-u,i,True))
    return groups


def test_assignments(k,h,p):
    """Generate all column cuts passing every necessary child inequality."""
    groups=layouts(h,p)
    cap=1<<(k-1)
    lo=[max(0,d-cap) for r,d in h]
    hi=[min(cap,d) for r,d in h]
    eq={}
    # First test each way of charging both pieces once to disjoint
    # selections of child blocks. Only internally split rows need choices.
    common=tuple(i for i,(r,d) in enumerate(h) if 0<p[i]<r)
    for bits in product(range(4),repeat=len(common)):
        tag=dict(zip(common,bits))
        total=0
        for idx,fam in enumerate(groups):
            subset=canonical((r,2) for r,i,s in fam if i not in tag or
                             (bool(tag[i] & (1 if s else 2))==(idx==1)))
            total+=(weighted(k-1,subset)+1)//2
        if total>sum(d for r,d in h):
            return
    for family in groups:
        for mask,rhs in rules(k-1,tuple(r for r,i,f in family)):
            coeff=[0]*len(h)
            for j,w in mask:
                r,i,selected=family[j]
                if selected:
                    coeff[i]+=w
                else:
                    coeff[i]-=w
                    rhs-=w*h[i][1]
            c=tuple(coeff)
            if not any(c):
                if rhs>0:
                    return
            else:
                eq[c]=max(eq.get(c,rhs),rhs)
    def descend(a,b):
        while True:
            if any(x>y for x,y in zip(a,b)):
                return
            old=(tuple(a),tuple(b))
            for c,rhs in eq.items():
                excess=sum(w*(b[i] if w>0 else a[i]) for i,w in enumerate(c))-rhs
                if excess<0:
                    return
                for i,w in enumerate(c):
                    if w>0:
                        a[i]=max(a[i],b[i]-excess//w)
                    elif w<0:
                        b[i]=min(b[i],a[i]+excess//(-w))
            if old==(tuple(a),tuple(b)):
                if a==b:
                    yield tuple(a)
                    return
                break
        _,i=min((y-x,i) for i,(x,y) in enumerate(zip(a,b)) if y>x)
        for z in range(a[i],b[i]+1):
            c=a[:]
            d=b[:]
            c[i]=d[i]=z
            yield from descend(c,d)
    for x in descend(lo,hi):
        yield tuple(canonical((r,x[i] if s else h[i][1]-x[i]) for r,i,s in fam)
                    for fam in groups)


def exclude(k,n,d):
    if d<0:return 'binary bound'
    stats=Counter()
    @lru_cache(None)
    def possible(v,h):
        stats['states']+=1
        if not h:return True
        if not v:return sum(r*(1-z) for r,z in h)<=1
        # Only use the earlier upper bounds on a child. A smaller single
        # rectangle can be provisionally accepted even if its exact status
        # is unknown. This can only make exclusion harder.
        if v<k and len(h)==1:
            r,z=h[0];return (1<<v)-z<=LIMITS[v][r-1]
        if h[0][0]==1:
            return all(sum(z for _,z in h[-i:])>=sum(slot(v,j+1) for j in range(i))for i in range(1,len(h)+1))
        for p in product(*(range(r+1) for r,z in h)):
            if p>tuple(r-i for (r,z),i in zip(h,p)):continue
            stats['rows']+=1
            for kids in test_assignments(v,h,p):
                stats['columns']+=1
                if all(possible(v-1,u) for u in sorted(kids,key=lambda c:-sum(r for r,z in c))):
                    return True
        return False
    check(not possible(k,((n,d),)),n,k,d)
    return dict(stats)


def upper():
    check(len(LIMITS)==10 and all(len(line)==9 for line in LIMITS))
    for k,line in enumerate(LIMITS):
        for n,a in enumerate(line,1):
            check(0<=a<=2**k)
            result=exclude(k,n,2**k-a-1)
            if k==9:
                print('Excluded',a+1,'x',n,result,flush=True)
        print('Checked nine upper bounds at',k,'tests',flush=True)

if __name__=='__main__':
    upper()
