"""Finite certificates for the second coefficient at 15 and 16 fixed rows.

Python 3.9+, standard library only. All comparisons are exact. An inequality
at degree two discards an O(k) remainder. At a wait we compare the discrete
derivatives down to degree one, so a bounded error per wait is harmless.
See the accompanying proof for the induction and the two constructions.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product

def check(condition, *where):
    if not condition:
        raise ArithmeticError(where)

def profile(rows):
    return tuple(sorted(rows, reverse=True))

def paint(h, mark=()):
    left=list(h)
    for t in mark:
        left.remove(t)
    return profile([(t, False) for t in left]+[(t, True) for t in mark])

def rows(blocks):
    return profile(t for t, marked in blocks)

def residual(blocks):
    return profile(t for t, marked in blocks if not marked)

def tests(blocks):
    """Keep both pure orientations. Within each type, sort the cut sizes."""
    kinds=Counter(blocks)
    options=[combinations_with_replacement(range(t+1), n)
             for (t, marked), n in kinds.items()]
    for choices in product(*options):
        left=[]; right=[]; divisions=[]
        for (t, marked), selected in zip(kinds, choices):
            for x in selected:
                if x==t:
                    left.append((t, marked))
                elif x==0:
                    right.append((t, marked))
                else:
                    divisions.append((x, t-x, marked))
        yield tuple(left),tuple(right),tuple(divisions)

def cubic(h):
    return max(sum(h)-8,0)

def linear(h):
    total=sum(h)
    check(4<=total<=8,h)
    return total-2-sum(min(total-4,i) for t in h for i in range(2,t+1))

def charge(h):
    return cubic(h), bound(h)

def sum3(m,a,b):
    return (cubic(m)+cubic(a)+cubic(b), bound(m)+bound(a)+bound(b))

@lru_cache(None)
def strongest(m,a,b,parts):
    """Charge mixed and old pure pieces. Also try switching one piece."""
    best=sum3(m,a,b)
    for x,y in parts:
        for u,v,A,B in ((x,y,a,b),(y,x,b,a)):
            keep=list(m)
            keep.remove(v)
            best=max(best,sum3(tuple(keep),profile(A+(u,)),B))
    return best

def mixed(left,right,splits):
    return profile(left+right+tuple((u,mark) for x,y,mark in splits for u in (x,y)))

def split_bound(left,right,splits):
    parts=tuple((x,y) for x,y,_ in splits)
    m=rows(mixed(left,right,splits))
    i,j=strongest(m,rows(left),rows(right),parts)
    check(i>=cubic(m))
    return i,j-i

def wait_fee(a,b):
    if max(sum(a),sum(b))>8 or min(sum(a),sum(b))<4:
        return None  # strict gain in degree 3 or 2
    return linear(a)+linear(b)

@lru_cache(None)
def bound(h):
    if sum(h)<=8 or h[0]==1:
        return max(0,sum(h)-4)
    options=[]
    for left,right,splits in tests(paint(h)):
        if splits:
            i,j=split_bound(left,right,splits)
            if i==cubic(h):
                options.append(j)
        else:
            val=wait_fee(rows(left),rows(right))
            if val is not None:
                options.append(val)
    check(options,h)
    return min(options)

def opening():
    for H,expected in ((15,[-51,-54,-50,-48]),(16,[-59,-56,-60,-57,-56])):
        check(all(2*(H-y-8)>H-8 for y in range(4)))
        values=[bound((H-y,y))-H+8 for y in range(4,H//2+1)]
        check(values==expected,H,values)
        print(H,"rows, smaller opening parts from four",values)
    # To reach -57 at 16, the profile (12,4) must pay -49 at k-1.
    special=[]
    for left,right,s in tests(paint((12,4))):
        if not s:
            check(wait_fee(rows(left),rows(right)) is None)
        elif split_bound(left,right,s)<(8,-49):
            special.append((rows(left),rows(right),tuple((x,y) for x,y,_ in s)))
    check(sorted(special)==[((),(4,),((10,2),)),((4,),(),((2,10),))],special)
    check(charge((10,))==(2,-12))
    check(charge((12,))==(4,-30))
    check(charge((10,4,2))==(8,-43))

def certify(blocks,F,G):
    """Prove D >= (r,F) or D + D' >= (r+r',G).

    The coefficients refer to binomial(k,3), binomial(k,2) in that order.
    The two pure orientations need not give different inequalities.
    """
    seen=set()
    counts=Counter()
    def visit(z,f,g):
        h=rows(z); hp=residual(z)
        r=cubic(h); p=cubic(hp)
        if bound(h)>=f or bound(h)+bound(hp)>=g:
            counts['profile']+=1
            return
        if (z,f,g) in seen:
            return
        seen.add((z,f,g))
        check(h[0]>1,'unresolved stars',z,f,g)
        check(sum(hp)>=8,'small residual',z,f,g)
        for left,right,splits in tests(z):
            a,b=rows(left),rows(right)
            ap,bp=residual(left),residual(right)
            counts['cuts']+=1
            if not splits:
                counts['waits']+=1
                fee=wait_fee(a,b)
                if fee is not None:
                    check(fee>=f,'full wait',z,a,b,f,fee)
                    part=wait_fee(ap,bp)
                    if part is not None:
                        check(fee+part>=g,'combined wait',z,a,b,g,fee,part)
                continue
            if split_bound(left,right,splits)>=(r,f):
                counts['direct']+=1
                continue
            child=mixed(left,right,splits)
            check(max(sum(a),sum(b))<=8 and cubic(rows(child))==r)
            price=0
            births=0
            for x,y,marked in splits:
                if marked or x+y<6 or min(x,y)!=1:
                    continue
                old=left if x>y else right
                i=sum(rows(old))
                if i!=10-x-y:
                    continue
                # Buy the opposite occurrence on the pure nine. The old
                # blocks used for this have zero ordinary quadratic charge.
                check(0<=i<=4 and bound(rows(old))==0 and bound(residual(old))==0)
                check(not births)
                births=1
                rest=list(child)
                rest.remove((1,False))
                child=profile(rest+[(1,True)])
                price=bound(profile((x+y-1,)+rows(old)))
                check(price>=len(old)-3)
                counts['births']+=1
            if cubic(residual(child))+births>p:
                counts['excess']+=1
                # This alone closes the combined inequality.
                continue
            check(cubic(residual(child))+births==p)
            cost=bound(a)+bound(b)
            other=bound(ap)+bound(bp)+price
            visit(child,f+r-cost,g+r+p-cost-other)
    visit(blocks,F,G)
    print('Opening',rows(blocks),'states',len(seen),dict(sorted(counts.items())))
    return len(seen)

def lower():
    opening()
    check(certify(paint((10,5)),-45,-90)==6)
    check(certify(paint((10,6)),-50,-100)==6)
    # The old four and the new two are charged at their first opposite
    # occurrences. The only residual block here has ten unmarked rows.
    check(certify(paint((10,4,2),(4,2)),-41,-44)==13)
    # Verify the conversion from the two budgets and the two opposite
    # pure pieces to the root threshold for the division 12+4.
    check(-41-2*8==-57)
    check(-44-2*10+(bound((12,))-4)+(bound((10,))-2*2)==2*(-57))


# At a peel the pure side accompanying t-1 receives U old stars.
# Every row below specifies the parent, U, which marked stars are among
# those U, and the label of the new mark (empty for an ordinary peel).
PLAN={
 15:[('X',0,'','A'), ('X',1,'A','B'), ('X',1,'A',''), ('X',2,'A',''),
     ('Y',4,'AB',''), ('X',4,'B','C')],
 16:[('X',0,'','A'), ('X',1,'A','B'), ('X',1,'B',''), ('Y',3,'AB',''),
     ('Y',4,'AB',''), ('X',3,'','C'), ('X',4,'C','D')],
}

def construction(H):
    y=H-10
    fixed='B' if H==15 else 'A'
    suffix=[('X',4,fixed,'')]+[(name,9-t,fixed,'') for t in (4,3,2) for name in 'XY']
    plan=PLAN[H]+suffix
    check(len(plan)==H-2)
    unmarked={'X':10,'Y':y}
    height=unmarked.copy()
    requested={}
    receipts=Counter()
    total=0
    for depth,(name,U,chosen,new) in enumerate(plan,2):
        t=height[name]
        V=H-t-U
        stars=H-sum(e for e in height.values() if e>1)
        labels=set(requested)
        small=set(chosen)
        check(t>=2 and small<=labels and len(small)<=U)
        check(0<=U-len(small)<=stars-len(labels))
        check(0<=V<=7 and U<=8)
        check((t-1+U==9) if new else (t-1+U<=8))
        check(not new or (U<=4 and new not in labels and name=='X'))
        # The old lists cost (size-4)_+ each. Include every marked
        # star on a side of size >=5 in the last places of that list.
        for size,which in ((U,small),(V,labels-small)):
            cost=max(size-4,0)
            total+=cost
            if cost:
                check(len(which)<=cost,depth,size,which)
                receipts.update(which)
        if new:
            requested[new]=U-3-depth
            unmarked[name]-=1
        height[name]-=1
    check(height=={'X':1,'Y':1})
    check(unmarked['X']+unmarked['Y']==12)
    # The unmarked stars share L_12 at the final budget. Its cubic
    # coefficient is four. Inspect every proper nonempty subset by type.
    A=Fraction(4)-Fraction(y,2)
    share=A/unmarked['X']
    check(A>0 and Fraction(y,2)>2 and 0<share<1)
    for i in range(unmarked['X']+1):
        for j in range(y+1):
            if 0<i+j<12:
                check(i*share+Fraction(j,2)>max(i+j-8,0))
    final_depth=H-1
    for key,need in requested.items():
        check(1-final_depth+receipts[key]>=need,key,need,receipts)
    # A proper descendant of either side not itself marked has positive
    # cubic share, so every opposite use on a pure of at most eight fits.
    beta=H-4-final_depth*(H-8)+total
    check(beta=={15:-52,16:-58}[H])
    print(H,'rows, old costs',total,'terminal shift',final_depth,
          'mark requirements',requested,'contributions',dict(sorted(receipts.items())))
    print('Cubic and quadratic binomial coefficients',H-8,beta)

if __name__=='__main__':
    lower()
    for H in (15,16):
        construction(H)
