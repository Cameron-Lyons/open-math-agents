"""Look up or run a strategy for any ordered pair of population sizes.

Examples,
    python3 -B solve.py 332 18
    python3 -B solve.py 19 325 --hidden 10 25
    python3 -B solve.py 98 92 --answers 120
Labels in each population begin at 1. --answers prints the next query or
the identified pair after the given string of replies (0, 1 or 2).
"""
from pathlib import Path
from argparse import ArgumentParser
from records import ALL, strategy_path
from shortshore import SHORT
from replay import build, parse, ensure

def boundary():
    best={}
    for a,b in [*ALL,*SHORT]:
        ensure(a>=b>0,(a,b))
        best[b]=max(a,best.get(b,0))
    ensure(set(best)==set(range(1,95)),"missing boundary rows")
    widths=(0,)+tuple(best[i] for i in range(1,95))
    ensure(widths[1]==512 and widths[94]==95 and all(x>y for x,y in zip(widths[1:],widths[2:])),"boundary order")
    return widths

def maximum(widths,m):
    ensure(m>0,"population sizes are positive")
    if m<len(widths):return widths[m]
    return max((b for b in range(1,len(widths)) if widths[b]>=m),default=0)

def check_table(widths):
    upper=widths[1]
    ordered=0
    for a in range(1,upper+2):
        bound=maximum(widths,a)
        ordered+=bound
        for b in range(1,upper+2):
            x,y=max(a,b),min(a,b)
            ensure((b<=bound)==(y<len(widths) and x<=widths[y]),(a,b))
    sizes=[(a*b,a,b) for b,a in enumerate(widths) if b]
    best=max(sizes)
    ensure(ordered==32500 and best==(9016,98,92) and sum(v==best[0] for v,a,b in sizes)==1,"summary")
    csv="smaller_side,maximum_larger_side,possible_pairs\n"+''.join(
        f"{b},{a},{v}\n" for v,a,b in sizes)
    ensure(Path(__file__).with_name("boundary.csv").read_text()==csv,"CSV transcription")
    print("Verified 94 boundary rows and 32,500 feasible ordered size pairs.")
    print("Only 98 by 92 and its transpose attain 9,016 possible pairs.")

def queries(widths,a,b):
    y=min(a,b)
    ensure(a>0 and b>0 and y<len(widths) and max(a,b)<=widths[y],"outside the boundary")
    x=widths[y]
    table=parse([strategy_path(x,y)])
    tree,used=build(table,x,y)
    ensure(used==table.keys(),"unused instructions")
    # Restrict the larger side to its first max(a,b) labels. The source
    # puts both populations in one interval. Separate and renumber them.
    out={}
    for path,q in tree.items():
        large=frozenset(i+1 for i in q if i<max(a,b))
        small=frozenset(i-x+1 for i in q if i>=x)
        out[path]=(large,small) if a>=b else (small,large)
    return out

def reply(cut,target):
    x,y=cut;i,j=target
    return str(int(i in x)+int(j in y))

def show(cut):
    for name,labels in zip(("A","B"),cut):
        print(name,*sorted(labels))

def walk(tree,a,b,answers="",target=None,verbose=True):
    """Return a hidden pair, or the query after a feasible partial history."""
    if target is not None:
        ensure(1<=target[0]<=a and 1<=target[1]<=b,"hidden labels outside the populations")
    candidates=[(i,j)for i in range(1,a+1) for j in range(1,b+1)]
    path=""
    while len(candidates)>1:
        ensure(path in tree and len(path)<9,"invalid or incomplete tree")
        cut=tree[path]
        if target is None and len(path)==len(answers):
            if verbose:
                print("Remaining pairs",len(candidates))
                print("Test",len(path)+1)
                show(cut)
            return cut
        if target is None:
            digit=answers[len(path)]
        else:
            digit=reply(cut,target)
            if verbose:
                print("Test",len(path)+1)
                show(cut)
                print("Reply",digit)
        candidates=[t for t in candidates if reply(cut,t)==digit]
        ensure(candidates,"inconsistent answers")
        path+=digit
    ensure(target is not None or path==answers,"answers continue after identification")
    answer,=candidates
    ensure(target is None or answer==target,"wrong identification")
    if verbose:print(f"Identified A{answer[0]} and B{answer[1]} in {len(path)} tests.")
    return answer

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("a",type=int)
    p.add_argument("b",type=int,nargs="?")
    choice=p.add_mutually_exclusive_group()
    choice.add_argument("--answers",metavar="DIGITS")
    choice.add_argument("--hidden",type=int,nargs=2,metavar=("A","B"))
    args=p.parse_args()
    a,b=args.a,args.b
    if a<=0 or (b is not None and b<=0):p.error("use positive population sizes")
    widths=boundary()
    limit=maximum(widths,a)
    if b is None:
        if args.hidden or args.answers is not None:p.error("give both sizes for a strategy")
        print(f"With {a} items on one side, the maximum other side is {limit}.")
    elif b>limit:
        print(f"Impossible in nine tests. With {a} items the maximum other side is {limit}.")
    else:
        print(f"{a} by {b} is searchable in nine tests.")
        try:
            walk(queries(widths,a,b),a,b,args.answers or "",tuple(args.hidden) if args.hidden else None)
        except ValueError as e:
            p.error(str(e))
if __name__=="__main__":main()
