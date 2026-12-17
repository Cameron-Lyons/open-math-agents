"""Check the earlier rectangles, classify all optimal first tests for
one population through ten tests, and replay both 192-item strategies.

Use --all to replay every listed first division, including smaller sizes.
Use --show 192 81 to print all subsequent queries for the 111 + 81 split.
"""
import argparse
import ast
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path

from replay import build, ensure, parse
from records import ROOT, strategy_path
from solve import boundary

HERE = Path(__file__).resolve().parent

def widths():
    # The upper-bound verifier checks these values against the other
    # copies before deriving them. This module checks the lower bounds.
    literal=(ROOT/"audit.cpp").read_text().split("V F[]=")[1].split(";",1)[0].strip()
    rows=ast.literal_eval(literal.replace("{","[").replace("}","]"))
    return [tuple([0]+r) for r in rows]+[boundary()]

def verify_paths(tree, size, budget, pairs):
    leaves=set()
    for q in tree.values():
        ensure(all(0<=x<size for x in q),"query outside population")
    for i,j in pairs:
        path=""
        while path in tree:
            ensure(len(path)<budget,"test budget")
            q=tree[path]
            path+=str(int(i in q)+int(j in q))
        ensure(path not in leaves,(size,budget,i,j,path))
        leaves.add(path)
    return len(leaves)

class Strategies:
    def __init__(self):
        self.table=parse([HERE/"previous.txt"])
        self.rows=widths()
        self.limits=[2]
        for k,row in enumerate(self.rows):
            previous=self.limits[k]
            # An empty part gives no improvement on the previous budget.
            choices=[min(previous,x)+y for y,x in enumerate(row) if 1<=y<=min(previous,x)]
            self.limits.append(max([previous]+choices))
        ensure(self.limits==[2,2,3,5,8,13,22,38,65,112,192],"complete-graph thresholds")

    def rectangles(self):
        reached=set()
        cases=pairs=0
        for k,row in enumerate(self.rows[:9]):
            for b,a in enumerate(row[1:],1):
                tree,used=build(self.table,a,b,k)
                reached.update(used)
                pairs+=verify_paths(tree,a+b,k,((i,j) for i in range(a) for j in range(a,a+b)))
                cases+=1
        ensure(self.table.keys()==reached,"unused earlier cuts")
        ensure((cases,pairs)==(131,172848),"earlier rectangle count")
        print(f"Checked {cases} earlier rectangles and {pairs:,} labeled pairs.")

    def budget(self,n):
        ensure(2<=n<=self.limits[-1],"use between 2 and 192 items")
        return next(k for k,u in enumerate(self.limits) if u>=n)

    def divisions(self,n):
        k=self.budget(n)
        if k==0:return []
        row=self.rows[k-1]
        return [(n-y,y) for y in range(1,min(n//2+1,len(row)))
                if n-y<=min(row[y],self.limits[k-1])]

    @lru_cache(None)
    def mixed(self,k,b):
        w=self.rows[k][b]
        table=self.table if k<=8 else parse([strategy_path(w,b)])
        return build(table,w,b,k)[0]

    @lru_cache(None)
    def standard(self,k):
        n=self.limits[k]
        if n<=2:return {}
        a,b=self.divisions(n)[0]
        return self.tree(a,b)

    def tree(self,a,b):
        n=a+b
        k=self.budget(n)
        ensure((a,b) in self.divisions(n),"not an optimal first division")
        # Test the last b labels. Pure replies use the previous complete
        # strategy after restricting to one of the two parts.
        tree={"":frozenset(range(a,n))}
        prev=self.standard(k-1)
        for h,q in prev.items():
            tree["0"+h]=frozenset(i for i in q if i<a)
            tree["2"+h]=frozenset(a+i for i in q if i<b)
        # Mixed reply. Relabel the two intervals from the boundary tree.
        w=self.rows[k-1][b]
        for h,q in self.mixed(k-1,b).items():
            tree["1"+h]=frozenset(i if i<a else i-w+a for i in q if i<a or i>=w)
        return tree

    def csv(self):
        out=["items,minimum_tests,smaller_first_part,larger_first_part"]
        for n in range(3,193):
            cuts=self.divisions(n)
            ensure(cuts,("no opening",n))
            out.extend(f"{n},{self.budget(n)},{b},{a}" for a,b in cuts)
        return "\n".join(out)+"\n"

    def verify(self,exhaustive=False):
        text=self.csv()
        ensure(text==(HERE/"openings.csv").read_text(),"first divisions")
        ensure(self.divisions(192)==[(112,80),(111,81)],"optimal ten-test divisions")
        count=pairs=0
        for n in (range(3,193) if exhaustive else self.limits[2:]):
            k=self.budget(n)
            for a,b in self.divisions(n):
                z=verify_paths(self.tree(a,b),n,k,combinations(range(n),2))
                ensure(z==comb(n,2),"incomplete search")
                pairs+=z
                count+=1
                if n==self.limits[k]:print(f"{n} = {a} + {b}, {k} tests, {z:,} pairs")
        print(f"{len(text.splitlines())-1:,} possible optimal first divisions for sizes 3 through 192.")
        print(f"Replayed {count:,} one-population trees on {pairs:,} hidden pairs.")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    g=p.add_mutually_exclusive_group()
    g.add_argument("--all",action="store_true")
    g.add_argument("--show",type=int,nargs=2,metavar=("ITEMS","SMALLER"))
    args=p.parse_args()
    c=Strategies()
    if args.show:
        n,b=args.show
        tree=c.tree(n-b,b)
        for h in sorted(tree,key=lambda h:(len(h),h)):
            print(h or "root",*sorted(i+1 for i in tree[h]))
    else:
        c.rectangles()
        c.verify(args.all)
