"""Extract the first mixed branch of damred's 329-label strategy.

Source table and attribution are in ../eleven/strategy.txt. The general
Lean compiler accepts only explicit cuts, never a claim of feasibility.
"""
from pathlib import Path as P
import sys
base=P(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'eleven'))
sys.path.insert(0,str(base))
import lower
import play
def run(path):
    q,terminal=lower.verify(lower.rows(None))
    table={}
    def walk(s,cells):
        k=11-len(s)
        parts=sorted((sorted((x,y),key=lambda v:(-len(v),min(v)))for x,y in cells if x and y),
                     key=lambda c:(len(c[0]),len(c[1]),min(c[0])))
        if sum(len(x)*len(y)for x,y in parts)<=1:return
        assert k>0
        pick=q[s]
        nexts=[[],[],[]]
        acts=[]
        for x,y in parts:
            a,b=x-pick,y-pick
            u,v=x&pick,y&pick
            nexts[0].append((a,b))
            nexts[1].extend([(a,v),(u,b)])
            nexts[2].append((u,v))
            if len(x)*len(y)>1:acts.append((len(x),len(y),len(u),len(v)))
        if acts:
            key=k,tuple((a,b)for a,b,_,_ in acts)
            table.setdefault(key,acts)
        for i,group in enumerate(nexts):
            if group:walk(s+str(i),group)
    walk('1',[(q[''],set(range(1,330))-q[''])])
    used={}
    def used_by(k,parts):
        assert sum(a*b for a,b in parts)<=3**k
        s=tuple(sorted((max(a,b),min(a,b))for a,b in parts if a*b>1))
        if not s or (k,s) in used:return
        row=table[k,s]
        used[k,s]=row
        kk=[[],[],[]]
        for x,y,i,j in row:
            kk[0].append((x-i,y-j))
            kk[1].extend([(x-i,j),(i,y-j)])
            kk[2].append((i,j))
        for group in kk:used_by(k-1,group)
    used_by(10,[(192,137)])
    with path.open('x')as f:
        for (k,L),cuts in sorted(used.items(),reverse=True):
            print(k,*[i for r in cuts for i in r],file=f)
    print('Retained',len(used),'of',len(table))
    play.verify(path,192,137)
if __name__=='__main__':run(P(sys.argv[1]))
