"""Finite exhaustive tests for the rooted BFS enumeration in desk note 573155."""
from itertools import permutations, product
from math import factorial
from collections import Counter

def rooted(n, d):
    table = []
    images = [set() for _ in range(d)]
    def visit(seen):
        if len(table) == n*d:
            if seen == n:
                yield tuple(table)
            return
        row, color = divmod(len(table), d)
        if row == seen:
            return
        for v in range(min(n, seen+1)):
            if v not in images[color]:
                images[color].add(v)
                table.append(v)
                yield from visit(max(seen, v+1))
                table.pop()
                images[color].remove(v)
    yield from visit(1)

def reroot(table, d, root):
    order = [root]
    label = {root: 0}
    code = []
    for x in order:
        for j in range(d):
            y = table[x*d+j]
            if y not in label:
                label[y] = len(order)
                order.append(y)
            code.append(label[y])
    return tuple(code)

def sizes(n):
    if n == 0:
        yield ()
    for s in range(1, n+1):
        for rest in sizes(n-s):
            yield (s,) + rest

def assemble(parts, ds, d):
    off, out = 0, []
    for s,t in zip(parts, ds):
        out.extend(off+y for y in t)
        off += s
    return tuple(out)

def classkey(table,n,d):
    rest = set(range(n))
    components = []
    while rest:
        root = min(rest)
        stack, comp = [root], {root}
        while stack:
            u = stack.pop()
            for v in table[d*u:d*(u+1)]:
                if v not in comp:
                    comp.add(v)
                    stack.append(v)
        rest -= comp
        components.append((len(comp),min(reroot(table,d,u) for u in comp)))
    return tuple(sorted(components))

def partitions(n, minimum=1):
    if n==0:
        yield ()
    for k in range(minimum,n+1):
        for r in partitions(n-k,k):
            yield (k,)+r

def centralizer(part):
    z=1
    for k,m in Counter(part).items():
        z *= k**m*factorial(m)
    return z

def check(n,d):
    roots = {s:list(rooted(s,d)) for s in range(1,n+1)}
    canonical={}
    for s,codes in roots.items():
        assert codes == sorted(set(codes))
        found=set()
        for i,t in enumerate(codes,1):
            low=min(reroot(t,d,r) for r in range(s))
            canonical[s,t]=t==low
            if t==low:
                found.add(low)
            assert low in found and i<=s*len(found)
    outputs=set()
    raw=0
    for parts in sizes(n):
        for tables in product(*(roots[s] for s in parts)):
            raw+=1
            if all(canonical[s,t] for s,t in zip(parts,tables)):
                pair=tuple(zip(parts,tables))
                if pair != tuple(sorted(pair)):
                    continue
                t=assemble(parts,tables,d)
                assert pair==classkey(t,n,d) and pair not in outputs
                outputs.add(pair)
    count=sum(centralizer(p)**(d-1) for p in partitions(n))
    assert len(outputs)==count
    assert raw <= n*n*factorial(n)**(d-1)
    if n<=4 and d<=2:
        ground={classkey(tuple(p[i] for i in range(n) for p in ps),n,d)
                for ps in product(permutations(range(n)),repeat=d)}
        assert ground==outputs
    print(f'n={n}, d={d}, classes={count}, rooted component lists={raw}',flush=True)

for d,maxn in [(2,6),(3,4),(4,3)]:
    for n in range(1,maxn+1):
        check(n,d)
