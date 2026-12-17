"""Generate direct applications of a proved Lean lemma from cut instructions.

The emitted file stands alone. Every child argument must have precisely the
computed type. The generator and the text files are outside the trusted base.
"""
from collections import Counter
from pathlib import Path

def read(path):
    data = {}
    for line in path.read_text().splitlines():
        k, *entries = map(int, line.split())
        if len(entries) % 4 or not entries:
            raise ValueError(line)
        cuts = sorted(zip(entries[::4],entries[1::4],entries[2::4],entries[3::4]))
        key = k, tuple((a,b) for a,b,_,_ in cuts)
        if key in data:
            raise ValueError(key)
        for a,b,i,j in cuts:
            if not (a >= b > 0 and a*b > 1 and 0 <= i <= a and 0 <= j <= b):
                raise ValueError((a,b,i,j))
        data[key] = [(a-i,i,b-j,j) for a,b,i,j in cuts]
    return data

def children(cuts):
    p,q,r = [],[],[]
    for a,b,c,d in cuts:
        p.append((a,c))
        q.extend(((a,d),(b,c)))
        r.append((b,d))
    return [tuple(sorted((max(x,y),min(x,y)) for x,y in w if x*y)) for w in (p,q,r)]

def size(s):
    return sum(x*y for x,y in s)

def literal(s):
    return '[' + ','.join('(%d,%d)' % t for t in s) + ']'

def terms(cuts):
    return '[' + ','.join('⟨%d,%d,%d,%d⟩' % t for t in cuts) + ']'

class Proof:
    def __init__(self):
        self.rules = {}
        self.conclusions = {}
        self.rows = []
        self.count = Counter()
        self.most = 0

    def prove(self,k,s,table):
        if size(s) > 3**k:
            raise ValueError(('too many pairs',k,s))
        if not s:
            return '(trivial_empty %d)' % k
        if s == ((1,1),):
            return '(trivial_one %d)' % k
        if (k,s) in self.rules:
            return self.rules[k,s]
        singles = s.count((1,1))
        cuts = list(table[k,s[singles:]]) if len(s)>singles else []
        room = [3**(k-1)-size(t) for t in children(cuts)]
        for _ in range(singles):
            j = next(j for j in range(3) if room[j]>0)
            cuts.insert(0,((1,0,1,0),(0,1,1,0),(0,1,0,1))[j])
            room[j] -= 1
        assert tuple((a+b,c+d) for a,b,c,d in cuts)==s
        lower = [self.prove(k-1,t,table) for t in children(cuts)]
        name = 'node%d' % (len(self.rules)+1)
        self.rules[k,s] = name
        self.count[k] += 1
        self.most = max(self.most,len(cuts))
        self.rows.append('private theorem %s : Good %d %s :=\n  step %d %s %s\n' %
                         (name,k,literal(s),k-1,terms(cuts),' '.join(lower)))
        return name

    def add(self,path):
        table = read(path)
        k = max(t for t,_ in table)
        (s,) = [x for m,x in table if m==k]
        ((a,b),) = s
        name = 'tests%d_%d_%d' % (k,a,b)
        if name in self.conclusions:
            raise ValueError(name)
        n = self.prove(k,s,table)
        self.conclusions[name] = ('theorem %s : Searchable %d %d %d :=\n'
                                  '  Good.searchable %s\n' % (name,k,a,b,n))
        print(path.name,name,n,len(self.rules))
