"""Compile the complete list of positive row witnesses to Lean proof terms.

The input directory contains a frontier directory of cuts, bounds.txt,
damred192.txt and optionally a directory named rectangles with further
ten-test witnesses. Generated proofs depend only on Lean's Std.
"""
from emit import Proof,read,literal
from pathlib import Path
import sys

def rows_of(path):
    result=[]
    for line in path.read_text().splitlines():
        k,n,*width=map(int,line.split())
        assert k==len(result) and len(width)==n
        assert width[0]==2**k
        assert all(a>b for a,b in zip(width,width[1:])) and min(width)>=n
        result.append(width)
    assert len(result)==10
    return result

def compile_file(folder,dest):
    home=Path(__file__).resolve().parent
    F=folder/'frontier'
    widths=rows_of(folder/'bounds.txt')
    earlier=read(F/'previous.txt')
    rules=Proof()
    sections=[]
    supports=[]
    table=[]
    openings=[]
    maxima=[2]
    join=[]
    declarations=['theorem cap0 : Population 0 2 := zeroBudget']
    for k,row in enumerate(widths):
        v=maxima[-1]
        cells=[];names=[]
        for b,a in enumerate(row,1):
            key=(k,((a,b),))
            if k<9:
                data=earlier
            else:
                data=read(F/('strategy.txt' if a==112 and b==80 else 'strategy%d.txt'%a))
                assert key in data
            name='tests%d_%d_%d'%(k,a,b)
            witness=rules.prove(*key,data)
            cells.append((a,b))
            names.append(name)
            sections.append('theorem %s : Searchable %d %d %d := Good.searchable %s\n'%
                            (name,k,a,b,witness))
            for c in range(max(b,v+1-b),min(a,v)+1):
                if c+b>=3:openings.append((c+b,k+1,b,c))
        best,left,right=max((min(v,a)+b,min(v,a),b) for b,a in enumerate(row,1)if b<=v)
        maxima.append(best)
        name='tests%d_%d_%d'%(k,row[right-1],right)
        declarations.extend([
            'theorem start%d : Opening %d %d %d :=\n'
            '  openWith (cap%d.restrict (by decide)) (cap%d.restrict (by decide))\n'
            '    (%s.restrict (by decide) (by decide))' %
            (k+1,k+1,left,right,k,k,name),
            'theorem cap%d : Population %d %d := start%d.population'%(k+1,k+1,best,k+1)])
        listing=',\n'.join('  '+literal(cells[i:i+8])[1:-1]for i in range(0,len(cells),8))
        supports.extend([
            'def row%d : List Rect := [\n%s\n]'%(k,listing),
            'theorem row%d_ok : Supports %d row%d :=\n'%(k,k,k)+
            '\n'.join('  Supports.add %s ('%n for n in names)+
            '\n  Supports.empty %d'%k+')'*len(names)])
        table.append('  | %d => (%d, row%d)'%(k,v,k))
        join.append('  | %d => ⟨cap%d, row%d_ok⟩'%(k,k,k))
        print('Certified rule inputs',k,len(cells),len(rules.rules))
    assert maxima==[2,2,3,5,8,13,22,38,65,112,192]
    records=[tuple(map(int,line.split(','))) for line in (F/'openings.csv').read_text().splitlines()[1:]]
    assert sorted(records)==sorted(openings) and len(records)==4416
    # Also retain the separate public 110 by 81 witness in the archive.
    rules.add(F/'strategy110.txt')
    rules.add(folder/'damred192.txt')
    for path in sorted((folder/'rectangles').glob('*.txt')):
        rules.add(path)
    extra=[
        '/-- Previous one-population size and list of (larger, smaller) rectangles. -/\n'
        'def menu : Nat → Nat × List Rect\n'+'\n'.join(table)+'\n  | _ => (0,[])',
        'theorem menu_ok (k : Nat) (h : k ≤ 9) :\n'
        '    Population k (menu k).1 ∧ Supports k (menu k).2 :=\n'
        '  match k with\n'+'\n'.join(join)+'\n  | _ + 10 => by omega',
        '/-- Every listed rectangle, in either orientation, gives all smaller cases. -/\n'
        'theorem nineSuffices {a b : Nat} (h : Below a b row9) : Searchable 9 a b :=\n'
        '  row9_ok.below h',
        '/-- The constructive direction of the first-query classification. -/\n'
        'theorem possibleOpening {k a b : Nat} (h : k ≤ 9)\n'
        '    (u : a ≤ (menu k).1) (v : b ≤ (menu k).1) (w : Below a b (menu k).2) :\n'
        '    Opening (k+1) a b :=\n'
        '  supportedOpening (menu_ok k h).1 (menu_ok k h).2 u v w',
        'theorem second192 : Opening 10 111 81 :=\n'
        '  openWith (cap9.restrict (by decide)) (cap9.restrict (by decide)) tests9_111_81',
        '/-- The mixed branch below is extracted from damred’s 329-item construction. -/\n'
        'theorem start11 : Opening 11 137 192 :=\n'
        '  openWith (cap10.restrict (by decide)) cap10 tests10_192_137.transpose',
        'theorem size329 : Population 11 329 := start11.population']
    names=['nineSuffices','possibleOpening','start10','second192','cap10','start11','size329',*rules.conclusions]
    header=('/-\nAdaptive quantitative testing. Constructive proofs only.\n'
            'The strategy for 192 by 137 is extracted from damred’s proof for 329 items.\n'
            'https://github.com/lefttosolve2/open-math-agents/pull/303898\n'
            'Source problem and background https://arxiv.org/abs/2609.38489\n'
            'All statements and all proof terms below are checked with import Std.\n-/')
    parts=[header,*[(home/(t+('.lean' if t=='Channel' else '.inc'))).read_text().strip() for t in ['Channel','Boundary','Population']],
           'namespace CountTests','/- Explicit cut certificates. -/',*rules.rows,
           '/- Certified rectangles. -/',*sections,*rules.conclusions.values(),
           '/- Finite boundary tables. -/',*supports,*declarations,*extra,
           *['#print axioms '+n for n in names],'end CountTests\n']
    with dest.open('x')as f:f.write('\n\n'.join(parts))
    print('Covered',len(openings),'openings',len(rules.rules),'steps',len(names),'axiom reports')
    print('Certificate',dest,dest.stat().st_size,'bytes')
if __name__=='__main__':compile_file(Path(sys.argv[1]),Path(sys.argv[2]))
