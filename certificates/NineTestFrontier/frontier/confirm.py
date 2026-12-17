"""Verify the public text, replay labeled strategies and rerun all exclusion checks."""
from pathlib import Path
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
from solve import boundary, check_table
from openings import Strategies
import json
import os
import subprocess
import tempfile
from records import EXACT, NOTES, ROOT, ALL, strategy_path
from replay import ensure, verify, parse
from shortshore import SHORT, upper as short_upper

def read(name):
    return (ROOT/name).read_text()

# At these five-test multisets, the public record supplies one more
# cut to keep reconstruction fast. The same recursive check applies.
HINTS = {(1285,1541,1796,2562,2818,3073,3074,3329,3330,4353,5121),
         (2307,2819,2820,3074,3585,4097,4097,4353,4353,5377),
         (2053,2307,2308,4353,4353,4609,5377,5633,5633),
         (1541,2308,3330,4099,4353,4609,5377,6145)}
def positive_tail():
    source=read("positive-tail.cpp")
    check="if(k==5)return pass(5,s);"
    ensure(source.count(check)==1,"positive cutoff")
    keep="&&".join("s!=V{"+",".join(map(str,h))+"}" for h in sorted(HINTS))
    return source.replace(check,"if(k==4)return pass(4,s); if(k==5&&"+keep+")return pass(5,s);")

def compact(a, b):
    """Encode tests with at least two nontrivial rectangles, plus any extra hints."""
    t = parse([strategy_path(a,b)])
    def key(rectangles):
        return tuple(sorted(tuple(sorted((x,y),reverse=True))
                            for x,y in rectangles if x*y > 1))
    def go(k,s):
        if k<=4 or (k==5 and tuple(256*x+y for x,y in s) not in HINTS) or (k<9 and len(s)<2):
            return []
        z=t[k,s]
        children = ([(i,j) for u,v,i,j in z], [(u-i,v-j) for u,v,i,j in z],
                    [p for u,v,i,j in z for p in ((u-i,j), (i,v-j))])
        return [x for u,v,i,j in z for x in (i,j)] + [
            x for child in children for x in go(k-1,key(child))]
    return ' '.join(map(str,[a,b]+go(9,((a,b),))))

def archived():
    notes=json.loads(read("notes.json"))
    ensure([n["id"] for n in notes]==[i for i,_ in NOTES],"note numbers")
    byname={}
    for n,(i,name) in zip(notes, NOTES):
        ensure(n["handle"]=="Cameron-Lyons" and
               n["note"]==read(name+".txt").strip(), i)
        byname[name]=n["note"]
    def body(name):
        return byname[name].split("\n\n",1)[1]+"\n"
    digits = read("digits")
    ensure(body("width2")==digits, "weight transcription")
    ensure(hashlib.sha256(digits.encode()).hexdigest()==
           "0edf124099eb38430d96d26195b0a2964375f8bf49d1e15586295dd7538a535a", "weight hash")
    ensure(body("width3")+body("width4")==read("audit.cpp"),"code transcription")
    alpha="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_"
    rows = [[64*alpha.index(x)+alpha.index(y) for x,y in zip(r[::2],r[1::2])]
            for r in digits.splitlines()]
    ensure(len(rows)==64 and all(len(r)==18 for r in rows), "weight dimensions")
    numbers=list(map(int,read("pr4.txt").split()))
    ensure(numbers==[4]+[x for r in rows for x in r], "two weight representations")
    _,_,suffix,certificate=byname["near2"].split("\n\n")
    ensure(suffix+"\n"==read("positive-tail.cpp"), "positive code")
    posted=set()
    if "accel" in byname:
        extra=read("extra96")
        ensure(body("accel")==extra, "supplemental price transcription")
        ensure(hashlib.sha256(extra.encode()).hexdigest()==
               "e19259bab5e37eab6f12856a3ff708e31bb2d31a1c3911d36e5facfa59caf565", "extra prices")
        ensure(len(extra.splitlines())==96 and
               all(len(r)==36 and set(r)<=set(alpha) for r in extra.splitlines()), "extra dimensions")
    for name in (name for _, name in NOTES[6:] if name!="accel"):
        certificate+="\n"+byname[name].split("\n\n")[-1]
    for row in certificate.splitlines():
        a,b=map(int,row.split()[:2])
        ensure((a,b) in ALL and compact(a,b)==row, (a,b))
        posted.add((a,b))
    ensure(posted==set(ALL)-{(112,80)}, "positive certificate coverage")
    print("Public code, weights, notes and compact instructions agree.",flush=True)

def run(args, stdin=""):
    out=subprocess.run(args,input=stdin,text=True,stdout=subprocess.PIPE,check=True).stdout
    print(out.strip(),flush=True)
    return out.splitlines()

def compile_cpp(folder, name, text):
    src=folder/(name+".cpp")
    binary=folder/name
    src.write_text(text)
    run([os.environ.get("CXX","c++"), "-std=c++17", "-O3",str(src),"-o",str(binary)])
    return str(binary)

def compare_caps():
    """Verify that all three upper programs use the very same table."""
    def parse_table(name, signature):
        source=read(name)
        ensure(source.count(signature)==1, (name,signature))
        body=source.split(signature)[1].split(";",1)[0].strip()
        return ast.literal_eval(body.replace("{","[").replace("}","]"))
    short=parse_table("audit.cpp","V F[]=")
    ensure([len(row) for row in short]==[1,1,2,4,6,11,19,32,55],"row lengths")
    for name in ["census.cpp","check.cpp"]:
        long=parse_table(name,"const State frontier[] =")
        ensure(long==[[0]+row for row in short],name)
    print("All three upper programs agree on the rectangle bounds.",flush=True)

def earlier():
    with tempfile.TemporaryDirectory() as temp:
        source=read("early8.cpp").replace('#include "census.cpp"',read("census.cpp"))
        binary=compile_cpp(Path(temp),"earlier",source)
        out=run([binary,str(ROOT/"bigger.txt")])
        ensure(out[-1]=="Verified 130 exclusions, 4758 first cuts, 27108 distinct six-test lists.","earlier runs")

def extended(text):
    for source,target,count in (("j<=64","j<=160",1),("i<64","i<160",1),("resize(65)","resize(161)",2)):
        ensure(text.count(source)==count,source)
        text=text.replace(source,target)
    return text

EXTRA = {26,30}

# The upper bounds for these shores used a grouped enumeration. The first
# two counts can also be obtained directly, before any price pruning.
GROUPED = {27:(6328,3998),24:(36595,25143),23:(7495,4881),22:(105357,52738),21:(271007,138814),20:(134419,88843),19:(422509,213499),18:(5662290,2549547),17:(1708057,829346),16:(2786730,1140482),15:(1843975,894916),14:(823195,383831),13:(257496,140077),12:(540291,177648),11:(324935,88225),10:(269833,45559)}

def initial(a,b):
    entry=read("audit.cpp").split("\n{256,")[1].split("}};")[0]
    cap=[0,256]+[int(x) for x in entry.split(",")]
    def ok(x,y):
        z=min(x,y)
        return z==0 or z<len(cap) and max(x,y)<=cap[z]
    cuts={(i,j) for i in range(a+1) for j in range(b+1)
          if i*(b-j)+j*(a-i)<=6561 and all(ok(x,y) for x in (i,a-i) for y in (j,b-j))}
    ensure(all((a-i,b-j) in cuts and max(i,a-i)<=256 for i,j in cuts),"complementation")
    mixed={tuple(sorted((tuple(sorted((i,b-j))),tuple(sorted((a-i,j)))))) for i,j in cuts}
    return len(cuts),len(mixed)

# The paper reports these boundary checks from its solver logs. We provide
# independent replays. Transpose the 95 x 94 strategy to attain 94 x 95.
BASELINE = ((97,93,552,276,142),(96,94,553,277,24),(95,95,552,146,1))

DEEP = {10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,55,56,57,58,59,60,61,62,63,68,71,73,75,77,79,82,85,86}

def crosscheck_counts():
    """Check the submitted enumeration sizes and the unpruned first cuts."""
    ensure([b for a,b,c in EXACT]==list(range(92,9,-1)),"nine-test coverage")
    notes=json.loads(read("notes.json"))
    ensure({b for a,b,c in EXACT}>=set(GROUPED),"grouped entries")
    for a,b,c in EXACT:
        s=a+1
        ensure(initial(s,b)==(c,(c+1)//2),("first cuts",s,b))
        if b in GROUPED:
            n,g=GROUPED[b]
            want=f"{s}×{b}   {c}   {(c+1)//2}   {n}   {g}"
            ensure(any(want in z["note"].splitlines() for z in notes),want)
    for a,b,c,m,n in BASELINE:
        ensure(initial(a,b)==(c,m),("reported boundary",a,b))
        ensure(tuple(sorted((a-1,b),reverse=True)) in ALL,("reported strategy",a,b))
    print("All 86 first-cut counts agree with the eight-test bounds.",flush=True)

def compact_positive(folder,selected):
    src=read("audit.cpp")
    line=" int a=113,b=80;"
    ensure(src.count(line)==1,line)
    exe=compile_cpp(folder,"positive",src.split(line)[0]+positive_tail())
    data=read("digits")+"".join(compact(a,b)+"\n" for a,b in selected)
    expected=["Leaves 5616"]+[f"YES {a} {b}" for a,b in selected]
    ensure(run([exe],data)==expected,"compact strategies")

def direct(folder,a,b,cuts):
    """Optional recheck with the separate, ungrouped public recursion."""
    text=read("audit.cpp").replace(" int a=113,b=80;",f" int a={a},b={b};")
    if a>256:
        old="for(int i=0;i<=a;i++)for(int j=0;j<=b;j++)"
        ensure(text.count(old)==1,"first-cut loop")
        text=text.replace(old,"for(int i=max(0,a-256);i<=min(256,a);i++)for(int j=0;j<=b;j++)")
    if b in DEEP:
        text=text.replace("(k==7||pass(h,z))","pass(h,z)")
    if b in GROUPED:
        branch="if(k==8)return pass(h,z);"
        ensure(text.count(branch)==1,branch)
        text=text.replace(branch,"")
    data=read("digits")
    if b in EXTRA:
        text=extended(text)
        data+=read("extra96")
    program=compile_cpp(folder,"direct"+str(b),text)
    result=run([program],data)
    ensure(result[:2]==["Leaves 5616",f"Ordered cuts {cuts} remaining 0"],(a,b,cuts))

def check_cpp(args,selected):
    with tempfile.TemporaryDirectory() as temp:
        folder=Path(temp)
        compact_positive(folder,selected)
        include='#include "census.cpp"'
        ensure(read("grouped.cpp").count(include)==1,include)
        src=read("grouped.cpp").replace(include, read("census.cpp"))
        grouped=compile_cpp(folder,"grouped",src)
        exclusion=[(a+1,b,c,(c+1)//2) for a,b,c in EXACT]+[t[:4]for t in BASELINE]
        baseline={b:n for a,b,c,m,n in BASELINE}
        jobs=[t for t in exclusion if args.shore in (None,t[1])]
        # Start longer checks first. No partial or timed-out run is a proof.
        jobs.sort(key=lambda t:(t[1]>=40,t[1]))
        def one(job):
            a,b,c,m=job
            cmd=[grouped,ROOT/"bigger.txt",ROOT/"prime6",str(a),str(b),ROOT/"focus.txt"]
            counted=args.counts and (b in GROUPED or b in baseline)
            if counted:cmd.append("--counts")
            print(f"Checking {a} x {b}",flush=True)
            out=subprocess.run(cmd,text=True,stdout=subprocess.PIPE)
            result=out.stdout.splitlines()
            if out.returncode:
                print(out.stdout,flush=True)
                out.check_returncode()
            ensure(result[-1]==f"EXCLUDED {a} x {b} in nine tests",(a,b))
            ensure(f"First cuts {m}" in result,(a,b,c,m))
            def value(prefix):
                v,=[int(s.split()[-1]) for s in result if s.startswith(prefix)]
                return v
            n=value("Six-test states to check ")
            g=value("Groups ")
            ensure(0<=g<=n,(a,b,n,g))
            if counted:
                if b in baseline:ensure(n==baseline[b],(a,b,n))
                else:ensure((n,g)==GROUPED[b],(a,b,n,g))
            print(f"EXCLUDED {a} x {b} after {c} ordered cuts, {m} mixed lists, {n} six-test lists, {g} groups.",flush=True)
            if b<=92 and ((b not in GROUPED and args.both) or (b in GROUPED and args.slow_reference)):
                direct(folder,a,b,c)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(one,jobs))
        print("Verified",len(jobs),"nine-test exclusions.",flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through-eight",action="store_true",help="only check earlier rectangles through eight tests")
    parser.add_argument("--both",action="store_true",help="also run the public direct recursion for cases outside GROUPED")
    parser.add_argument("--slow-reference",action="store_true",help="also run the much slower public direct recursion for GROUPED cases")
    parser.add_argument("--counts",action="store_true",help="reproduce the submitted list counts with the original first pass")
    parser.add_argument("--jobs",type=int,default=1,help="number of simultaneous nine-test exclusions")
    parser.add_argument("--quick",action="store_true",help="check transcripts, counts of first cuts and strategies only")
    parser.add_argument("--shore",type=int,help="restrict the main checks to one fixed side (1 through 95)")
    args=parser.parse_args()
    ensure(args.jobs>=1,"--jobs must be positive")
    extras=args.both or args.slow_reference or args.counts
    ensure(not (args.quick and extras),"--quick skips the upper checks")
    compare_caps()
    known=Strategies()
    if args.through_eight:
        ensure(not (extras or args.quick or args.shore is not None),"use --through-eight alone")
        known.rectangles()
        earlier()
        raise SystemExit(0)
    selected=[p for p in ALL if args.shore in (None,p[1]) or (args.shore==95 and p==(95,94))]
    early=[p for p in SHORT if args.shore in (None,p[1])]
    ensure(selected or early,"invalid selection")
    archived()
    crosscheck_counts()
    check_table(boundary())
    for a,b in selected+early:
        verify(strategy_path(a,b),a,b)
    if args.shore is None:
        known.rectangles()
        known.verify()
    if not args.quick:
        if early:short_upper()
        if selected:
            earlier()
            check_cpp(args,selected)
    print("All selected checks passed.")
