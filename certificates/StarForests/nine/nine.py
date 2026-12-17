from math import comb,lcm
def pc(x):return bin(x).count("1")
N=62
U=(1<<N)-1
Z=lcm(*range(1,N+1))
r=range(N)
data=[
'214fa71dbaa82baa 54b31be29aaad1c6 0f0a574fc22fb236 8db90ce96393ac53 e826cd2b3a99b139',
'4640bcbffca017c5 65b2b9926da4c936 91db03a7b346a365 18d39d59e1ac2ec9 4535e467c85e5656',
'ef151d225497e836 8162f69d55962e65 c2a9e8d9664d2ec6 5b90ce8e84fce29c 95e033e3d2954e99']
P,Q,E=0x1baa8ffff,0x1eb058e27fffffff,0x1fca0ffff
def bit(s,i):return s>>i&1
def layers(row):
    A,B,C,F,D=[int(x,16)&U for x in row.split()]
    def split(m):return [m,U^m]
    assert max(pc(i) for i in split(A))<=32
    assert max(pc(i) for i in split(B))<=31
    T=[(8,1,split(A)),(7,1,split(B)),(5,0,[U]),
       (5,1,split(C)),(5,1,split(D)),
       (5,2,[x&y for x in split(C) for y in split(F)])]
    R=[(1<<(d+j),I,1<<j,comb(k,j))
       for k,d,G in T for I in G for j in range(k+1)]
    for h,I,t,w in R:
        assert pc((I&((1<<h)-1)))==min(pc(I),t)
    for j in range(10):
        for i in r:
            assert sum(w for h,I,t,w in R if h==1<<j and bit(I,i))==comb(9,j)
    return R
def cap(R,s):
    return sum(w*min(t,pc((s&I))) for h,I,t,w in R)
H=[sum(comb(9,j)*min(i,1<<j) for j in range(10)) for i in range(N+1)]
def mx(s,t=0):
    v=[0]
    f=[0]
    for i in r:
        b=i+1
        v.append(v[i]+bit(s,i)+bit(t,i))
        f.append(max(f[a]+(H[b]-H[a])*(v[b]-v[a])*(Z//(b-a))
                     for a in range(b)))
    return f[-1]//Z

def loss(y,R,D,L,X,goal):
    # L forced in, X forced out. Eliminate the forced vertices.
    J=[i for i,z in enumerate(y) if z and not bit(L|X,i)]
    rem=sum(z for i,z in enumerate(y) if bit(L,i))
    edges=[]
    for I,t,w in R:
        a=min(t,pc((L&I)))
        rem-=a*w*D
        if t>a:edges.append((I,t-a,w*D))
    rem+=sum(y[i] for i in J)
    if rem<goal or not J:return rem
    n=N+len(edges)+2
    adj=[[] for _ in range(n)]
    def add(a,b,c):
        e=[b,c,None]
        f=[a,0,e]
        e[2]=f
        adj[a].append(e)
        adj[b].append(f)
    for i in J:add(N,i,y[i])
    for a,(I,t,w) in enumerate(edges,N+2):
        add(a,N+1,t*w)
        for i in J:
            if bit(I,i):add(i,a,w)
    while rem>=goal:
        seen=set()
        def send(a,c):
            if a==N+1:return c
            seen.add(a)
            for e in adj[a]:
                b,m,f=e
                if m and b not in seen:
                    z=send(b,min(c,m))
                    if z:
                        e[1]-=z
                        f[1]+=z
                        return z
            return 0
        z=send(N,rem-goal+1)
        if not z:break
        rem-=z
    return rem

def exceptions(R):
    found=set()
    cases=0
    for a in r:
        for b in range(a+2,N+1):
            C=[(I,t,w)for h,I,t,w in R if a<h<b and h>1]
            if not C:continue
            D=b-a
            cases+=1
            Y=[sum(comb(9,j)*(D if i<a else (1<<j)-a)
               for j in range(1,6) if a<1<<j<b) for i in range(b)]
            goal=D if b>32 else 1
            def visit(L,X,k):
                if loss(Y,C,D,L,X,goal)<goal:return
                assert b>32
                if k==N:found.add(L)
                else:
                    visit(L|1<<k,X,k+1)
                    visit(L,X|1<<k,k+1)
            visit(0,0,0)
    assert cases==1300
    bad={s for s in found if mx(s)>cap(R,s)}
    print(cases,len(found),len(bad),flush=True)
    return bad
def run():
    A,B,C=map(layers,data)
    assert exceptions(A)=={P,Q}
    assert (cap(A,P),cap(A,Q))==(9181,12663)
    for T,s,exc in [(B,P,{E}),(C,Q,set())]:
        assert {t for t in exceptions(T)
                if mx(s,t)>=cap(A,s)+cap(T,t)+2}==exc
    assert E&65535==65535 and E>>33==0
    V=H[33]-H[16]
    m=[0]*(V+1)
    for i in range(1,18):
        profit=sum(bit(E,j)for j in range(16,16+i))
        for z in range(i,V+1):
            m[z]=max(m[z],m[z-i]+profit)
    assert H[16]+m[V]==cap(B,E)==9181
    print('OK 62',H[16],V,m[V])
if __name__=='__main__':
    run()
