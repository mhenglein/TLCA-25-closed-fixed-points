"""Finite controls, guarded D and a finite key and filler, not the v2 compiler.
Run python3.12 -IB replay.py. Independent of impulse/gate_trace.py.
"""
import sys
from pathlib import Path
src = Path(__file__).resolve().parents[4] / 'resolution'
sys.path.insert(0,str(src))
from payments import B,P,M,D,I,app,bind,head,at,positions,redexes,round_at
from padded_minimum import decorate,advance,bare

def rounds():
    paths=[]
    x=P
    for _ in range(8):
        p=head(x)
        paths.append(p)
        x=round_at(x,{p})
    # t and u discards pending. The final right P is not the old one.
    sites=[r for r,z in positions(x) if z==P]
    assert len(sites)==2 and "1" in sites, sites
    paths.append(next(r for r in sites if r!="1"))
    return paths
chain=rounds()
Z=bind('r z a',app('a','z',app('r','r','z')))
X=app(Z,Z,P)
def peel(t,m):
    out=[]
    path=""
    for _ in range(m):
        t,_=advance(t,{path+"0"})
        t,_=advance(t,{path})
        out.append(path+"001")
        path+="01"
    return t,out+[path+"1"]
def check(m):
    t=decorate(X)
    u,sites=peel(t,m)
    assert len(set(sites))==m+1 and all(at(bare(u),s)==P for s in sites)
    assert all(not a.startswith(b) for a in sites for b in sites if a!=b)
    for k,r in enumerate(chain):
        t,select=advance(t,{"1"+r})
        u,copies=advance(u,{s+r for s in sites})
        assert list(copies.values()) == [select["1"+r]]*(m+1)
        # Compare whole ordered labels, including the unopened tail.
        assert peel(t,m)[0]==u
    print(m,"exposures,",m+1,"disjoint payments times 9, all ordered endpoints equal")
def gate(n,x):
    return (bind("k",("k",x)),I if n==0 else gate(n-1,I))
def C(m,x):
    t=I
    for _ in range(m-1): t=t,I
    return t,x
def delta(x): return round_at(x,set(redexes(x)))
def test_gate(n):
    x=B,gate(n,B)
    for t in range(1,n+3):
        x=delta(x)
        m=n+2-t
        G=C(m,B) if m else B
        assert x==app(G,M,G,D,I,(G,G)),(t,m)
        assert [sum(z==s for _,z in positions(x)) for s in ((B,M),P)]==[int(m==0)]*2
    print("gate",n,"canonical outer spine reached on round",t)
if __name__=="__main__":
    assert not list(redexes(B))
    print("chain",chain)
    for n in (0,1,8,19,32):test_gate(n)
    for m in (1,2,4,8,16):check(m)
