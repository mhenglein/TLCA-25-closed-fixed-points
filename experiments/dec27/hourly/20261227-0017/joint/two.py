"""Finite witness check of a double selector that pays for every path simultaneously.
The closed normal filler used by payments is only for the test. No v2 controller run.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"20261226-2316/phase"))
from phase import paths,decorate,bare,head,get,advance,positions,at,graph
from padded_minimum import M,I,P,field,bind,app
from walk_words import binder
from itertools import product

L=bind("x",app("x",M,"x"))
def R(D):return bind("h",app("h",I,I,D,I,I,L))
D2=bind("j r s v t", field(0,("s","t")))
R2=R(D2)
D1=bind("j r s t",app("s",R2,"t"))
R1=R(D1)
x=L,R1
[slot]=[p for p,v in positions(field(0,"slot")) if v=="slot"]
Z,Y="ARRRRRAA","ARRARRAA"
t=decorate(x)
old=get(t,'0')[0][-1]
where=""
def kids(w,c):
    return [v for a in w if isinstance(a,tuple) for k,v in [a] if k==c]
def descend(w,z):
    return [w] if not z else [v for c in kids(w,z[0]) for v in descend(c,z[1:])]
def fork(w,n):
    if n==0: return old in w
    return any(fork(prev,n-1) for mid in descend(w,"ARR")
               for a in kids(mid,"A") for b in kids(mid,"R")
               if a==b for prev in descend(a,"RRAA"))
def origin(w):
    return {(v,c) for v,c in paths(w) if c==old}
nodes=dict(positions(x))
for p,v in nodes.items():
    if isinstance(v,int):binder(nodes,p)
print("closed nodes",len(nodes),"old L origin",old,"slot",slot)
for j in range(3):
    assert at(bare(t),where)==x
    charges=[]
    for i in range(19):
        u=at(bare(t),where)
        p=where+head(u)
        if i==0: assert at(bare(t),p)==x
        if i==9: assert u==app(L,R2,R1)
        t,paid=advance(t,{p})
        charges.append(max(len(v) for v,c in paths(paid[p])))
    assert at(bare(t),where)==field(0,x)
    where+=slot
    w=get(t,where+"0")[0]
    assert fork(w,2*(j+1))
    demand={("".join(ls),old) for ls in product((Z,Y),repeat=2*(j+1))}
    live=origin(w)
    assert demand<=live
    print("openings",j+1,"selected depths",charges,"exact paths",len(demand),"max",max(len(v) for v,c in live),"identical d branches",True,flush=True)
    if j==0:
        a=get(t,where)
        b=decorate(x)
        assert bare(a)==bare(b)
        for periods in range(1,4):
            for vals in product((Z,Y),repeat=periods):
                period=''.join(vals)
                vs=[(old,(-16*i)%len(period)) for i in range(periods+1)]
                edges=set(graph([(w,(old,))],period))
                assert vs[0]==vs[-1]
                for src,dst in zip(vs,vs[1:]):
                    assert (src,dst,8) in edges
        print("checked every pure or mixed period of one to three blocks")
