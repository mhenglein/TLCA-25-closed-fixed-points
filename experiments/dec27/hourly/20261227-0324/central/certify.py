"""Finite graph certificate checker for graph.md. No third-party libraries.
Input is the aligned pair of ordered-word maps, with omitted nodes specified
by the caller. No attempt to recognize arbitrary blind zeros or beta classes.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from useful import paths,nodes
from deposit import m,act,both,decorate,y,sub,arg,old,guest,bare
PATS=('ARRRRRAA','ARRARRAA')
def matching(route,s,stream):
    return all(x==stream[(i+s)%len(stream)] for i,x in enumerate(route))
def supported(alpha,beta,start):
    assert set(alpha)==set(beta)
    available=set(start)
    promote={z:({v for _,v in paths(beta[z])},{v for _,v in paths(alpha[z])}) for z in alpha}
    todo=set(alpha)
    while True:
        enabled={z for z in todo if promote[z][0] <= available}
        if not enabled:return available,set(alpha)-todo
        todo-=enabled
        for z in enabled:available.update(promote[z][1])
def check(alpha,beta,start,period,weights):
    """Check a certificate, picking the best compatible beta target.
    A nonempty failure result is a failed certificate only.
    All weights are nonnegative naturals. Missing entries mean zero."""
    assert all(type(v)==int and v>=0 for v in weights.values())
    assert period and all(a in PATS for a in period)
    s=''.join(period)
    U,allowed=supported(alpha,beta,start)
    def score(p,x,i):return len(p)+weights.get((x,(i+len(p))%len(s)),0)
    count=0
    for z in sorted(allowed):
        a,b=[set(paths(src[z])) for src in (alpha,beta)]
        for i in range(len(s)):
            right=max(score(p,x,i) for p,x in b if matching(p,i,s))
            for p,x in sorted(a):
                if matching(p,i,s):
                    count+=1
                    if score(p,x,i)>8+right:
                        return False,(z,i,p,x,score(p,x,i),right)
    return True,(len(U),len(allowed),count)
def enc(word,x):
    val=(x,)
    for c in reversed(word): val=((c,val),x)
    return val
def synthetic():
    a,b=PATS
    alpha={0:enc(a+a,1)}
    beta={0:(1,)}
    assert not check(alpha,beta,{1},[a],{})[0]
    assert check(alpha,beta,{1},[b],{})[0]
    assert check(alpha,beta,{1},[a],{(1,0):7})[0]==False
    assert check(alpha,{0:enc(a,1)},{1},[a],{})[0]
    # A nonconstant weight pays for a transient high-cost edge, no cycle.
    alpha={0:enc(a+a,2)}
    assert not check(alpha,beta,{1},[a],{})[0]
    assert check(alpha,beta,{1},[a],{(1,i):8 for i in range(8)})[0]
    assert check(alpha,beta,{3},[a],{})==(True,(1,0,0))
    print("7 graph checks PASS",flush=True)
def real():
    src=decorate(y(0))
    ax,_=act(src,0)
    au=sub(ax,old); bu=both(src,[arg])
    assert bare(au)==bare(bu)
    alpha=dict(nodes(au));beta=dict(nodes(bu))
    for omit in (False,True):
        mask=lambda d:{k:v for k,v in d.items() if not (omit and k.startswith(arg))}
        initial={x for p,w in nodes(ax) if p.startswith('01') and not p.startswith(old)
            and not (omit and p.startswith(guest)) for _,x in paths(w)}
        ok,details=check(mask(alpha),mask(beta),initial,[PATS[0]],{})
        print("exclude C",omit,"zero-potential certificate",ok,details,flush=True)
        assert omit==ok
if __name__=='__main__':synthetic();real()
