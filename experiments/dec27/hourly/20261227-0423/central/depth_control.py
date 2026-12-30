"""Small open term tests for the two quantifiers of shield.md, not the compiler.
de Bruijn application and binder convention from the existing reference.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[4] / 'resolution'))
from walk_words import positions,kind,contract,redexes
from itertools import product
from functools import lru_cache
v='v';I=(0,);D=((0,0),);O=(D,D)
def F(x):
    # Pure old list. The open height is measured by permanent Ω-spines only.
    return (((O,I),((0,(((0,I),x),)),)),I)
def power(m,x):
    for _ in range(m):x=F(x)
    return x
def self_contained(t,d=0):
    if not isinstance(t,tuple):return t==v or isinstance(t,int) and 0<=t<d
    return all(self_contained(u,d+(len(t)==1)) for u in t)
def permanent(t):
    # A sufficient criterion only.
    if not self_contained(t):return False
    while kind(t)=='a':
        if t==O:return True
        t=t[0]
    return t==v
def depths(t):
    nodes=dict(positions(t))
    return [sum(permanent(nodes[p[:k]]) for k in range(len(p))) for p,x in nodes.items() if x==v]
def fill(t,r):
    if isinstance(t,tuple):return tuple(fill(x,r) for x in t)
    return next(r) if t==v else t
def reducts(t,limit):
    found={t}; todo={t}
    for _ in range(limit):
        fresh={contract(x,p) for x in todo for p in redexes(x)}-found
        found.update(fresh);todo=fresh
    return found
def run():
    tcount=0;dcount=0;replays=0;erased=0;many=0
    for m in range(1,5):
        h=power(m,v)
        fn=[(0,),((0,0),),(((0,0),0),),(I,),((0,I),),((((1,0),0),),)]
        terms=[(f,h) for f in fn]+[((D,f),h) for f in fn]+[(h,(f,h)) for f in fn]
        for t in terms:
            for x in reducts(t,4):
                tcount+=1; ds=depths(x);erased+=not ds;many+=len(ds)>1
                assert all(d>=2*m for d in ds)
                dcount+=len(ds)
                if len(ds)>4:continue
                for zs in product([O,(O,I)],repeat=len(ds)):
                    real=fill(x,iter(zs))
                    for p in redexes(x):
                        y=contract(x,p)
                        r=contract(real,p)
                        # Independent fillings may differ across copies. Certify the
                        # replay at all surviving free names and all exterior nodes.
                        ry=dict(positions(r))
                        for q,a in positions(y):
                            if a==v:assert ry[q] in zs
                            elif isinstance(a,tuple):assert kind(ry[q])==kind(a)
                            else:assert ry[q]==a
                        replays+=1
                assert all(d==2*m for d in depths(h))
    # A head lambda cannot be treated as an opaque zero.
    assert not redexes((v,I)) and '' in redexes((I,I))
    # Unbounded depth somewhere else need not affect the minimum.
    assert min(depths((power(30,v),v)))==1
    assert sorted(depths((((0,power(30,v)),v),)))==[0,60]
    print('open syntax cases',tcount,'occurrences',dcount,'replayed steps',replays)
    print('erased',erased,'multiple copies',many,'lambda/quantifier controls PASS')
if __name__=='__main__':run()
