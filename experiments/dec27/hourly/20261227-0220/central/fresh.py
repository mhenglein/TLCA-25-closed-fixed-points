"""The letter at the written lambda is directly in R after projection.
This is a finite falsification attempt using both contractions and copying.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[4] / 'resolution'))
from padded_minimum import decorate, advance, bare, charge
from payments import P, B, I, bind, app, field, positions, redexes
STAR='*'
def put(t,p):
    w,u=t
    if not p:
        assert len(u)==1
        return (STAR,)+w,u
    i=int(p[0]);f=list(u);f[i]=put(f[i],p[1:])
    return w,tuple(f)
def word(t,p):
    for d in p:t=t[1][int(d)]
    return t[0]
def direct(w):
    return [z for z in w if isinstance(z,tuple) and z[0]=='R' and STAR in z[1]]
def valid(t):
    return [p for p,v in positions(bare(t)) if direct(word(t,p))]
def one(source,fired,other,count):
    plain=decorate(source)
    decorated=put(plain,fired+'0')
    before=set(redexes(source))
    assert {fired,other}<=before and fired!=other
    def branch(a,b):
        t,_=advance(decorated,{a})
        old=word(decorated,b)[-1]
        # Select every redex retaining the other application's origin.
        sites={p for p in redexes(bare(t)) if word(t,p)[-1]==old}
        finish,_=advance(t,sites)
        return t,finish,sites
    host,out,_=branch(fired,other)
    _,common,sites=branch(other,fired)
    assert out==common
    assert len(valid(host))==1
    assert len(sites)==count and set(valid(out))==sites
    assert all(direct(word(out,s))==direct(word(host,fired)) for s in sites)
    # Whole projecting family of the designated R at one marked position.
    for s in sites:
        who=word(host,fired)
        w=word(out,s)
        assert any(w[i:i+len(who)]==who for i in range(len(w)))
    print('one host,',count,'literal surviving marked R copies')
for arity in [0,1,2,5]:
    dup=bind('x a',app('a',*(['x']*arity)))
    one((dup,P),'1','',arity)
# The written redex isn't initially P. Its right half comes from outside.
one((bind('y',(B,'y')),B),'00','',1)
# The surrounding field list and permanent neutral pair are included.
[place]=[p for p,z in positions(field(0,'hole')) if z=='hole']
one((bind('z',field(0,(B,'z'))),B),'00'+place,'',1)
# A genuine pre-step in the marked redex's argument.
one((B,(I,B)),'','1',1)
