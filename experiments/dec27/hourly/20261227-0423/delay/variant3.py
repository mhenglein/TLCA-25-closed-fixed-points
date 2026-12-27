"""Three-supply delayed carrier probe.

Z has a third binder s and D(t)=lambda a. Z Z t a.  Three head supplies
under the retained lambda map D(t) to D(H(t)) exactly.  The old carrier was a
closed zero.  D(t) is headed by a lambda and Z Z t has a lambda reduct, so
the carrier has no ineligible closed-zero ancestor on the active path.
"""
import sys
from pathlib import Path
src=Path(__file__).resolve().parents[4] / 'resolution'
sys.path.insert(0,str(src))
central=Path(__file__).resolve().parents[4] / "dec27" / 'hourly/20261227-0324/central'
sys.path.insert(0,str(central))
from payments import P,I,app,bind,head,at,positions,field
from walk_words import kind
from padded_minimum import decorate, advance, bare
import deposit
from itertools import product

m=2
def layer(z): return field(0,z)
def H(z):
    for _ in range(m): z=layer(z)
    return z
Z=bind('z d s',app('z','z',H('d'),'s'))
def D(t): return bind('a',app(Z,Z,t,'a'))
def seed(n):
    v=P
    for _ in range(n): v=H(v)
    return v
def y(n): return app(deposit.R,deposit.R,D(seed(n)),I)
def dest(n): return deposit.Q(y(n),D(seed(n)))
def place(t,x):
    [s]=[s for s,z in positions(t) if z==x]
    return s
old=place(deposit.Q('a1','a2'),'a1')
guest=place(deposit.Q('a1','a2'),'a2')
edge=place(layer('a1'),'a1')
arg='01'                         # D(seed(n)) root in y(n)
def sub(t,p):
    for i in p:t=t[1][int(i)]
    return t
def count(t): return sum(1 for _ in positions(t))

def steps():
    t=P;out=[]
    for i in range(1,11):
        a=head(t);marks={a}
        if i==7:
            marks.update(a+'0'+s for s,z in positions(at(t,a+'0'))
                         if kind(z)=='a' and z[0]==I)
        t=deposit.round_at(t,marks);out.append(marks)
    assert t==layer(P)
    return out
opening=steps()

def act(t,n,oldpath=''):
    marks=[]
    # P is at 001 relative to D's root.  The m old H layers follow it.
    pre=oldpath+arg+'001'+edge*(m*n)
    for _ in range(m):
        assert at(bare(t),pre)==P
        for selectors in opening:
            t,paid=advance(t,{pre+s for s in selectors})
            if selectors=={''}: marks.append(paid[pre])
        pre+=edge
    for r in ('00','0',''):
        t,_=advance(t,{oldpath+r})
    return t,marks

def both(t,places):
    # D(t) body starts with three head supplies.  000, 00 and 0 are the
    # successive redexes in the body of lambda a.
    for r in ('000','00','0'):
        for p in places:
            t,_=advance(t,{p+r})
    return t

def check(n):
    src=decorate(y(n)); ax,_=act(src,n)
    assert bare(ax)==dest(n+1)
    bx=both(src,[arg])
    assert bare(bx)==y(n+1)
    lo,_=act(bx,n+1)
    hi=both(ax,[old+arg,guest])
    assert bare(hi)==dest(n+2) and lo==hi
    assert bare(both(ax,[old+arg]))!=dest(n+2)
    print('square',n,'whole ordered endpoints equal, omission test retained')
    return src,ax,bx,hi

def paths(w):
    for piece in w:
        if isinstance(piece,int):yield ('',piece)
        else:
            for a,x in paths(piece[1]): yield (piece[0]+a,x)

def inspect():
    source,ax,bx,hi=check(0)
    au=sub(ax,old); bu=both(source,[arg])
    # Inner left binder at the first P start, then the actual P site after
    # two H layers.  Its alpha word contains both eight-letter routes.
    place0=arg+'001'+edge*m+'0'
    wordA=sub(au,place0)[0]; wordB=sub(bu,place0)[0]
    num=sub(source,arg+'0010')[0][-1]
    def has(v,r):
        if not r:return num in v
        return any(has(q[1],r[1:]) for q in v if isinstance(q,tuple) and q[0]==r[0])
    pats=['ARRRRRAA','ARRARRAA']
    for w in product(pats,repeat=m): assert has(wordA,''.join(w))
    print('alpha max route',max(len(a) for a,x in paths(wordA)),
          'beta max route',max(len(a) for a,x in paths(wordB)))
    # D root is a lambda.  The closed subterm Z Z P has a lambda reduct
    # after two supplies, so neither it nor D(P)'s body is a zero eligible
    # for omission.  The exact square keeps the binder a in every endpoint.
    print('all 4 length-16 patterns PASS, D is lambda-headed, square PASS')

if __name__=='__main__': inspect()
