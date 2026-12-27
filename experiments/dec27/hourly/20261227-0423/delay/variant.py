"""Delayed carrier probes for H27-0423.

The only changed object is the local carrier.  A free marker ``t`` is kept
under an outer lambda, so the carrier itself is not a closed zero.  The
carrier still has the two-head-supply square C_t(s) -> C_t(H(s)).  This
script does not claim that the marker can occur in an approved minimum.  It
tests the residual square and the exact route words on the finite control.
"""
import sys
from pathlib import Path
src=Path(__file__).resolve().parents[4] / 'resolution'
sys.path.insert(0,str(src))
central=Path(__file__).resolve().parents[4] / "dec27" / 'hourly/20261227-0324/central'
sys.path.insert(0,str(central))
from payments import P,I,B,M,D,KEY,app,bind,head,at,positions,redexes,field,round_at
from heights import OMEGA,pair
from walk_words import kind
from padded_minimum import decorate, advance, bare
import deposit
import padded_minimum as lab
from itertools import product

m=2
def layer(z): return field(0,z)
def H(z):
    for _ in range(m): z=layer(z)
    return z

# The marker is free in an inert beta wrapper around H(d).  Every closed
# enclosing term binds it with bind('t',...).  This keeps the two-head shape
# exact: C_t(s)=Z_t Z_t s ->^2 Z_t Z_t H_t(s)=C_t(H_t(s)).
def Ht(z): return app(bind('q',H(z)),'t')
Zt=bind('z d',app('z','z',Ht('d')))
def C(t): return app(Zt,Zt,t)
def seed(n):
    v=P
    for _ in range(n): v=H(v)
    return v

# The old R/Q exterior is unchanged.  y(n) is closed because the marker is
# bound outside the carrier.  Its active C_t(P) occurrence is at path 01.
def place(t,x):
    [s]=[s for s,z in positions(t) if z==x]
    return s
old=place(deposit.Q('a1','a2'),'a1')
guest=place(deposit.Q('a1','a2'),'a2')
edge=place(layer('a1'),'a1')
# The outer marker binder shifts the old carrier path 0.  C_t retains the
# original three-argument shape, so its root in y(n) is 001 and its P child
# is 0011.
arg='001'
def ybody(n): return app(deposit.R,deposit.R,C(seed(n)),I)
def y(n): return bind('t',ybody(n))
def dest(n): return bind('t',deposit.Q(ybody(n),C(seed(n))))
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
        t=round_at(t,marks);out.append(marks)
    assert t==layer(P)
    return out
opening=steps()

def act(t,n,oldpath=''):
    marks=[]
    # Its old seed is at 01 relative to C_t, as in the original carrier.
    pre=oldpath+arg+'1'+edge*(m*n)
    for _ in range(m):
        assert at(bare(t),pre)==P
        for selectors in opening:
            t,paid=advance(t,{pre+s for s in selectors})
            if selectors=={''}: marks.append(paid[pre])
        pre+=edge
    # y(n) has an outer lambda.  The three R supplies lie in its body.
    for r in ('00','0',''):
        t,_=advance(t,{'0'+oldpath+r})
    return t,marks

def both(t,places):
    # At p=C_t root, first redex is p0, then p after contraction.  The
    # inert H_t wrapper is reduced once so the plain endpoint is H(P), just
    # as in the original deposited control.
    for r in ('0',''):
        t,_=advance(t,{p+r for p in places})
    for p in places:
        t,_=advance(t,{p+'1'})
    return t

def check(n):
    src=decorate(y(n)); ax,_=act(src,n)
    assert bare(ax)==dest(n+1)
    bx=both(src,[arg])
    assert bare(bx)==y(n+1)
    lo,_=act(bx,n+1)
    # Q is under the marker lambda in ax, so the two copied slots carry one
    # additional body prefix.  Their C_t roots are the old/guest paths plus
    # the carrier path arg.
    hi=both(ax,['0'+old+arg,'0'+guest])
    assert bare(hi)==dest(n+2) and lo==hi
    return src,ax,bx,hi

def route_paths(w):
    for piece in w:
        if isinstance(piece,int): yield ('',piece)
        else:
            for a,x in route_paths(piece[1]): yield (piece[0]+a,x)

def inspect():
    source,ax,bx,hi=check(0)
    # A C_t carrier is never closed as a subterm because t is free.  Confirm
    # the marker is present beneath both copies at the first square.
    assert any(v=='t' for _,v in positions(bare(source)))
    assert any(v=='t' for _,v in positions(bare(hi)))
    # The original P's four length-16 routes survive exactly as before.
    au=sub(ax,old); bu=both(source,[arg])
    place0=arg+'1'+edge*m+'0'
    wordA=sub(au,place0)[0]; wordB=sub(bu,place0)[0]
    num=sub(source,arg+'010')[0][-1]
    def has(v,r):
        if not r:return v==num
        return any(has(q[1],r[1:]) for q in v if isinstance(q,tuple) and q[0]==r[0])
    pats=['ARRRRRAA','ARRARRAA']
    for w in product(pats,repeat=m): assert has(wordA,''.join(w))
    # The beta reset still has a singleton word at this path, while alpha has
    # the 16-letter route.  This is the positive-cycle carrier before any
    # nonzero-site filtering.
    print('marker present',sum(v=='t' for _,v in positions(bare(source))))
    print('alpha routes',max(len(a) for a,x in route_paths(wordA)),
          'beta routes',max(len(a) for a,x in route_paths(wordB)))
    print('all 4 length-16 patterns PASS, square endpoints PASS')

if __name__=='__main__': inspect()
