"""Finite two-region check. Use the actual finite guarded payment spine.
The printed guest is already supplied in the toy exterior; no self-enumeration.
"""
import sys
from pathlib import Path
src=Path(__file__).resolve().parents[4] / 'resolution'
sys.path.insert(0,str(src))
from payments import P,I,B,M,D,KEY,app,bind,head,at,positions,redexes,field,round_at
from heights import OMEGA,pair
from walk_words import kind
from padded_minimum import decorate, advance, bare
import padded_minimum as lab
cache={}
slow=lab.charge
def bill(w):
    if id(w) not in cache:cache[id(w)]=(w,slow(w))
    old,n=cache[id(w)]
    assert old is w
    return n
lab.charge=bill
m=2
def layer(z):return field(0,z)
def H(z):
    for _ in range(m): z=layer(z)
    return z
Z=bind('z d',app('z','z',H('d')))
def C(t):return app(Z,Z,t)
W=bind('w d',layer(app('w','w','d')))
def Q(z,d):
    stock=bind('a',app('a',pair(KEY,'old'),pair(KEY,layer(app(W,W,'guest')))))
    from heights import fill
    stock=fill(fill(stock,'old',z),'guest',d)
    return app(OMEGA,KEY,stock,P)
R=bind('r d f',Q(app('r','r','d',I),'d'))
def seed(n):
    v=P
    for _ in range(n):v=H(v)
    return v
def y(n):return app(R,R,C(seed(n)),I)
def dest(n):return Q(y(n),C(seed(n)))
def place(t,x):
    [s]=[s for s,z in positions(t) if z==x]
    return s
old=place(Q('a1','a2'),'a1')
guest=place(Q('a1','a2'),'a2')
edge=place(layer('a1'),'a1')
arg='01'
def sub(t,p):
    for i in p:t=t[1][int(i)]
    return t
def count(t):return sum(1 for _ in positions(t))
def steps():
    t=P;out=[]
    for i in range(1,11):
        a=head(t)
        marks={a}
        if i==7:
            marks.update(a+'0'+s for s,z in positions(at(t,a+'0')) if kind(z)=='a' and z[0]==I)
        t=round_at(t,marks)
        out.append(marks)
    assert t==layer(P)
    return out
opening=steps()
def act(t,n,oldpath=''):
    # On a branch after B the H block added around the previous argument
    # adds m old edges. The seed then has the same internal steps.
    marks=[]
    pre=oldpath+arg+'1'+edge*(m*n)
    for i in range(m):
        assert at(bare(t),pre)==P
        for selectors in opening:
            t,paid=advance(t,{pre+s for s in selectors})
            if selectors=={''}:marks.append(paid[pre])
        pre+=edge
    for r in ('00','0',''):
        t,_=advance(t,{oldpath+r})
    return t,marks
def both(t,places):
    for r in ('0',''):
        t,_=advance(t,{p+r for p in places})
    return t
def check(n):
    src=decorate(y(n))
    ax,_=act(src,n)
    assert bare(ax)==dest(n+1)
    bx=both(src,[arg])
    assert bare(bx)==y(n+1)
    lo,_=act(bx,n+1)
    hi=both(ax,[old+arg,guest])
    assert bare(hi)==dest(n+2) and lo==hi
    # Wrong-scope control. One Z script after duplication does not suffice.
    assert bare(both(ax,[old+arg]))!=dest(n+2)
    print("square",n,"whole ordered endpoints equal, omission rejected",flush=True)
def chain(n):
    t=decorate(y(0))
    bills=[]
    for j in range(n):
        t,_=act(t,j)
        assert bare(t)==dest(j+1)
        oldcopy=sub(t,old+arg+'1')
        guestcopy=sub(t,guest+'1')
        assert oldcopy==guestcopy
        charges=[]
        for i in range((j+1)*m):
            u=sub(oldcopy,edge*i)
            charges.append([bill(e[1]) for e in u[0] if isinstance(e,tuple) and e[0]=='R'][-1])
        assert charges[:len(bills)]==bills and all(a<b for a,b in zip(charges,charges[1:]))
        bills=charges
        t=sub(t,old)
        print("block",j+1,"charges shared",charges,"old size",count(bare(t)),
            "whole size",count(dest(j+1)),"old outside C",count(bare(t))-count(C(seed(j+1))),flush=True)
if __name__=='__main__':
    print("m",m,"edges",old,guest,edge,"reference nodes",count(y(0)),flush=True)
    check(0)
    check(1)
    chain(3)
