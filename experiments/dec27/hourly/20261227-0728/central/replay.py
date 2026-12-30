"""Finite two-sorted tests on the small BB template. Marks are bound indices."""
import sys
sys.setrecursionlimit(4500)
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'20261227-0423'/'delay'))
import variant3 as c
from payments import P,I,app,bind,head,at,positions
from walk_words import redexes
from functools import lru_cache as memo

def tag(n,u):return ('tag',n,u)
def box(n,live,rs,u):return ('box',n,live,rs,u)
def isbox(t):return isinstance(t,tuple) and len(t)==5
def istag(t):return isinstance(t,tuple) and len(t)==3
def unwrap(t):
    while isbox(t) or istag(t):t=t[-1]
    return t
def atM(t,s):
    for p in s:t=unwrap(t)[int(p)]
    return t
@memo(None)
def erase(t):
    u=unwrap(t)
    return tuple(map(erase,u)) if isinstance(u,tuple) else u
@memo(None)
def shift(t,a,b,d=0,h=0):
    if not (a or b):return t
    def mark(i):return i+b if i>=h else i
    if isbox(t):
        _,j,l,rs,u=t
        return box(j,l,tuple(map(mark,rs)),shift(u,a,b,d,h+1))
    if istag(t):return tag(mark(t[1]),shift(t[-1],a,b,d,h))
    if isinstance(t,tuple):return tuple(shift(x,a,b,d+(len(t)==1),h) for x in t)
    return t+a if t>=d else t
@memo(None)
def supply(t,arg,d=0,h=0):
    if isbox(t):return box(*t[1:4],supply(t[-1],arg,d,h+1))
    if istag(t):return tag(t[1],supply(t[-1],arg,d,h))
    if isinstance(t,tuple):return tuple(supply(x,arg,d+(len(t)==1),h) for x in t)
    if t==d:return shift(arg,d,h)
    return t-(t>d)
def hit(f,x):
    if istag(f):return tag(f[1],hit(f[-1],tag(f[1],x)))
    if isbox(f):return box(f[1],False,f[3],hit(f[-1],shift(x,0,1)))
    assert len(f)==1
    return supply(f[0],x)
def ports(t):
    if istag(t):return (t[1],)+ports(t[-1])
    if isbox(t):return tuple(i-1 for i in ports(t[-1]) if i)
    return ()
def insert(t,i):
    if isbox(t) or istag(t):return (*t[:-1],insert(t[-1],i))
    f,a=t
    assert len(erase(f))==1
    return box(i,True,ports(f),(tag(0,shift(f,0,1)),shift(a,0,1)))
def markAt(t,p,i):
    if not p:return insert(t,i)
    if isbox(t) or istag(t):return (*t[:-1],markAt(t[-1],p,i))
    return tuple(markAt(x,p[1:],i) if j==int(p[0]) else x for j,x in enumerate(t))
def step(t,ps):
    assert ps<=set(redexes(erase(t)))
    def fire(t,p):
        if not any(z.startswith(p) for z in ps):return t
        if isbox(t) or istag(t):return (*t[:-1],fire(t[-1],p))
        xs=tuple(fire(x,p+str(i)) for i,x in enumerate(t))
        return hit(*xs) if p in ps else xs
    r=fire(t,'')
    assert erase(r)==c.deposit.round_at(erase(t),ps)
    return r
def chains(t,p='',env=()):
    if isbox(t):
        _,i,l,rs,u=t
        assert all(0<=z<len(env) and env[z][0]<i for z in rs)
        prior=max((env[z][2] for z in rs if '1' in p[len(env[z][1]):]),key=len,default=())
        w=prior+((i,p),) if l else ()
        yield w
        yield from chains(u,p,((i,p,w),)+env)
    elif istag(t):
        assert 0<=t[1]<len(env)
        yield from chains(t[-1],p,env)
    elif isinstance(t,tuple):
        for j,x in enumerate(t):yield from chains(x,p+str(j),env)
def best(t):return max(chains(t),key=len,default=())
def starts(t,places,num):
    for n in range(num):
        ps=[loc+c.edge*n for loc in places]
        for k,r in enumerate(c.opening):
            if k==0:
                for p in ps:
                    assert erase(atM(t,p))==P
                    t=markAt(t,p,n+1)
            t=step(t,{p+s for p in ps for s in r})
        assert len(best(t))==n+1
    return t
def duplicate(t):
    for p in ['00','0','']: t=step(t,{p})
    return t
def Bstep(t,paths):
    for p in ['000','00','0']:t=step(t,{q+p for q in paths})
    return t
def square(n):
    x=c.y(0)
    old=c.old+c.arg;guest=c.guest
    top=duplicate(starts(x,[c.arg+'001'],2))
    bot=x
    for _ in range(n):
        bot=Bstep(bot,[c.arg])
        top=Bstep(top,[old,guest])
    pre=[p+'001'+2*n*c.edge for p in (old,guest)]
    bot=starts(duplicate(bot),pre,2)
    assert top==bot and erase(top)==c.dest(n+1)
    both=[z for z in chains(top) if len(z)==2]
    assert both==[((1,p),(2,p+c.edge)) for p in sorted(pre)]
    assert len(best(atM(top,c.old)))==2 and len(best(atM(top,c.guest)))==2
    print('two boxes, two copies, extra supplies',3*n,'decorated square and two disjoint physical chains PASS')
def adversary():
    f=box(2,True,(),I)
    g=box(3,True,(0,),I)
    v=box(1,True,(),(f,g))
    assert len(best(v))==2
    w=step(v,{''})
    assert w==box(1,True,(),box(2,False,(),box(3,True,(1,),I))) and len(best(w))==1
    # Failing to lift invents a reference to a different box.
    b=box(2,True,(),(I,0))
    src=box(1,True,(),((b,),g))
    out=step(src,{''})
    assert len(best(out))==2
    assert out==box(1,True,(),box(2,True,(),(I,box(3,True,(1,),I))))
    bad=box(1,True,(),box(2,True,(),(I,g)))
    assert best(out)[0][0]==1 and best(bad)[0][0]==2 and erase(bad)==erase(out)
    print('crossing breaks live box, missing lift reassigns actual predecessor despite identical erasure PASS')
    a=insert((I,I),1)
    s=(bind('x',('x','x')),a)
    l=step(s,{'','1'})
    r=step(step(s,{''}),{'0','1'})
    assert l==r and len(best(l))==1
    r=step(l,{''})
    assert r[2]==False and len(best(r))==1
    print('simultaneous copy square, identical event numbers do not add, left region broken PASS')
if __name__=='__main__':
    adversary()
    t=starts(P,[''],2)
    assert best(t)==tuple((a+1,c.edge*a) for a in range(2))
    print('two consecutive BB openings after guards and discards, old roots',best(t))
    for n in (0,1,2):square(n)
