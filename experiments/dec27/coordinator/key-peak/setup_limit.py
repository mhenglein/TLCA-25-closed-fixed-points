"""Finite named-term check. M,D are opaque closed normal children of B.
All tested substitutions are capture-free as checked before descending."""
from functools import reduce

def ap(*args):
    return reduce(lambda f,x: ('@',f,x),args)

def lam(names,t):
    for x in reversed(names):
        t = ('L', x, t)
    return t

def fv(t):
    if isinstance(t,str):
        return set() if t in ('M','D') else {t}
    k,x,y=t
    return fv(y)-{x} if k=='L' else fv(x)|fv(y)

def subst(t,z,u):
    if z not in fv(t): return t
    if isinstance(t,str): return u
    k,x,y=t
    if k=='L':
        assert x not in fv(u)
        return lam(x,subst(y,z,u))
    return ap(subst(x,z,u),subst(y,z,u))

def redexes(t):
    if isinstance(t,str): return
    k,x,y=t
    if k=='L':
        for p in redexes(y): yield 'b'+p
    else:
        if isinstance(x,tuple) and x[0]=='L': yield ''
        for p in redexes(x): yield 'l'+p
        for p in redexes(y): yield 'r'+p

def slot(t,p):
    for i in p: t=t[1 if i=='l' else 2]
    return t

def fire(t,p):
    k,x,y=t
    if not p:
        assert k=='@' and x[0]=='L'
        return subst(x[2],x[1],y)
    if p[0]=='l': return ap(fire(x,p[1:]),y)
    return k,x,fire(y,p[1:])

def nf(t):
    for _ in range(24):
        paths=list(redexes(t))
        if not paths: return t
        t=fire(t,paths[0])
    raise AssertionError('normalization control bound')

def alpha(t,ctx=''):
    if isinstance(t,str): return ctx.index(t) if t in ctx else t
    k,x,y=t
    if k=='L': return k,alpha(y,x+ctx)
    return k,alpha(x,ctx),alpha(y,ctx)

I=lam('z','z')
for B,E in [(I,I),(lam('x',ap('x','M','x','D',I,ap('x','x'))),lam('pqrst',I))]:
    assert nf(ap(B,E))==I and B==nf(B) and E==nf(E)
    for side in ['L','R']:
        low=lam('r',ap('v','r','r',B) if side=='L' else ap('v',B,'r','r'))
        high=lam('r',ap('v','r',ap('r',E,low,B)))
        t=lam('v',ap(high,B))
        target=lam('v',ap('v',B,ap('v',B,B,B)))
        w2=lam('ab',ap(B,'a'))
        w3=lam('abc',ap(B,'b'))
        forced=B==I
        bills=[]
        for i in range(4 if forced else 9):
            paths=list(redexes(t))
            assert not fv(t) and paths
            if forced: assert paths==[['b'],['brll'],['brl'],['br']][i]
            p=paths[0]
            _,op,arg=slot(t,p)
            if forced or i in [0,8]:
                wit=w2 if i==0 else w3
                assert all(alpha(nf(subst(u,'v',wit)))==alpha(B) for u in (op,arg))
                bills.append(p)
            else:
                u=arg if i==1 else op
                assert not fv(u) and u==nf(u) and alpha(u)!=alpha(B)
            t=fire(t,p)
        assert t==target==nf(target) and not fv(target)
        print('I,I forced' if forced else 'retained B shape, protected route',side,'paid',len(bills),bills)
