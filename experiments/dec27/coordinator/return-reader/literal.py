"""Finite shell replay with opaque operator symbols #U, #W, #Dec and closed #K.
Actual beta steps only up to the named delivery interfaces."""
from functools import reduce, cache

def ap(*args):
    return reduce(lambda f,x: ('@',f,x),args)

def lam(ns,t):
    for x in reversed(ns):
        t=('L',x,t)
    return t

@cache
def free(t):
    if isinstance(t,str): return frozenset() if t.startswith('#') else frozenset({t})
    k,u,v=t
    return free(v)-{u} if k=='L' else free(u)|free(v)

@cache
def sub(t,name,w):
    if name not in free(t): return t
    if isinstance(t,str): return w
    k,u,v=t
    if k=='L':
        assert u not in free(w)
        return lam(u,sub(v,name,w))
    return ap(sub(u,name,w),sub(v,name,w))

def head(t):
    k,u,v=t
    assert k=='@'
    if u[0]=='L': return sub(u[2],u[1],v)
    return ap(head(u),v)

def steps(t,n):
    for _ in range(n): t=head(t)
    return t

def box(t): return lam('ij',t)
pi=lam('xy','x')
sig=lam('xy','y')
E=lam('fg',ap('f',pi,pi,ap('g',pi,pi)))
t0=lam('d',ap('d',E,lam('xy',ap('x',pi,pi))))
def succ(t):
    return lam('d',ap('d',E,lam('ec',ap('c',pi,pi,box(ap(t,sig))))))
d=lam('x',ap('x','x'))
omega=ap(d,d)
K='#K'
def pair(x,y): return lam('h',ap('h',x,y))
def wrap(x): return ap('a',x)
st=succ('t')
child=ap('f','f','g',st)
back=ap('g','f','g',st)
f=lam('fgtyz',ap('f','f','g','t',wrap(ap('#U','t')),ap(child,'y',back,'z')))
g=lam('fgt',ap(child,wrap(ap('#W','t')),back,ap('g','f','g','t')))
def G(t): return ap(g,f,g,t)
def stage(t,x,z): return ap(f,f,g,t,wrap(x),z)
def J(t,x): return stage(t,x,G(t))
def V(x): return lam('a',J(t0,pair(K,x)))
A=lam('kt',ap(omega,K,V(ap('k','k',st)),ap('#Dec','t')))
assert not free(A)
def Z(t): return ap(A,A,t)
t=t0
for n in range(6):
    first=head(Z(t))
    assert first[1][0]=='L' and first[1][2][1][1][1]==omega
    w=head(first)
    assert w==ap(omega,K,V(Z(succ(t))),ap('#Dec',t)) and not free(w)
    assert w!=ap(omega,K,V(Z(t)),ap('#Dec',t))
    if n: assert w!=ap(omega,K,V(Z(succ(t))),ap('#Dec',t0))
    t=succ(t)
print('six literal unrolls PASS, wrong child and wrong decoder index rejected')

l=pair(K,Z(t0))
r=pair(K,Z(succ(t0)))
# Under the opened list binder, expand only the final tail on l.
left=ap(J(t0,l)[1],steps(G(t0),3))
right=steps(J(t0,r),5)
def common(x,y): return stage(t0,x,ap(J(succ(t0),y),G(t0)))
assert left==common(l,ap('#W',t0))
assert right==common(ap('#U',t0),r)
# Plug exactly the two supplied delivery equations, never evaluate a Z.
assert sub(left[2][1][1][2][2],'dummy',l)==ap('#W',t0)
def deliver(t,addr,raw,out):
    if not addr:
        assert t==raw
        return out
    k,u,v=t
    assert k=='@'
    if addr[0]=='l': return ap(deliver(u,addr[1:],raw,out),v)
    return ap(u,deliver(v,addr[1:],raw,out))
def back_print(x): return deliver(left,'rllrr',ap('#W',t0),x)
def front_print(x): return deliver(right,'lrr',ap('#U',t0),x)
assert back_print(r)==front_print(l)==common(l,r)
assert back_print(l)!=front_print(r)
print('three back, five front PASS under delivery interface, reversed delivery fails literal match')

def M(n): return 2**(n*n)
N=35
for s in (0,1,7):
    n,m=s+1,N+1
    while m:
        assert N<=n+m
        n,m=n+1,m-1
    assert n==s+N+2 and M(N)<=M(n)
    print('switch at',s,'first possible submitted step at',n)
assert M(N)>2*(M(1)+2)
for n in range(12):
    assert (all(i<n+1 for i in [0,1]))==(n>=1)
print('reset boundary and expensive switch PASS')
