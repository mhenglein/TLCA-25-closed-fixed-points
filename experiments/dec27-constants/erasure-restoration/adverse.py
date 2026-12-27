"""Finite named-term controls. All open names stay fresh at each step."""
from functools import reduce
from itertools import product

def ap(*args):
    return reduce(lambda f,x:('@',f,x),args)

def lam(ns,t):
    for x in reversed(ns):
        t=('L',x,t)
    return t

def fv(t):
    if isinstance(t,str):return {t}
    k,m,n=t
    return fv(n)-{m} if k=='L' else fv(m)|fv(n)

def sub(t,name,w):
    if name not in fv(t):return t
    if isinstance(t,str):return w
    k,m,n=t
    if k=='L':
        assert m not in fv(w)
        return lam(m,sub(n,name,w))
    return ap(sub(m,name,w),sub(n,name,w))

def step(t,path=''):
    k,u,v=t
    if not path:
        assert k=='@' and u[0]=='L'
        return sub(u[2],u[1],v)
    if path[0]=='l':
        assert k=='@'
        return ap(step(u,path[1:]),v)
    assert path[0]==('b' if k=='L' else 'r')
    return k,u,step(v,path[1:])

def normal(t):
    if isinstance(t,str):return True
    k,u,v=t
    return normal(v) and (k=='L' or (u[0]!='L' and normal(u)))

I=lam('v','v')
delta=lam('v',ap('v','v'))
omega=ap(delta,delta)
def K(t):return lam('r',t)

# The closed zero J has a nontrivial internal step J -> omega.
# Two slots get the very same J, one gets copied before it is opened.
J=ap(I,omega)
def row(a,c):
    return lam('bq',ap(lam('f',ap('q',ap('f','b'),ap('f',ap('q','b')),ap(K(c),'b'))),K(a)))
u,v=row('a','c'),row(J,J)
assert fv(u)=={'a','c'} and not fv(v)
v=step(v,'bbrb')
for path in ['bb','bbllr','bblr','bbr']:
    u=step(u,path)
    v=step(v,path)
assert u==lam('bq',ap('q','a','a','c'))
assert v==lam('bq',ap('q',omega,omega,J))
assert sub(sub(u,'a',omega),'c',J)==v
print('PASS duplicate equal payloads, different internal histories, erasure below two binders')

# K cannot itself be marked as a zero. Also a nonzero payload can
# witness even a fixed constant input without the open property.
assert step(ap(K('a'),'b'))=='a' and normal(ap('f','b'))
H=lam('sr',ap('s','s'))
U=ap(H,H)
assert step(U)==K(U)
def B(f):return lam('b',ap(f,I,'b'))
bad=step(B(K(U)),'bl')
bad=step(bad,'bl')
bad=step(bad,'b')
assert bad==K(U) or bad==lam('b',U)
opened=step(B(K('a')),'bl')
assert opened==lam('b',ap('a','b')) and normal(opened)
print('PASS arbitrary payload shortcut refuted even with a fixed constant input')

# Check the algebraic identity as transformations with ordered composition.
D=list(product(range(3),repeat=3))
def mul(f,g):return tuple(f[t] for t in g)
def powers(x,n):
    t=x
    for _ in range(n-1): t=mul(t,x)
    return t
ids={x for x in D if mul(x,x)==x}
for n in [3,4,5,6,9,16,31]:
    sol=set()
    for x,y in product(D,repeat=2):
        left=mul(powers(x,n),powers(y,n-2))
        right=mul(powers(x,n),powers(y,n))
        if (left,right)==(x,y):sol.add((x,y))
    assert sol=={(x,x) for x in ids}
print('PASS 27 transformations, seven exponents,',len(ids),'diagonal solutions per exponent')
