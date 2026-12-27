"""Finite shell probes. Opaque closed programs #U,#W,#s,#t0.
Reduce only named positions, rejecting capture. No test of the installer."""
from functools import reduce,cache

def ap(*args):
    return reduce(lambda f,x:('@',f,x),args)

def lam(ns,t):
    for x in reversed(ns):t=('L',x,t)
    return t

@cache
def fv(t):
    if isinstance(t,str):return frozenset() if t.startswith('#') else frozenset([t])
    k,m,n=t
    return fv(n)-{m} if k=='L' else fv(m)|fv(n)

def sub(t,x,w):
    if x not in fv(t):return t
    if isinstance(t,str):return w
    k,m,n=t
    if k=='L':
        assert m not in fv(w)
        return lam(m,sub(n,x,w))
    return ap(sub(m,x,w),sub(n,x,w))

def fire(t,p=''):
    k,u,v=t
    if not p:
        assert k=='@' and u[0]=='L'
        return sub(u[2],u[1],v)
    if p[0]=='l':
        assert k=='@'
        return ap(fire(u,p[1:]),v)
    assert p[0]==('b' if k=='L' else 'r')
    return k,u,fire(v,p[1:])

def hs(t,n):
    for _ in range(n):
        q=t
        p=''
        while q[1][0]!='L':
            assert q[0]=='@'
            q=q[1]
            p+='l'
        t=fire(t,p)
    return t

I=lam('i','i')
d=lam('x',ap('x','x'))
omega=ap(d,d)
c=ap(I,I)
def suc(u):return ap('#s',u)
def dec(u):return ap(I,u)
s=suc('m')
child=ap('f','f','g',s)
tail=ap('g','f','g',s)
f=lam('fgmyz',ap('f','f','g','m',ap('a',ap('#U','m')),ap(child,'y',tail,'z')))
g=lam('fgm',ap(child,ap('a',ap('#W','m')),tail,ap('g','f','g','m')))
def V(key,y):
    pair=lam('h',ap('h',key,y))
    return lam('a',ap(f,f,g,'#t0',ap('a',pair),ap(g,f,g,'#t0')))
A=lam('kut',ap(omega,c,V(c,ap('k','k',suc('u'),'t')),dec('u')))
def state(u,t):return ap(A,A,u,t)
u=lam('q',ap(I,'q'))
tag=dec(u)
z=state(u,tag)
assert not fv(z)
# Work under the two copies of the driver's three binders before either supply.
changed=fire(fire(z,'lllbbbllr'),'llrbbbllr')
assert not fv(changed)
for source in (z,changed):
    early=hs(source,2)
    late=hs(source,3)
    assert early[2]==late[2]==tag
    assert early[1][0]=='L' and late[1][1][1]==omega
    for i in range(3):
        q=hs(source,i)
        assert hs(q[1],2-i)[0]=='L'
        # Reduce the arbitrary tag below its own binder, then at the root.
        q=fire(fire(q,'rrb'),'r')
        assert q[2]==lam('q','q')
        assert hs(q,3-i)==hs(ap(source[1],q[2]),3)
assert hs(z,3)==ap(omega,c,V(c,state(suc(u),tag)),dec(u))
print('PASS: identical last operands at mixed stops, six pending cases including binder work')
# Logical boundary only. Two distinct nonfixed printed candidates would allow
# the same output for two different level-one inputs.
for extras in [1,2]:
    F={0:0,**{j:0 for j in range(1,extras+1)}}
    collisions=[(i,j) for i in F for j in F if i!=j and F[i]==F[j]]
    assert all(F[i]==i or i in range(1,extras+1) for i,j in collisions)
    assert any(F[i]!=i and F[j]!=j for i,j in collisions)==(extras==2)
    print(extras,'exceptional input(s), ordered nonfixed collisions',
          [(i,j) for i,j in collisions if F[i]!=i and F[j]!=j])
