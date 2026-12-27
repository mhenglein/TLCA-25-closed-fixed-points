"""Direct checks of the discarded sibling and the guarded call in adaptive.md.
Atoms are de Bruijn indices or free strings. 0-based addresses, under binders too.
No third party dependencies. No search conclusion from a passing finite loop.
"""
from functools import reduce

def ap(*terms):
    return reduce(lambda f,x: (f,x),terms)
def lam(term,n=1):
    for _ in range(n):term=(term,)
    return term

def shift(t,k,c=0):
    if isinstance(t,tuple):
        return tuple(shift(a,k,c+(len(t)==1)) for a in t)
    return t+k if type(t)==int and t>=c else t

def subst(t,b,c=0):
    if isinstance(t,tuple):
        return tuple(subst(a,b,c+(len(t)==1)) for a in t)
    if type(t)!=int:return t
    if t==c:return shift(b,c)
    return t-(t>c)

def beta(t,p=()):
    if not p:
        f,x=t
        body,=f
        return subst(body,x)
    i=p[0]
    return t[:i]+(beta(t[i],p[1:]),)+t[i+1:]
def head(t):
    p=()
    while len(t[0])==2:
        t=t[0];p+=(0,)
    return p
def run(t,n):
    for _ in range(n):t=beta(t,head(t))
    return t

def view(t,a):
    if a<0:return None
    if not isinstance(t,tuple):return t
    return tuple(view(x,a-1) for x in t)
def commonwin(left,right,a):
    # Exists a deterministic local policy winning on both, given
    # identical history up to this point?
    if view(left,a)!=view(right,a):
        return 'z' in repr(left) and 'z' in repr(right)
    if not isinstance(left,tuple):return left==right=='z'
    return any(commonwin(x,y,a) for x,y in zip(left,right))

I=lam(0)
O=lam(ap(0,0))
omega=ap(O,O)
L=lam(ap(lam(ap(3,3,1,2)),1),3)
def block(t,n):
    for _ in range(n):t=ap(omega,t)
    return t

for a in range(25):
    X=block('z',a+1)
    Y=block(omega,a+1)
    E=ap(L,L,X,Y)
    F=run(E,3)
    assert F==ap(lam(ap(L,L,Y,X)),X)
    H=run(beta(F),3)
    assert H==ap(lam(ap(L,L,X,Y)),Y)
    assert view(F,a+1)==view(H,a+1) and not commonwin(F,H,a)
    for t in (F,H):
        obs=view(t,a+2)
        v=obs[1]
        for _ in range(a+1):v=v[1]
        r=t[0][0]
        u=r[1] if v=='z' else r[0][1]
        for _ in range(a+1):u=u[1]
        assert u=='z'
print('PASS | 25 sibling pairs, exact beta paths, local maxima 1, global maxima 2')

def guard(t,c=0):
    if type(t)!=tuple:return t
    if len(t)==1:return lam(guard(t[0],c+1))
    return ap(c,guard(t[0],c),guard(t[1],c))
def expose(t,under):
    if type(t)!=tuple:return t
    if len(t)==1:return lam(expose(t[0],under[0]))
    assert t[0][0]==I
    t=beta(t,(0,))
    return tuple(expose(u,v) for u,v in zip(t,under))
def protect(t):
    q=lam(guard(t))
    assert expose(beta(ap(q,I)),t)==t
    return q
def push(t,k):
    return ap(t,*([I]*k))
def redexes(t,p=()):
    if type(t)==tuple:
        if len(t)==2 and type(t[0])==tuple and len(t[0])==1:yield p
        for i,b in enumerate(t):yield from redexes(b,p+(i,))

for a in range(9):
    k=a+1
    J=push(I,k)
    T=I
    for _ in range(k):T=ap(J,T)
    cloak=push(lam(omega,k),k)
    Q=protect(cloak)
    S=protect(T)
    D=lam(ap(4,I),k+7)
    C=lam(push(ap(push(ap(k+4,I),k+1),S),4),k+5)
    def W(x):return push(ap(x,C),k+1)
    def K(t,x):return ap(push(ap(x,D),k+1),Q,t)
    def inner(t,x):return ap(K(t,x),ap(push(ap(x,x),k),W(x)))
    def P(t):return lam(inner(shift(t,k+2),k+1),k+2)
    def R(u,t,v):return ap(push(ap(P(u),P(t)),k),v)
    b=P('z')
    E=R('old','z','spent')
    assert list(redexes(E))==[(0,)*(k+1)]
    assert beta(E,(0,)*(k+1))==ap(push(lam(inner('old',b),k+1),k),'spent')
    f,call=run(E,k+2)
    assert f==K('old',b) and call==R('z','z',W(b))
    assert run(f,2*k+9)==ap(Q,I)
    assert run(call[1],3*k+14)==ap(S,I)
    U=R('z','z',T)
    for m in range(12):
        assert view(U,a)==view(T,a)
        U=ap(cloak,U)
print('PASS | 9 guarded calls, exact successor, discarded supplies, 108 prefix comparisons')
