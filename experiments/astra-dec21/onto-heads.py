"""Finite local syntax checks. No test of the actual self-printing dispatcher.
Use pure Python 3.9+. Lambda terms are named trees, with equality checked after
conversion of bound names to indices. A reduction under any binder uses
capture-avoiding substitution. No eta or evaluation of a supplied tag.
"""
from functools import lru_cache

def A(f,*args):
    for x in args:
        f=('app',f,x)
    return f

def L(*names):
    b=names[-1]
    for v in reversed(names[:-1]):
        b=('lam',v,b)
    return b

def lam(t):
    return not isinstance(t,str) and t[0]=='lam'

@lru_cache(None)
def free(t):
    if isinstance(t,str):
        return frozenset((t,))
    if lam(t):
        return free(t[2])-{t[1]}
    return free(t[1])|free(t[2])

def sub(t,v,x):
    if v not in free(t):
        return t
    if isinstance(t,str):
        return x
    if not lam(t):
        return A(sub(t[1],v,x),sub(t[2],v,x))
    a,b=t[1:]
    if a in free(x):
        new=a+'!'
        while new in free(x) or new in free(b) or new==v:
            new+='!'
        b=sub(b,a,new)
        a=new
    return L(a,sub(b,v,x))

def db(t,env=()):
    if isinstance(t,str):
        return env.index(t) if t in env else t
    if lam(t):
        return ('L',db(t[2],(t[1],)+env))
    return ('A',db(t[1],env),db(t[2],env))

def check(s,t):
    assert db(s)==db(t)

def spine(t):
    args=[]
    while not isinstance(t,str) and not lam(t):
        args.append(t[2])
        t=t[1]
    return t,list(reversed(args))

def wh(t,n=1):
    for _ in range(n):
        f,args=spine(t)
        assert args and lam(f)
        t=A(sub(f[2],f[1],args[0]),*args[1:])
    return t

def redexes(t):
    if isinstance(t,str):
        return 0
    if lam(t):
        return redexes(t[2])
    return int(lam(t[1]))+redexes(t[1])+redexes(t[2])

def star(t):
    if isinstance(t,str):
        return t
    if lam(t):
        return L(t[1],star(t[2]))
    if lam(t[1]):
        return sub(star(t[1][2]),t[1][1],star(t[2]))
    return A(star(t[1]),star(t[2]))

def release(t):
    # Second parallel round. Contract only the redexes made by the first
    # contractions of J, not a new M b redex in an administrative lambda.
    if isinstance(t,str):
        return t
    if lam(t):
        return L(t[1],release(t[2]))
    f,n=t[1:]
    assert lam(f)
    b,body=f[1:]
    assert body[0]=='app' and body[2]==b and b not in free(body[1])
    return sub(A(release(body[1]),b),b,release(n))

def guard(t):
    if isinstance(t,str):
        return t
    if lam(t):
        return L(t[1],guard(t[2]))
    return A('j',guard(t[1]),guard(t[2]))

check(sub(L('a',A('u','a')),'u','a'),L('b',A('a','b')))
I=L('i','i')
K=L('x','y','x')
delta=L('x',A('x','x'))
omega=A(delta,delta)
def pair(x,y):
    return L('s',A('s',x,y))
def alpha(x):
    return pair(L('f','n','n'),x)
def nxt(t):
    return L('h',A(t,'h',I))
def raw(t,side):
    # Closed normal test continuation in place of the real compiler.
    return A(t,I,side,t,pair(t,side))
u=L('h',A('h',I))
f=L('r','g','t','y','z',A('r','r','g','t',A('a',raw('t',I)),
    A('r','r','g',nxt('t'),'y',A('g','r','g',nxt('t')),'z')))
g=L('r','g','t',A('r','r','g',nxt('t'),A('a',raw('t',K)),
    A('g','r','g',nxt('t')),A('g','r','g','t')))
def G(u):
    return A(g,f,g,u)
def H(u,m,t):
    return A(f,f,g,u,A('a',m),t)
def B(u,m):
    return H(u,m,G(u))
def shell(x):
    return A(omega,L('a',B(u,alpha(x))))
F=L('x',shell('x'))
J=L('a','b',A('a','b'))
R=L('s','q',A('q',J,'s'))
Q=L('j',guard(F))
def S(t):
    v=L('v','p','f',A('f',A('v','v',t,R,Q)))
    return A(v,v,t,R,Q)
d=50
Is=[I]*(d+1)
call=A('v',*Is,'v','e','t')
N=L(*['w'+str(i) for i in range(d+1)],'v','e','t',
    A('e',delta,delta,L('a',A('e',f,f,g,u,A('a',alpha(call)),A('e',g,f,g,u)))))
def X(t):
    return A(N,*Is,N,I,t)
assert free(F)==free(N)==free(Q)==frozenset()
assert all(redexes(t)==0 for t in (N,f,g,Q,R))
print("normal generators and normal X driver, capture test passed")
for label,t in [('I',I),('K',K),('Omega',omega),('applied',A(K,omega,I)),('underBinder',L('m',A(I,'m')))]:
    a=S(t)
    p=wh(a,6)
    assert lam(p[1])
    check(p[2],a)
    q=release(star(p[1]))
    check(q,F)
    check(wh(A(q,a)),shell(a))
    sp=[]
    cur=a
    visits={}
    for i in range(25):
        key=db(cur)
        if key in visits:
            break
        visits[key]=i
        sp.append(len(spine(cur)[1]))
        cur=wh(cur)
    else:
        raise AssertionError("no stutter reached")
    assert max(sp)<=4
    x=X(t)
    for i in range(d):
        assert len(spine(x)[1])>=5
        assert redexes(x)==1+redexes(t)
        x=wh(x)
    x=wh(x,5)
    check(x[1],omega)
    # Select just I f and I g in disjoint subterms of the guarded list.
    a,bdy=x[2][1:]
    hd,operands=spine(bdy)
    check(hd,I)
    assert len(operands)==6
    tail=operands[-1]
    check(spine(tail)[0],I)
    check(A(omega,L(a,wh(A(hd,*operands[:-1],wh(tail))))),shell(X(t)))
    print(label,"S stop arities",sp,"cycle index",visits[key],"X dummies and exact shells passed")
for j in range(7):
    m=alpha(omega)
    check(wh(B(u,m),5),H(u,raw(u,I),A(B(nxt(u),m),G(u))))
    check(wh(G(u),3),A(B(nxt(u),raw(u,K)),G(u)))
    check(star(u),L('h',A('h',*([I]*(j+1)))))
    u=nxt(u)
print("7 literal levels, both list expansions and single-round spine normalization passed")
