"""Finite mechanical controls for the ordinary argument. No beta oracle."""
from functools import lru_cache as memo

def ap(*ts):
    h,*args=ts
    for v in args: h=('a',h,v)
    return h

def ab(*xs):
    *names,z=xs
    for n in reversed(names): z=('l',close(z,n,0))
    return z

@memo(None)
def close(z,n,d):
    if type(z) is str: return d if z==n else z
    if type(z) is int: return z
    if z[0]=='l': return ('l',close(z[1],n,d+1))
    return ap(close(z[1],n,d),close(z[2],n,d))

@memo(None)
def shift(z,k,d):
    if type(z) is str or k==0: return z
    if type(z) is int: return z+k if z>=d else z
    if z[0]=='l': return ('l',shift(z[1],k,d+1))
    return ap(shift(z[1],k,d),shift(z[2],k,d))

@memo(None)
def subst(z,v,d):
    if type(z) is str: return z
    if type(z) is int: return shift(v,d,0) if z==d else z-(z>d)
    if z[0]=='l': return ('l',subst(z[1],v,d+1))
    return ap(subst(z[1],v,d),subst(z[2],v,d))

def app(z): return type(z) is tuple and z[0]=='a'
def lam(z): return type(z) is tuple and z[0]=='l'

@memo(None)
def wh(z):
    if not app(z): return None
    h,t=z[1:]
    if lam(h): return subst(h[1],t,0)
    y=wh(h)
    return ap(y,t) if y is not None else None

@memo(None)
def normal(z):
    if lam(z): return normal(z[1])
    if app(z): return not lam(z[1]) and normal(z[1]) and normal(z[2])
    return True

@memo(None)
def free(z):
    if lam(z): return free(z[1])
    if app(z): return free(z[1])|free(z[2])
    return frozenset([z]) if type(z) is str else frozenset()

def head(z,n):
    for _ in range(n):
        z=wh(z)
        assert z is not None
    return z

def until(z,t,limit=120):
    for n in range(limit+1):
        if z==t: return n
        z=wh(z)
        if z is None: break
    raise AssertionError('target not reached in bound')

def num(n):
    m='w'
    for _ in range(n): m=ap('b',m)
    return ab('b','w',m)
def suc(t): return ab('b','w',ap('b',ap(t,'b','w')))
I=ab('y','y')
K=ab('x','y','x')
U=ab('r',ap('r','r'))
Omega=ap(U,U)
zero=num(0)
assert wh(ap(ab('x','y',ap('x','y')),'y'))==ab('w',ap('y','w'))
assert wh(ap(ab('x','y',ap('x','y')),I))==ab('w',ap(I,'w'))

def E(e,t): return ap(t,I,I,e,e,I,N(t))
def D(e,t): return ap(t,I,I,e,e,I,I)
def f(e):
    m=ap('f','f','g')
    return ab('f','g','t','y','z',ap(m,'t',ap('a',E(e,'t')),
          ap(m,suc('t'),'y',ap('g','f','g',suc('t')),'z')))
def g(e):
    return ab('f','g','t',ap('f','f','g',suc('t'),ap('a',D(e,'t')),
          ap('g','f','g',suc('t')),ap('g','f','g','t')))
def T(e,i):
    F,G=f(e),g(e)
    return ab('r','u','a',ap(i,F,F,G,zero,ap('a',ap('r','r','u')),
                                      ap(i,G,F,G,zero)))
def tail(t): return ap(G,F,G,t)
def stage(t,p,v): return ap(F,F,G,t,p,v)
def L(x): return ab('a',stage(zero,ap('a',x),tail(zero)))
def Lg(x): return ab('a',ap(I,F,F,G,zero,ap('a',x),ap(I,G,F,G,zero)))
def H(p): return ab('a',stage(zero,ap(p,'a'),tail(zero)))
def W(x): return ap(TT,x)
def P(x): return ap(C,C,x)
def X(x): return H(P(x))
def bindbody(z): return subst(z[1],'a',0)

def verify():
    global V,F,G,TT,C
    V=ab('e','i','v',ap('i',T('e','i'),T('e','i'),'v'))
    F,G=f(V),g(V)
    T0=T(V,I)
    TT=ap(T0,T0)
    C=ab('s','t','v',ap('v',H(ap('s','s','t'))))
    R=ab('r','u',L(ap('r','r','u')))
    B=ab('r',L(ap('r','r')))
    assert normal(V) and normal(F) and normal(G) and normal(N('t'))
    assert free(V)==free(TT)==free(C)==free(R)==free(B)==set()
    assert free(F)==free(G)=={'a'}
    assert free(E(V,'t'))==free(D(V,'t'))=={'t'}
    assert normal(E(V,'t')) and normal(D(V,'t'))
    def erase_two(z):
        if lam(z): return ('l',erase_two(z[1]))
        left,rest=z[1:]
        return ap(wh(left),wh(rest))
    assert erase_two(T0)==R
    assert head(ap(B,B),1)==L(ap(B,B))
    assert head(ap(B,Omega),1)==L(ap(Omega,Omega))
    assert head(ap(TT,Omega),2)==Lg(W(Omega))
    for j in ('x',I,K,Omega,ap(Omega,I),ap(I,K)):
        assert head(W(j),2)==Lg(W(j))
        assert erase_two(Lg(W(j)))==L(W(j))
        assert head(P(j),2)==ab('v',ap('v',X(j)))
        path=[head(ap(P(j),'a'),n) for n in range(4)]
        assert all(app(z) and z[2]=='a' and app(z[1]) and z[1][2]==j for z in path[:2])
        assert lam(path[2][1]) and path[2][2]=='a'
        assert path[3]==ap('a',X(j))
        assert ab('a',stage(zero,path[3],tail(zero)))==L(X(j))
    nends=0
    mx=0
    s=zero
    for k in range(6):
        for t in (num(k),s,ap(I,s)):
            for out,q in ((E(V,t),N(t)),(D(V,t),I)):
                n=until(out,W(q))
                mx=max(mx,n)
                nends+=1
                assert head(out,n+2)==Lg(W(q))
                for i in range(n+2):
                    y=head(out,i)
                    assert app(y) and y[2]==q
                    # Test the immediate operator at a fresh argument.
                    until(ap(y[1],'pending'),Lg(W('pending')))
            pay=ap(P('test'),'a')
            r='pending'
            for guard in (0,1):
                h=ap(I,F,F,G,t,pay,r) if guard else stage(t,pay,r)
                for i in range(4+guard):
                    y=head(h,i)
                    assert app(y) and y[2]==r and app(y[1]) and y[1][2]==pay
                y=head(h,4+guard)
                assert lam(y[1]) and y[2]==r
                assert head(h,5+guard)==stage(t,ap('a',E(V,t)),ap(stage(suc(t),pay,tail(suc(t))),r))
                ghead=ap(I,G,F,G,t) if guard else tail(t)
                for i in range(3+guard):
                    y=head(ghead,i)
                    assert app(y) and y[2]==t and lam(head(y[1],2+guard-i))
                assert head(ghead,3+guard)==ap(stage(suc(t),ap('a',D(V,t)),tail(suc(t))),tail(t))
        s=suc(s)
    print('PASS. Normal guarded generators, two contractions T -> R, 6 label values,',nends,'raw prints, max prefix',mx,'and 36 front/tail pairs.')
for N in (lambda t:t, lambda t:ap(t,I,I,K,ap(t,I,I,I,t),I)):
    verify()
