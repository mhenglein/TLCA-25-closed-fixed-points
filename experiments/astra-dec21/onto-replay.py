# Independent named-term beta reducer (no reuse of onto-heads.py). Checks onto.md §2 list
# expansions, §3 X unfolding/arity and §2 S(t) guarded unfolding/arity with an abstract F.
import itertools, sys
sys.setrecursionlimit(100000)
C=itertools.count()
def V(n): return ('v',n)
def L(n,b): return ('l',n,b)
def A(*xs):
    t=xs[0]
    for x in xs[1:]: t=('a',t,x)
    return t
def fv(t):
    if t[0]=='v': return {t[1]}
    if t[0]=='l': return fv(t[2])-{t[1]}
    return fv(t[1])|fv(t[2])
def subst(t,x,s):
    if t[0]=='v': return s if t[1]==x else t
    if t[0]=='a': return ('a',subst(t[1],x,s),subst(t[2],x,s))
    n,b=t[1],t[2]
    if n==x: return t
    if n in fv(s):
        m=n+'_'+str(next(C)); b=subst(b,n,V(m)); n=m
    return ('l',n,subst(b,x,s))
def aeq(s,t,env1=(),env2=()):
    if s[0]!=t[0]: return False
    if s[0]=='v':
        i=next((k for k,n in enumerate(env1) if n==s[1]),None)
        j=next((k for k,n in enumerate(env2) if n==t[1]),None)
        return (i==j) and (i is not None or s[1]==t[1])
    if s[0]=='l': return aeq(s[2],t[2],(s[1],)+env1,(t[1],)+env2)
    return aeq(s[1],t[1],env1,env2) and aeq(s[2],t[2],env1,env2)
def head_step(t):
    # weak head: leftmost-outermost along the spine, not under lambda
    sp=[];h=t
    while h[0]=='a': sp.append(h[2]); h=h[1]
    if h[0]=='l' and sp:
        arg=sp.pop(); r=subst(h[2],h[1],arg)
        while sp: r=('a',r,sp.pop())
        return r
    return None
def arity(t):
    n=0
    while t[0]=='a': n+=1; t=t[1]
    return n
def par(t,pred):
    # complete development of the redexes selected by pred (decided on the original term)
    if t[0]=='v': return t
    if t[0]=='l': return ('l',t[1],par(t[2],pred))
    if t[1][0]=='l' and pred(t):
        return subst(par(t[1][2],pred),t[1][1],par(t[2],pred))
    return ('a',par(t[1],pred),par(t[2],pred))
I=L('u',V('u')); delta=L('u',A(V('u'),V('u'))); Om=A(delta,delta)
def church(n):
    b=V('x')
    for _ in range(n): b=A(V('f'),b)
    return L('f',L('x',b))
def pair(a,b): return L('s',A(V('s'),a,b))
def Nj(j): return L('h',A(V('h'),*([I]*(j+1))))
def s_(t): return L('h',A(t,V('h'),I))
def u(j):
    t=Nj(0)
    for _ in range(j): t=s_(t)
    return t
E=lambda t:A(V('E'),t); D=lambda t:A(V('D'),t)
f=L('r',L('g',L('t',L('y',L('z',A(A(V('r'),V('r'),V('g'),V('t'),A(V('a'),E(V('t')))),
   A(A(V('r'),V('r'),V('g'),s_(V('t')),V('y'),A(V('g'),V('r'),V('g'),s_(V('t')))),V('z'))))))))
g=L('r',L('g',L('t',A(A(V('r'),V('r'),V('g'),s_(V('t')),A(V('a'),D(V('t'))),A(V('g'),V('r'),V('g'),s_(V('t')))),
   A(V('g'),V('r'),V('g'),V('t'))))))
def G(j): return A(g,f,g,u(j))
def H(j,M,T): return A(f,f,g,u(j),A(V('a'),M),T)
def B(j,M): return H(j,M,G(j))
res=[]
# (1) list expansions
for j in range(7):
    M,T=V('M'),V('T')
    t=H(j,M,T); k=0
    for k in range(1,6): t=head_step(t)
    ok1=aeq(t,H(j,E(u(j)),A(B(j+1,M),T)))
    t=G(j)
    for k in range(3): t=head_step(t)
    ok2=aeq(t,A(B(j+1,D(u(j))),G(j)))
    res.append(('list',j,ok1,ok2))
# abstract F for S and X: F[x] = Omega (L[alpha x]) with L[M]=\a.B_0(M)
def alpha(x): return pair(church(0),x)
def Lst(M): return L('a',B(0,M))
def Fsh(x): return A(Om,Lst(alpha(x)))
Fterm=L('x',Fsh(V('x')))
# (3) X unfolding, d small for full equality and d=50 for arity
def Xcheck(d,tag):
    ws=['w%d'%i for i in range(1,d+2)]
    body=A(A(V('e'),delta,delta),
           L('a',A(V('e'),f,f,g,u(0),A(V('a'),pair(church(0),A(V('v'),*([I]*(d+1)),V('v'),V('e'),V('t')))),
                 A(V('e'),g,f,g,u(0)))))
    N=body
    for n in reversed(ws+['v','e','t']): N=L(n,N)
    assert not fv(N)-{'E','D'}, fv(N)
    X=A(N,*([I]*(d+1)),N,I,tag)
    t=X; ar=[]; steps=0
    while True:
        ar.append(arity(t))
        n=head_step(t);
        if n is None or steps>d+4: break
        t=n; steps+=1
        if t[0]=='a' and aeq(t[1],A(I,delta,delta)): break
    pre=ar[:d]  # arities before d binders consumed
    # now t = (I delta delta)(\a. I f f g u0 (...)(I g f g u0)) ; one head step on I delta, then delta delta
    t=('a',head_step(t[1]) if False else A(delta,delta),t[2]) if aeq(t[1],A(I,delta,delta)) else t
    isI=lambda r: aeq(r[1],I) and (aeq(r[2],f) or aeq(r[2],g))
    t2=par(t,isI)
    return min(pre), aeq(t2,Fsh(X)), steps
for tag in [I, Om, V('q') if False else L('q',A(Om,V('q'))), A(I,I)]:
    res.append(('X d=3',)+Xcheck(3,tag))
res.append(('X d=50 arity-min-before-d',Xcheck(50,I)[0]))
# (2/4) S(t) with guard of the abstract F
Jp=L('a',L('b',A(V('a'),V('b'))))
def guard(t,j):
    if t[0]=='v': return t
    if t[0]=='l': return ('l',t[1],guard(t[2],j))
    return A(j,guard(t[1],j),guard(t[2],j))
Qp=L('j',guard(Fterm,V('j')))
Rp=L('s',L('q',A(V('q'),Jp,V('s'))))
def Vt(t): return L('v',L('p',L('f',A(V('f'),A(V('v'),V('v'),t,Rp,Qp)))))
def St(t): return A(Vt(t),Vt(t),t,Rp,Qp)
for tag in [I, Om, L('q',A(Om,V('q')))]:
    t=St(tag); ars=[arity(t)]; rounds=0
    for _ in range(6):
        t=head_step(t); rounds+=1; ars.append(arity(t))
    # t = (guarded F) S(t): now two selective rounds then the binder
    isJ=lambda r: aeq(r[1],Jp)
    t=par(t,isJ); rounds+=1
    isB=lambda r: r[1][0]=='l' and r[1][2][0]=='a' and r[1][2][2]==V(r[1][1]) and r[1][1] not in fv(r[1][2][1])
    t=par(t,isB); rounds+=1
    t=head_step(t); rounds+=1
    res.append(('S',rounds,max(ars),aeq(t,Fsh(St(tag)))))
for r in res: print(r)
print('ALL PASS' if all(all(x is True or not isinstance(x,bool) for x in r) for r in res) else 'SOME FAIL')
