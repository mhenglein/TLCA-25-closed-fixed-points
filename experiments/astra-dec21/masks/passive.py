# Bounded checks of the X(t) driver for abstraction-valued templates. de Bruijn terms.
import sys
def shift(t,d,c=0):
    k=t[0]
    if k=='v': return ('v',t[1]+d) if t[1]>=c else t
    if k=='l': return ('l',shift(t[1],d,c+1))
    if k=='a': return ('a',shift(t[1],d,c),shift(t[2],d,c))
    return t
def subst(t,j,s):
    k=t[0]
    if k=='v':
        if t[1]==j: return s
        return ('v',t[1]-1) if t[1]>j else t
    if k=='l': return ('l',subst(t[1],j+1,shift(s,1)))
    if k=='a': return ('a',subst(t[1],j,s),subst(t[2],j,s))
    return t
def fill(t,s,c=0):   # free 'z' -> s (s may mention outer binders via shift)
    k=t[0]
    if k=='f': return shift(s,c)
    if k=='l': return ('l',fill(t[1],s,c+1))
    if k=='a': return ('a',fill(t[1],s,c),fill(t[2],s,c))
    return t
def steps(t):
    if t[0]=='a':
        f,x=t[1],t[2]
        if f[0]=='l': yield subst(f[1],0,x)
        for f2 in steps(f): yield ('a',f2,x)
        for x2 in steps(x): yield ('a',f,x2)
    elif t[0]=='l':
        for b in steps(t[1]): yield ('l',b)
def size(t):
    return 1+(size(t[1]) if t[0]=='l' else size(t[1])+size(t[2]) if t[0]=='a' else 0)
V=lambda i:('v',i); L=lambda b:('l',b)
def A(f,*xs):
    for x in xs: f=('a',f,x)
    return f
Z=('f','z')
I=L(V(0)); K=L(L(V(1))); delta=L(A(V(0),V(0))); Om=A(delta,delta)
e1=L(A(V(0),V(0))); e2=L(A(V(0),A(V(0),V(0))))
KI=L(L(I))            # \b c. I
SND=L(L(V(0)))        # \b c. c
temps={
 'E1 passive  \\a.a I (Om (a z))':     L(A(V(0),I,A(Om,A(V(0),Z)))),
 'E2 eraser   \\a.a I (Om (z (\\bc.I)))': L(A(V(0),I,A(Om,A(Z,KI)))),
 'E3 rootvar  \\a.a I (Om (z a))':     L(A(V(0),I,A(Om,A(Z,V(0))))),
 'E4 rotate   \\a.a I (Om (z (\\bc.c)))': L(A(V(0),I,A(Om,A(Z,SND)))),
}
Amark=K
def X(m,t):
    # D_t = \u p d. m[d A t d]; d is index 0 under the three binders
    D=L(L(L(fill(m, A(V(0),Amark,t,V(0))))))
    return A(D,Amark,t,D)
def reach(t0,depth,cap=40000,maxsize=300):
    seen={t0}; front=[t0]; flag='OK'
    for _ in range(depth):
        nf=[]
        for t in front:
            for u in steps(t):
                if u not in seen and size(u)<=maxsize:
                    seen.add(u); nf.append(u)
        front=nf
        if len(seen)>cap: flag='CAP'; break
    return seen,flag
depth=int(sys.argv[1])
for name,m in temps.items():
    R1,f1=reach(X(m,e1),depth); R2,f2=reach(X(m,e2),depth)
    R3,f3=reach(X(m,A(I,e1)),depth)
    print(name,'| e1 vs e2 common',len(R1&R2),'| e1 vs I e1 (positive control) common',len(R1&R3),'| states',len(R1),len(R2),len(R3),f1,f2,f3)
