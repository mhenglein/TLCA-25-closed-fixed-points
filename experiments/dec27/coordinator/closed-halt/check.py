"""Small independent de Bruijn controls for the half characterization.
List exterior is literal with finite print controls. No unbounded search."""
from functools import cache,reduce
import sys
sys.setrecursionlimit(4000)
nodes=[]
@cache
def mk(tag,*subs):
    nodes.append((tag,)+subs)
    return len(nodes)-1
def v(n):return mk('v',n)
def l(t):return mk('L',t)
def a(t,*u):return reduce(lambda f,x:mk('@',f,x),u,t)
@cache
def close(t,name,d=0):
    k,*s=nodes[t]
    if k=='v':return v(d) if s[0]==name else t
    return mk(k,*(close(x,name,d+(k=='L')) for x in s))
def bind(ns,t):
    for n in ns.split()[::-1]:t=l(close(t,n))
    return t
@cache
def lift(t,j,d=0):
    k,*s=nodes[t]
    if k=='v':
        c=s[0]
        return v(c+j) if type(c)==int and c>=d else t
    return mk(k,*(lift(x,j,d+(k=='L')) for x in s))
@cache
def plug(t,b,d=0):
    k,*s=nodes[t]
    if k=='v':
        i=s[0]
        if i==d:return lift(b,d)
        return v(i-1) if type(i)==int and i>d else t
    return mk(k,*(plug(x,b,d+(k=='L')) for x in s))
def red(t):
    k,*s=nodes[t]
    return k=='@' and nodes[s[0]][0]=='L'
def node(t,p):
    for j in p:t=nodes[t][int(j)+1]
    return t
def occurs(t,m,p=''):
    if t==m:yield p
    if nodes[t][0]!='v':
        for j,u in enumerate(nodes[t][1:]):
            yield from occurs(u,m,p+str(j))
def selects(t,test,p=''):
    k,*s=nodes[t]
    if test(t):yield p
    if k!='v':
        for j,u in enumerate(s):yield from selects(u,test,p+str(j))
def step(t,paths):
    if not paths:return t
    k,*s=nodes[t]
    assert k!='v' and all(not p or int(p[0])<len(s) for p in paths)
    subs=[step(u,{p[1:] for p in paths if p and p[0]==str(j)}) for j,u in enumerate(s)]
    if '' not in paths:return mk(k,*subs)
    assert red(t)
    f,x=subs
    return plug(nodes[f][1],x)
def head(t,path=''):
    u=node(t,path)
    while not red(u):
        assert nodes[u][0]=='@'
        u=nodes[u][1]
        path+='0'
    return path
@cache
def measure(t):
    k,*s=nodes[t]
    if k=='v':
        assert type(s[0])==int and s[0]>=0
        return 1,3+s[0],s[0]+1
    m=[measure(u) for u in s]
    return 1+sum(e[0] for e in m),2+sum(e[1] for e in m),max(0,max(e[2] for e in m)-(k=='L'))

I=l(v(0))
delta=l(a(v(0),v(0)))
omega=a(delta,delta)

def times(x,n,y):
    for _ in range(n):y=a(x,y)
    return y
def normal(t):
    return not any(True for _ in selects(t,red))



def hs(x,num):
    for _ in range(num):
        x=step(x,{head(x)})
    return x
def dec(u):
    k,*s=nodes[u]
    if k=='v':return u
    if k=='L':return l(dec(s[0]))
    return a(v('j'),dec(s[0]),dec(s[1]))


# Finite data in place of compiled programs. All free names here are
# string tags, all binder indices integers.
def pair(z,y):return bind('h',a(v('h'),z,y))
def listing(payload):
    f,b,k,x,u,g=map(v,'fbkxug')
    succ=bind('e c',a(v('c'),k))
    ff=bind('f b k x u',a(f,f,b,k,a(g,k),a(f,f,b,succ,x,a(b,f,b,succ),u)))
    bb=bind('f b k',a(f,f,b,succ,a(g,a(k,k)),a(b,f,b,succ),a(b,f,b,k)))
    return bind('g',a(ff,ff,bb,I,a(g,payload),a(bb,ff,bb,I)))
def guard(t):
    k,*s=nodes[t]
    if k=='v':return a(v('s'),v('s')) if t==v('hole') else t
    if k=='L':return l(guard(s[0]))
    return a(v('j'),guard(s[0]),guard(s[1]))

def fill(t,name,rhs):
    return plug(close(t,name),rhs)

M=bind('i l d',v('d'))
K=bind('c',a(v('c'),I,delta))
V=lambda t:listing(pair(K,t))
D=bind('j r s t u',a(v('j'),delta,delta,guard(K),guard(V(v('hole')))))
def L(q,m=M,d=D,i=I):
    x=v('rho')
    return bind('rho',a(x,m,q,d,i,a(x,x)))
rho=v('rho')
B=L(rho)
P=a(B,B)
F=lambda t:a(omega,K,V(t),P)
assert normal(B)
assert not list(occurs(B,v('hole')))
def unfold(u,y):
    # ten head supplies through the outer waiter's last two arguments,
    # then all ready I restorations. Do not unfold the old operand.
    h=hs(u,10)
    ps={p for p in selects(h,red) if node(h,p+'0')==I}
    w=step(h,ps)
    assert w==F(y)
    return w
unfold(P,P)
assert unfold(a(L(rho,d=v('Dalt'),i=v('Ialt')),B),P)==F(P)
def toB(t):
    # Reduce the supplied data redex in the second slot under rho.
    f=node(t,'0')
    h=next(occurs(f,a(I,v(0))))
    return step(t,{'0'+h})

# Exact converse with a free data head. Its two copies differ from
# both the closed output and the ordinary machine.
q=a(v('d'),rho)
Y=a(v('d'),B)
U=a(L(q),B)
assert toB(fill(U,'d',I))==P
VY=unfold(U,a(Y,Y))
assert len(list(occurs(VY,v('d'))))==2
assert not list(occurs(F(P),v('d')))
assert not list(occurs(VY,v('rho')))
# The old argument can be followed under free exterior work. Use
# syntactic paths to count all copies of the head d in these terms.
X=v('x')
G=bind('w',pair(v('w'),I))
R=a(v('d'),v('d'),a(G,X))
def interface(t):
    f,p=nodes[t][1:]
    return f,p
for count in range(4):
    T=hs(a(G,X),count) if count<=1 else pair(X,I)
    R=a(v('d'),v('d'),T)
    fir,sec=interface(R)
    assert fir==a(v('d'),v('d')) and sec!=fir
    for p in [a(Y,Y),R]:
        raw=V(p)
        k=0
        for _ in range(count):
            raw=l(hs(nodes[raw][1],5))
            k+=5
        assert len(list(occurs(raw,v('d'))))==2
        assert len(list(occurs(raw,p)))==1
    print('fronts',count,'inner head supplies',k,'unique original data wrapper in both controls')
print('B normal, P unfolds, left D and I ignored, mixed converse and actual arity controls pass')
