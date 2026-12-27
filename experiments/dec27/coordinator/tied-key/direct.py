"""Direct beta and size controls for ladder.md. No imports from the project.
The key gate has its real P packet at zero. At later levels it emits I.
The data list has I on both channels. This does not realize the full oracle.
A guarded reference inside K remains an atom during the diagonal construction.
"""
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
def pair(x,y):return bind('hh',a(v('hh'),x,y))

def printer(c,old):
    f,g,t,y,z,r=map(v,'fgtyzr')
    val=a(a(r,r),a(r,r))
    ini=I if c is None else bind('r',pair(val,val))
    nextT=l(I)
    u=I if c is None else a(t,c)
    nt=a(f,f,g,nextT,y,a(g,f,g,nextT))
    front=bind('f g t y z',a(f,f,g,t,a(v('bb'),u),a(nt,z)))
    back=bind('f g t',a(f,f,g,nextT,a(v('bb'),I),a(g,f,g,nextT),a(g,f,g,t)))
    return bind('bb',a(front,front,back,ini,a(v('bb'),old),a(back,front,back,ini)))

@cache
def guard(t):
    k,*s=nodes[t]
    if k=='v':return a(v('s'),v('s')) if t==v('hole') else t
    if k=='L':return l(guard(s[0]))
    return a(v('j'),guard(s[0]),guard(s[1]))

def half():
    k=printer(v('self'),I)
    d=bind('j r s t u',a(v('j'),delta,delta,guard(k),guard(printer(None,pair(k,v('hole'))))))
    x=v('x')
    return bind('x',a(x,bind('i ell dd',v('dd')),x,d,I,a(x,x)))

C=bind('self',half())
b=step(a(C,C),{''})
P=a(b,b)
K=printer(C,I)
def key(x):return printer(C,pair(P,x))
def F(c,x):return a(omega,c,printer(None,pair(c,x)),P)
def G(x):return F(key(x),x)
H=bind('outer',G(v('outer')))
for t in C,b,P,K,G(P),H:assert measure(t)[2]==0
assert list(selects(P,red))==['']
assert not list(selects(C,red))
t=P
left=[]
def take(paths):
    global t
    left.append(paths)
    t=step(t,paths)
for _ in range(10):take({head(t)})
take(set(selects(t,lambda u:red(u) and nodes[u][1]==I)))
assert t==F(K,P)
print('opening',len(left),measure(P),'guarded body correct, closed and normal halves')
def multiple(t,sites,sub):
    for p in sites:assert red(node(t,p+sub))
    return {p+sub for p in sites}

marks=list(occurs(t,K))
assert len(marks)==2
for _ in range(5):take(multiple(t,marks,head(node(t,marks[0]),'0')))
for p in marks:assert node(t,p+'0011')==a(nodes[node(t,p+'0011')][1],C)
take(multiple(t,marks,'0011'))
unary=a(C,C)
more={p+'0011'+s for p in marks for s in occurs(node(t,p+'0011'),unary)}
assert len(more)==8
take(more)
N=t
t=G(P)
other=list(occurs(t,key(P)))
assert len(other)==2
right=[]
for _ in range(3):
    move=multiple(t,other,head(node(t,other[0]),'01'))
    right.append(move)
    t=step(t,move)
assert t==N
assert step(F(K,P),left[11])!=N
print('two-key opposed join',len(left),len(right),measure(N))
where=list(occurs(G(v('slot')),v('slot')))
assert len(where)==3
def compact(n,v=P):
    for _ in range(n):v=a(H,v)
    return v

def follow(t,seq):
    cost=len(seq)+1
    for moves in seq:
        cost+=measure(t)[0]
        t=step(t,moves)
        size,bits,d=measure(t)
        assert not d
        cost+=bits
    return t,cost
def check(n):
    A=compact(n)
    B=G(A)
    scope=[p+'1'*(n-1) for p in where]
    dl=[{''}]+[{p+s for p in scope for s in paths} for paths in left]
    dr=[set(scope)]+[{p+s for p in scope for s in paths} for paths in right]
    E,cost=follow(A,dl)
    E2,cost2=follow(B,dr)
    assert E2==E==G(compact(n-1,N))
    assert follow(B,dr[:-1])[0]!=E
    if n<=5:
        term=P
        for _ in range(n):term=G(term)
        assert step(A,{'1'*j for j in range(n)})==term
        p,=occurs(key(v('slot')),v('slot'))
        assert step(key(A),{p+'1'*j for j in range(n)})==key(term)
    return cost+cost2+1+measure(A)[1]+measure(B)[1]
words={n:check(n) for n in (1,2,3,4,5,8,13,16,24,32,55,89,144)}
print('full bit lengths',words)
slope=words[2]-words[1]
assert slope>0 and all(bits==words[1]+(n-1)*slope for n,bits in words.items())
print('PASS | checks',len(words),'step',slope,'intercept',words[1]-slope)
