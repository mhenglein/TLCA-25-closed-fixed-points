"""Direct tests of erasing-argument sources, exact parallel timings,
and of a charged front in a finite five/three template. Term primitives
from C0's pending.py. No decision procedure for the infinite list."""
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


from itertools import product,combinations

d=l(l(v(0)))
K=a(l(l(d)),I)
def wrap(u):return a(l(lift(u,1)),K)
def hats(t,chosen=None,final=False):
    """Make translated term and source selection with original call addresses."""
    k,*s=nodes[t]
    chosen=set() if chosen is None else set(chosen)
    if k=='v':
        assert not chosen
        return t,set()
    arms=[hats(y,{p[1:] for p in chosen if p and p[0]==str(j)},final)
          for j,y in enumerate(s)]
    u,ps=arms[0];ps={'0'+p for p in ps}
    if k=='L':return l(u),ps
    y,b=arms[1]
    ps|={'100'+p for p in b}
    if '' in chosen:
        assert red(t)
        ps.add('')
    if final or '' in chosen:ps.add('1')
    return a(u,wrap(y)),ps
def check(t,ps):
    target=step(t,ps)
    for final in [False,True]:
        new,sel=hats(t,ps,final)
        for p in sel:
            r=node(new,p)
            assert red(r)
            arg=node(r,'1')
            assert red(arg) and arg in (K,wrap(step(arg,{''})))
        want=target if final else hats(target)[0]
        assert step(new,sel)==want
        if final:
            # A right body containing no guards, two filled copies,
            # another redex outside, and an outer abstraction.
            base=l(a(l(a(v(0),v(0))),a(t,t)))
            orig={'0'}|{'010'+p for p in ps}|{'011'+p for p in ps}
            filled=l(a(l(a(v(0),v(0))),a(new,new)))
            sim={'0'}|{'010'+p for p in sel}|{'011'+p for p in sel}
            assert step(base,orig)==step(filled,sim)
    return (len(ps),len(sel))

@cache
def terms(n,depth):
    if n==1:return tuple(v(i) for i in range(depth))
    result=[l(b) for b in terms(n-1,depth+1)]
    for j in range(1,n-1):
        for f,b in product(terms(j,depth),terms(n-1-j,depth)):
            result.append(a(f,b))
    return tuple(result)

def allsets(ps):
    for i in range(len(ps)+1):
        for sub in combinations(ps,i):yield set(sub)
def grid():
    nr=cnt=both=0
    for j in range(2,10):
        for u in terms(j,0):
            nr+=1
            for ps in allsets(list(selects(u,red))):
                check(u,ps);cnt+=1
                both+=len(ps)>=2
    print('closed terms 2..9',nr,'selections',cnt,'at least two',both)
    u=I
    for j in range(11):
        u=a(l(a(l(a(v(1),v(0))),v(0))),u)
        sel=set(selects(u,red))
        check(u,sel)
    print('deepest nested simultaneous test',len(sel))
def handlers():
    # The actual literal shapes used as operands, with two distinct
    # sample boxes. S with its final I is an intentional negative control.
    pi=l(l(v(1)));si=d
    E=bind('f g',a(v('f'),pi,pi,a(v('g'),pi,pi)))
    S=bind('c t v w',a(v('v'),a(v('c'),v('w'),v('c'),v('t'),v('v'),I)))
    def box(w):return l(l(lift(w,2)))
    def prefix(u):
        n=0
        while nodes[u][0]=='L':n+=1;u=nodes[u][1]
        return n
    assert prefix(S)==4 and normal(S)
    zero=l(l(a(v(1),pi,pi)))
    ts=[zero]
    for _ in range(14):ts.append(l(l(a(v(0),pi,pi,box(ts[-1])))))
    for u in [pi,si,E]+ts:assert prefix(u)==2 and normal(u)
    assert prefix(box(S))==6 and box(S)!=S
    print('handler controls',len(ts)+3,'normal operands with two initial binders, S would pass a broad two-lambda test')
    return S
def guard(u):
    k,*s=nodes[u]
    if k=='v':
        return a(v('r'),v('r'),v('t'),v('d')) if u==v('hole') else u
    if k=='L':return l(guard(s[0]))
    return a(v('d'),guard(s[0]),guard(s[1]))

def lens(g,p,y):
    # Constant sample print controls. Expose one A_0 front. The driver
    # compares the two presentations after changing that front alone.
    f,b,k,x,z=map(v,'fbkxz')
    succ=lambda u:bind('e c',a(v('c'),u))
    wr=lambda u:times(v('v'),g,u)
    ff=bind('f b k x z',a(f,f,b,k,wr(I),a(f,f,b,succ(k),x,a(b,f,b,succ(k)),z)))
    bb=bind('f b k',a(f,f,b,succ(k),wr(I),a(b,f,b,succ(k)),a(b,f,b,k)))
    A=lambda i,x,z:a(ff,ff,bb,i,wr(x),z)
    G=lambda i:a(bb,ff,bb,i)
    return a(omega,bind('v',A(I,p,a(A(succ(I),y,G(succ(I))),G(I)))))
def guarded(g,T):
    body=lens(g,T,v('hole'))
    C=bind('r t d',guard(body))
    assert normal(C) and not measure(C)[-1]
    tag=d
    u=a(C,C,tag,I)
    for order in ['tag','inside','both']:
        r=step(u,{head(u)})
        if order!='tag':
            pos=list(occurs(r,a(C,C)))
            assert len(pos)==1
            r=step(r,{pos[0]})
        r=step(r,{head(r)})
        if order=='both':
            pos=list(occurs(r,a(C,C)))
            assert len(pos)==1
            r=step(r,{pos[0]})
        r=step(r,{head(r)})
        # Remove guards only outside the designated old expression.
        y=u
        for _ in range({'tag':0,'inside':1,'both':2}[order]):
            pos=list(occurs(y,a(C,C)))
            assert len(pos)==1
            y=step(y,{pos[0]})
        pos=list(occurs(r,y))
        # The as-yet-unexpanded remainder can occur in an early-start copy.
        assert len(pos)==1
        sites={p for p in selects(r,red) if not p.startswith(pos[0])}
        assert all(node(r,p+'0')==I for p in sites)
        r=step(r,sites)
        assert r==lens(g,T,y)
        assert len(list(occurs(r,T)))>=1

if __name__=='__main__':
    grid();S=handlers()
    P=a(omega,I)
    T=P
    for j in range(1,10):
        T=a(l(lift(T,1)),S)
        sites={'00'*i for i in range(j)}
        assert step(T,sites)==P
        if j>1:
            for g in [1,2,4,8]:guarded(g,T)
    print('96 guarded front controls with repeated S and three early-work variants')
