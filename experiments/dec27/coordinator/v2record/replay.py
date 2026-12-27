"""Fresh named skeleton. Compressed rigid subtrees K and G(tr(C)).
A selected protected block marks exactly all its guard redexes."""
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from hashlib import sha256
import json
from mass import inputs
from offset import offset
assert __debug__
stats=inputs()
@dataclass(frozen=True)
class Block:
    name:str
    tick:object=None
    guard:object=None
def app(m,*ns):
    for n in ns:m=(m,n)
    return m
def lam(ns,t):
    for n in reversed(ns.split()):t=(n,t,None)
    return t
def box(t):return lam('_ _',t)
def pair(k,x):return lam('h',app('h',k,x))
I=lam('x','x'); M=lam('i l d','d'); delta=lam('x',app('x','x')); om=app(delta,delta)
pi=lam('x y','x'); sg=lam('x y','y')
env0=lam('f g',app('f',pi,pi,app('g',pi,pi)))
t0=pair(env0,lam('x y',app('x',pi,pi)))
succ=pair(env0,lam('e c',app('c',pi,pi,box(app('t',sg)))))
def G(m):
    if isinstance(m,Block) or isinstance(m,str):return m
    if len(m)==3:return lam(m[0],G(m[1]))
    return app('t',pi,box(G(m[0])),box(G(m[1])))
def raw(side):
    ad=lam('f g',app('j','f','g'))
    dd=lam('f x',app('f',pi,pi,box('x')))
    return G(app(lam('j',app(Block(side,'t'),box(app('t',sg)),box(ad),box(dd))),env0))
tail=app('g','f','g',succ)
f=lam('f g t y z',app('f','f','g','t',app('a',raw('U')),app('f','f','g',succ,'y',tail,'z')))
g=lam('f g t',app('f','f','g',succ,app('a',raw('W')),tail,app('g','f','g','t')))
K=Block('K')
def V(k,v):return lam('a',app(f,f,g,t0,app('a',pair(k,v)),app(g,f,g,t0)))
def protect(t):
    if isinstance(t,Block):return Block(t.name,t.tick,'outerJ')
    if t=='?old':return app('s','s')
    if isinstance(t,str):return t
    if len(t)==3:
        assert t[0]!='outerJ'
        return lam(t[0],protect(t[1]))
    return app('outerJ',protect(t[0]),protect(t[1]))
D=lam('outerJ r s t u',app('outerJ',delta,delta,protect(K),protect(V(K,'?old'))))
B=lam('x',app('x',M,'x',D,I,app('x','x')))
P=app(B,B); X=app(B,M,B,D,I,P)
def delay(n):return app(lam(' '.join(['w']*n),K),*([I]*n))
def O(k,z):return app(om,k,V(k,z))
def E(k,z):return app(lam('u',O(k,z)),I,P)
def F(k,z):return app(O(k,z),P)
@cache
def free(t):
    if isinstance(t,str):return frozenset([t])
    if isinstance(t,Block):return frozenset(v for v in (t.tick,t.guard) if isinstance(v,str))
    if len(t)==3:return free(t[1])-{t[0]}
    return free(t[0])|free(t[1])
def sub(t,n,w):
    if n not in free(t):return t
    if isinstance(t,str):return w
    if isinstance(t,Block):
        assert t.guard==n and w==I and t.tick!=n
        return Block(t.name,t.tick,I)
    if len(t)==3:
        # All active substitutions avoid capture with these names. Stop on any collision.
        assert t[0]!=n and t[0] not in free(w)
        return lam(t[0],sub(t[1],n,w))
    return app(sub(t[0],n,w),sub(t[1],n,w))
@cache
def encode(t,e=()):
    # Digest a compact alpha-normal description, not the fully expanded primitive tree.
    if isinstance(t,str):length,b='v'+str(e.index(t)),3+e.index(t)
    elif isinstance(t,Block):
        _,a,h,b,fr=stats[t.name]
        tick=None if t.tick is None else e.index(t.tick)
        if tick is not None:b+=fr['t']*tick
        if t.guard==I:b+=7*a; guard='I'
        elif t.guard is not None:
            guard=e.index(t.guard)
            b+=(5+guard)*a+h
        else:guard=None
        length=repr((t.name,tick,guard))
    elif len(t)==3:
        h,n=encode(t[1],(t[0],)+e)
        length,b='l'+h,2+n
    else:
        h,n=encode(t[0],e);k,m=encode(t[1],e)
        length,b='a'+h+k,2+n+m
    return sha256(length.encode()).hexdigest(),b
def address(t,path):
    for d in path:
        assert isinstance(t,tuple)
        if d=='b':assert len(t)==3;t=t[1]
        else:assert len(t)==2;t=t[int(d)]
    return t
def edit(t,p,v):
    if not p:return v
    x=list(t); j=1 if p[0]=='b' else int(p[0]);x[j]=edit(x[j],p[1:],v)
    return tuple(x)
def guard_marks(t,p=''):
    if isinstance(t,Block):
        assert t.guard==I
        yield p+'*'
    elif isinstance(t,tuple):
        if len(t)==3:yield from guard_marks(t[1],p+'b')
        else:
            if t[0]==I:yield p
            yield from guard_marks(t[0],p+'0')
            yield from guard_marks(t[1],p+'1')
def par(t,marks):
    if not marks:return t
    if isinstance(t,Block):
        assert marks==['*'] and t.guard==I
        return Block(t.name,t.tick)
    assert isinstance(t,tuple)
    def below(d):return [m[1:] for m in marks if m.startswith(d)]
    if len(t)==3:
        assert len(below('b'))==len(marks)
        return lam(t[0],par(t[1],below('b')))
    assert len(below('0'))+len(below('1'))+marks.count('')==len(marks)
    if '' in marks:assert isinstance(t[0],tuple) and len(t[0])==3
    x,y=par(t[0],below('0')),par(t[1],below('1'))
    return sub(x[1],x[0],y) if '' in marks else app(x,y)
def equal(x,y):
    assert not free(x) and not free(y),'closure'
    assert encode(x)==encode(y) and x==y,'incorrect residual'
traces={}
def round_at(label,t,ms,u):
    assert len(ms)==len(set(ms))
    n=sum(stats[address(t,m[:-1]).name][1] if m.endswith('*') else 1 for m in ms)
    z=par(t,ms)
    equal(z,u)
    traces.setdefault(label,[]).append(dict(source=encode(t),marks=ms,count=n,end=encode(z)))
    return z
def reject(name,fn):
    try:fn()
    except (ValueError,AssertionError) as err:print('REJECT',name,str(err));return
    raise RuntimeError(name)
old='01b011b1'
inner='00b1b011b1'
d=delay(20);c=delay(40)
x=E(d,P); target=F(d,E(K,X))
assert address(x,inner)==address(x,'1')==P
reject('terminal instead of old',lambda:equal(par(x,['0','1']),F(d,X)))
reject('one bad direction',lambda:par(x,['0',inner+'1']))
# An explicit check under Raw's internal j in the v2 half.
loc='b001bbbbb1b0101010101bbbbb0111011bbb00'
assert address(B,loc)=='outerJ'
captured=edit(B,loc,'j')
assert not free(captured) and encode(B)[1]-encode(captured)[1]==13
reject('capture at internal j',lambda:equal(captured,B))
args=[I,app(M,M),B,D,I,P]
s0=app(M,M,M,D,*args)
s1=app(lam('l d','d'),M,D,*args)
s2=app(lam('d','d'),D,*args)
s3=app(D,*args)
s4=app(sub(D[1],D[0],I),*args[1:])
s5=app(lam('s t u',O(K,app('s','s'))),B,D,I,P)
s6=app(lam('t u',O(K,P)),D,I,P)
s7=E(K,X)
moves=[['0'*n] for n in (8,7,6,5)]+[['0000',*guard_marks(address(s4,'00000'),'00000')],['000'],['00','000bb1b011b1']]
rest=[(['0000'],s0)]+list(zip(moves,[s1,s2,s3,s4,s5,s6,s7],strict=True))
def suffix(label,z,key):
    for ms,s in rest:
        z=round_at(label,z,[old+m for m in ms],F(key,s))
    return z
left=round_at('A0',x,['0',inner],F(d,X))
equal(suffix('A0',left,d),target)
# B0 is the restriction to the unique old hole of the initial right arm.
right=F(c,x)
for r in range(20):
    n=20-r
    out=[t+'0'*(19+n) for t in ('001','01b011b01')]
    ins=[t+'0'*(n-1) for t in ('00b01','00b1b011b01')]+([inner] if not r else [])
    end=E(delay(n-1),X)
    right=round_at('right',right,out+[old+t for t in ins],F(delay(19+n),end))
    round_at('B0',E(delay(n),P if not r else X),ins,end)
equal(right,target)
# Tile at the common start: each key pair loses one supply and old P opens once.
corner=round_at('first-right-residual',left,['001'+'0'*19,'01b011b01'+'0'*19],F(delay(19),X))
equal(round_at('first-left-residual',E(delay(19),X),['0'],corner),corner)
# The remaining right marks touch the two exterior keys only, never the old input.
for n in range(19,0,-1):
    for k in (X,s0,s1,s2,s3,s4,s5,s6,s7):
        equal(par(F(delay(n),k),['001'+'0'*(n-1),'01b011b01'+'0'*(n-1)]),F(delay(n-1),k))
u=E(K,X)
projected=suffix('A1',round_at('A1',u,['0'],F(K,X)),K)
equal(projected,F(K,u))
assert address(projected,old)==u
# Off-key record. The z z hole lies under a and h but references the outer z.
R=lam('z',F(om,app('z','z')))
b=app(R,R)
off=F(om,b)
assert address(R,'b'+old+'1')=='z'
bad=edit(R,'b'+old+'1','h')
assert not free(bad) and encode(R)[1]==encode(bad)[1]+2
reject('shift z to h',lambda:equal(par(app(bad,R),['']),off))
equal(round_at('off',b,[''],off),F(om,b))
def price(key,source,end,A,Q,cost):
    p,q=len(A),len(Q)
    n=p+q+2+sum(encode(t)[1] for t in [key,source,end])+sum(row['source'][1] for row in A+Q)
    assert n>97
    gap=offset()
    print('p,q',p,q,'bits',n,'offset',gap,'threshold constant',gap-1+2*p+q+1)
    print('key,source,end bits',[encode(t)[1] for t in (key,source,end)])
    if cost is not None:
        assert cost<=n
        print('REJECT key meets at',cost)
    else:print('APPROVE by disjoint root shapes')
    return n
# Only a direct upper bound is needed for rejection.
for n in range(40,0,-1):equal(par(delay(n),['0'*(n-1)]),delay(n-1))
n9=price(c,x,target,traces['A0'],traces['right'],40)
n1=price(om,b,off,traces['off'],[],None)
for label,rows in traces.items():print(label,[r['count'] for r in rows],rows[-1]['end'])
Path(__file__).with_name('traces.json').write_text(json.dumps(traces,indent=2,sort_keys=True)+'\n')
