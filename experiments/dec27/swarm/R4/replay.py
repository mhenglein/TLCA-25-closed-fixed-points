"""One fixed control. No search. Use python3.12 without -O."""
from dataclasses import dataclass, replace
from itertools import count
from hashlib import sha256
import json
from pathlib import Path
assert __debug__
@dataclass(frozen=True)
class L:
    name:str
    body:object
    origin:str=''
@dataclass(frozen=True)
class A:
    l:object
    r:object
def app(m,*ns):
    for n in ns: m=A(m,n)
    return m
def lam(names,m):
    for n in reversed(names.split()): m=L(n,m)
    return m

# Each binder in a running tree gets its own fresh name. Copying an argument
# freshens only the binders it owns. References to its surroundings stay free.
serial=count()
def fresh(t,e=None):
    if e is None:e={}
    if isinstance(t,str):return e.get(t,t)
    if isinstance(t,L):
        z='@'+str(next(serial))
        return L(z,fresh(t.body,e|{t.name:z}),t.origin)
    return A(fresh(t.l,e),fresh(t.r,e))
def code(t,e=()):
    if isinstance(t,str): return str(e.index(t))+'.'  # throws for a free variable
    if isinstance(t,L): return 'L'+code(t.body,(t.name,)+e)
    return 'A'+code(t.l,e)+code(t.r,e)
def digest(t):return sha256(code(t).encode()).hexdigest()
def at(t,p):
    for d in p: t=getattr(t,{'b':'body','L':'l','R':'r'}[d])
    return t
def change(t,p,x):
    if not p:return x
    attr={'b':'body','L':'l','R':'r'}[p[0]]
    return replace(t,**{attr:change(getattr(t,attr),p[1:],x)})
def subst(t,v,w,path=''):
    if isinstance(t,str):
        if t!=v:return t
        u=fresh(w)
        if isinstance(u,L) and u.origin=='supply':
            u=replace(u,origin='supply/'+path)
        return u
    if isinstance(t,L):
        assert t.name!=v
        return replace(t,body=subst(t.body,v,w,path+'b'))
    return A(subst(t.l,v,w,path+'L'),subst(t.r,v,w,path+'R'))
def par(t,marks):
    # All marks address the input. Nested marks develop before an enclosing root.
    if not marks:return t
    def below(d):return [p[1:] for p in marks if p.startswith(d)]
    if isinstance(t,L):
        assert len(below('b'))==len(marks)
        return replace(t,body=par(t.body,below('b')))
    assert isinstance(t,A)
    assert len(below('L'))+len(below('R'))+marks.count('')==len(marks)
    if '' in marks:assert isinstance(t.l,L), 'new redex'
    f=par(t.l,below('L')); arg=par(t.r,below('R'))
    return subst(f.body,f.name,arg) if '' in marks else A(f,arg)
traces={}
def step(t,arm,marks):
    assert len(marks)==len(set(marks))
    u=par(t,marks)
    traces.setdefault(arm,[]).append(dict(src=digest(t),marks=marks,dst=digest(u)))
    return u

# Literal finite list stand-in. The guarded filler I has no applications.
I=L('i','i'); pi=lam('x y','x'); sigma=lam('x y','y')
delta=L('x',A('x','x')); om=A(delta,delta)
K=L('z',A('z',A(I,I)))
E=lam('f g',app('f',pi,pi,app('g',pi,pi)))
def pair(c,v):return L('h',app('h',c,v))
zero=pair(E,lam('e c',app('e',pi,pi)))
succ=pair(E,lam('e c',app('c',pi,pi,lam('w v',A('t',sigma)))))
tail=app('g','f','g',succ)
f=lam('f g t y z',app('f','f','g','t',A('a',I),app('f','f','g',succ,'y',tail,'z')))
g=lam('f g t',app('f','f','g',succ,A('a',I),tail,app('g','f','g','t')))
def V(k,x):return L('a',app(f,f,g,zero,A('a',pair(k,x)),app(g,f,g,zero)))
def guard(t):
    if isinstance(t,str):return t
    if isinstance(t,L):return L(t.name,guard(t.body))
    return app('j',guard(t.l),guard(t.r))
def delay(n,t):
    for i in range(n):t=L('unused'+str(i),t)
    return app(t,*([I]*n))
def decoder(n):
    k=delay(n,guard(K))
    def fill(t):
        if t=='key':return k
        if t=='old':return A('s','s')
        if isinstance(t,str):return t
        if isinstance(t,L):return L(t.name,fill(t.body))
        return A(fill(t.l),fill(t.r))
    return lam('j r s t u',app('j',delta,delta,k,fill(guard(V('key','old')))))
M=lam('i l d','d')
D=decoder(0)
B=L('x',app('x',M,'x',D,I,A('x','x')))
P=A(B,B)
def candidate(n):return app(M,M,M,decoder(n),I,A(M,M),B,D,I,P)
def field(k,v):return app(om,k,V(k,v),P)
p,q=8,18
c,d=delay(36,K),delay(18,K)
x,Y=candidate(q),candidate(0)
target=field(d,Y)
start=field(c,x)
raw={'K':K,'B':B,'P':P,'D':D,'D18':decoder(q),'x':x,'c':c,'d':d,'Y':Y,'Fcx':start,'T':target}
def identmarks(t,pos=''):
    if isinstance(t,L): yield from identmarks(t.body,pos+'b')
    if isinstance(t,A):
        if isinstance(t.l,L) and t.l.body==t.l.name:yield pos
        yield from identmarks(t.l,pos+'L')
        yield from identmarks(t.r,pos+'R')
def check(v,b):
    if not v:raise ValueError(b)
def reject(name,fn):
    try:fn()
    except (ValueError,AssertionError) as err: print('REJECT',name,str(err));return
    raise RuntimeError('accepted '+name)
def depth(t):
    n=0
    while isinstance(t,A):n+=1;t=t.l
    return n
def admission(slot,reported,answer):
    check(reported==slot,'wrong position')
    check((depth(c)>slot+2*len(traces['left'])+len(traces['right'])+1)==answer,'wrong threshold verdict')
def checkhistory(t):
    check(code(at(t,old7))==code(P),'wrong old term')
    check(code(t.r)==code(P),'wrong terminal')
    check([at(t,s).origin for s in (old7+'L',old7+'R','RL','RR')]==
          ['supply/'+slotL,'supply/'+slotR,'terminalL','terminalR'],'wrong source/use')
# Head contractions P -> (B M B D I) P -> Y
a=step(fresh(P),'heads',[''])
assert code(a)==code(app(B,M,B,D,I,P))
assert code(step(a,'heads',['LLLL']))==code(Y)
pairkey='bLRRbLR'; old='bLRRbR'
old7='LLLbbR'+old
slotL='bbR'+old+'L';slotR='bbR'+old+'R'
left=fresh(x)
for loc,name in [('LLLR','supply'),('RL','terminalL'),('RR','terminalR')]:
    left=change(left,loc,replace(at(left,loc),origin=name))
for n in (8,7,6,5): left=step(left,'left',['L'*n])
guards=list(identmarks(at(left,'LLLLL'),'LLLLL'))
left=step(left,'left',['LLLL',*guards])
assert code(left)==code(app(lam('s t u',app(om,d,V(d,A('s','s')))),B,D,I,P))
left=step(left,'left',['LLL'])
checkhistory(left)
swapped=change(left,old7,A(at(left,old7+'R'),at(left,old7+'L')))
assert code(left)==code(swapped)
reject('same syntax, swapped uses',lambda:checkhistory(swapped))
left=step(left,'left',['LL',old7])
left=step(left,'left',['L','LLbR'+old+'LLLL'])
assert code(left)==code(target)
# Right: 2 field keys and 2 delayed guarded keys in only the first decoder.
kd='LLLLLLRbbbbb'
inside=[kd+'LR',kd+'RbLRRRbLRR']
outside=['LLR','LR'+pairkey]
nested=['LR'+old+r for r in inside]
right=fresh(start)
for n in range(q):
    marks=[s+'L'*(35-n) for s in outside]+[s+'L'*(17-n) for s in nested]
    right=step(right,'right',marks)
    expected=field(delay(35-n,K),candidate(17-n))
    assert code(right)==code(expected)
    if n==0:
        # The protected K below 17 unused binders contains a free reference
        # to j in the body of z. Capture that use with the decoder's r.
        dec=at(right,'LR'+old+'LLLLLLR')
        loc=nested[1]+'L'*17+'b'*18+'LL'
        assert at(right,loc)==dec.name
        bad=change(right,loc,dec.body.name)
        assert code(bad) and digest(bad)!=digest(right)
        reject('closed, j shifted to r',lambda:check(code(bad)==code(expected),'wrong residual'))
assert code(right)==code(left)==code(target)
# Key comparison and shape of each intermediate term
key=fresh(c)
for n in reversed(range(36)):
    key=step(key,'key',['L'*n])
    assert depth(key)==n and code(key)==code(delay(n,K))
assert code(key)==code(K) and isinstance(K,L)
assert (len(traces['left']),len(traces['right']),depth(c))==(8,18,36)
admission(0,0,True);admission(1,1,False)
reject('off-by-one index',lambda:admission(0,1,True))
reject('accept threshold equality',lambda:admission(1,1,True))
reject('two supplies at once',lambda:par(fresh(c),['L'*35,'L'*34]))
print('PASS', {k:[len(r['marks']) for r in v] for k,v in traces.items()})
print('cost',depth(c),'slots 0/1: 35 pass, 36 reject')
print('common endpoint',digest(target))
here=Path(__file__).parent
for name,data in [('raw',{k:code(v) for k,v in raw.items()}),('traces',traces)]:
    (here/(name+'.json')).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
