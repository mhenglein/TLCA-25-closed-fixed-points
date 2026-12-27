"""Direct named beta, with a forward source address on every node.
The miniature field retains two separate wrapper slots. No list execution."""
from dataclasses import dataclass, replace
from collections import Counter
import json
from pathlib import Path
assert __debug__
@dataclass(frozen=True)
class N:
    label:str
    kids:tuple=()
    src:str=''
def v(x):return N(x) if isinstance(x,str) else x
def app(m,*ns):
    m=v(m)
    for n in ns:m=N('@',(m,v(n)))
    return m
def lam(ns,t):
    t=v(t)
    for n in reversed(ns.split()):t=N(':'+n,(t,))
    return t
def edges(t):return 'b' if len(t.kids)==1 else '01' if t.kids else ''
def at(t,p):
    for d in p:t=t.kids[edges(t).index(d)]
    return t
def nodes(t,p=''):
    yield p,t
    for d,u in zip(edges(t),t.kids):yield from nodes(u,p+d)
def stamp(t,p=''):
    return replace(t,src=p,kids=tuple(stamp(u,p+d) for d,u in zip(edges(t),t.kids)))
def fv(t):
    if not t.kids:return {t.label}
    if len(t.kids)==1:return fv(t.kids[0])-{t.label[1:]}
    return fv(t.kids[0])|fv(t.kids[1])
def code(t,e=()):
    if not t.kids:return str(e.index(t.label))+'.'
    if len(t.kids)==1:return 'L'+code(t.kids[0],(t.label[1:],)+e)
    return 'A'+code(t.kids[0],e)+code(t.kids[1],e)
def sub(t,name,w):
    if name not in fv(t):return t
    if not t.kids:return w
    if len(t.kids)==1:assert t.label[1:] not in fv(w),'capture'
    return replace(t,kids=tuple(sub(u,name,w) for u in t.kids))
def freepart(t):
    return len(t.kids)==1 and (len(t.kids[0].kids)==1 or t.kids[0].label==t.label[1:])
def edit(t,p,z):
    if not p:return z
    a=list(t.kids);i=edges(t).index(p[0]);a[i]=edit(a[i],p[1:],z)
    return replace(t,kids=tuple(a))
def step(t,p,n):
    r=at(t,p)
    assert r.label=='@'
    op,w=r.kids
    assert op.label==':'+n and (freepart(op) or freepart(w))
    z=edit(t,p,sub(op.kids[0],n,w))
    assert not fv(z)
    return z
def reject(why,test):
    try:test()
    except (ValueError,AssertionError):
        print('REJECT',why)
        return
    raise AssertionError('escaped: '+why)
def check(b):assert b
I=lam('i','i');delta=lam('k',app('k','k'));omega=app(delta,delta)
c=lam('p q','q')
def pair(k,r):return lam('h',app('h',k,r))
def T(y):return app(omega,c,lam('l',app(app('l',pair(I,c)),y)),omega)
E=lam('z g',pair(c,app('b','b','z',I)))
hole=app(lam('v e',app('l',app('u','v',I))),'a',I)
D=lam('a b d',app(lam('u m',T(hole)),E,I))
x=app(D,D,D,I)
def G(y):return T(app('l',pair(c,y)))
W='01b1'
child=W+'1b1'
marks=['00','0','','0','',W+'00bb10',W+'00bb1',W+'0',W]
def unroll(t,prefix=''):
    for idx,(path,binder) in enumerate(zip(marks,'abdumzgve',strict=True),1):
        t=step(t,prefix+path,binder)
        if idx==6:
            # At g [c,B B v I], v must still refer through g and h to the v binder.
            position=prefix+W+'00bb10'+'b'+'b1'+'01'
            assert at(t,position).label=='v'
            if not prefix:
                bad=edit(t,position,v('h'))
                assert not fv(bad)
                reject('capture v by h',lambda:check(code(t)==code(bad)))
    return t
assert not fv(x)
z=unroll(stamp(x))
assert code(z)==code(G(x))
actual={p:q.src for p,q in nodes(at(z,child))}
def cat(p):
    for d,name in [('000','O'),('001','A'),('01','B')]:
        if p.startswith(d):return name
    return 'out'
def back(p):
    if p.startswith(('000','001')):return '01'+p[3:]
    if p.startswith('01'):return '001'+p[2:]
    return '000bbb01bbb1'+p
def validate(a):
    assert set(a)=={p for p,_ in nodes(x)}
    for p,node in nodes(x):
        assert a[p]==back(p) and cat(a[p])!=cat(p)
        assert at(x,a[p]).label==node.label
validate(actual)
print('PASS one step',len(actual),'nodes',dict(Counter(cat(p) for p in actual)))
print('outside',[(p,actual[p]) for p in actual if cat(p)=='out'])
reject('stop at substituted variable instead of root',lambda:validate(actual|{'01':'000bbb00bb01b101'}))
reject('inert suffix to other identical D',lambda:validate(actual|{'000bbb1':'001bbb1'}))
reject('one address bit shifted at spine root',lambda:validate(actual|{'':'000bbb01bbb'}))
# Repeat at the exact deepest child with source labels, independently of back.
starts={p:p for p in actual}
hist={}
z=stamp(x)
for t in range(1,6):
    z=unroll(z,child*(t-1))
    e=x
    for _ in range(t):e=G(e)
    assert code(z)==code(e)
    image={p:u.src for p,u in nodes(at(z,child*t))}
    assert all(image[p]==starts[actual[p]] for p in image)
    assert all(cat(image[p])!=cat(starts[p]) for p in image)
    hist[t]=image
    starts=image
print('PASS t=1..4 consecutive terminal pairs, including root, all descendants')
# Short extended by the last unrolling. Each LONG address p returns to actual[p] on SHORT.
assert not any(p==q for p,q in actual.items())
assert actual['000']=='01' and actual['01']=='001'
print('Different paths overlap at B: long 000 gives short 01, long 01 gives long 01')
reject('off-by-one extra return',lambda:check(all(hist[1][p]!=hist[3][p] for p in actual)))
Path(__file__).with_name('addresses.json').write_text(json.dumps(dict(child=child,marks=marks,source=code(x),origins=actual),indent=2)+'\n')
