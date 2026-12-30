"""Small ordinary beta control. No external modules.
Named variables, fresh names at all active substitutions. Separate finite
skeletons stand for generator, key, closed payload and unexecuted joins.
Forward ancestry of each right edge over linear changes only, independent
of a reverse projection routine. No ancestry claim at nonlinear R firing.
"""
from itertools import count
from collections import defaultdict

# kind, name, additive weight, initial right-edge origins, children
def var(x):
    return ('v', x, 0, frozenset(), ())
def lam(x, b):
    return ('l', x, 0, frozenset(), (b,))
def ap(a, b, *args):
    v = ('a', '', 0, frozenset(), (a, b))
    return ap(v, *args) if args else v
def put(n, kids):
    return n[:4] + (tuple(kids),)
def weight(n, w):
    return n[:2] + (w,) + n[3:]
def origins(n, s):
    return n[:3] + (s,n[4])
def walk(t, action, p=()):
    return put(action(t, p), [walk(c, action, p+(i,)) for i,c in enumerate(t[4])])
def get(t, p):
    for i in p:
        t = t[4][i]
    return t
def change(t, p, f):
    if not p:
        return f(t)
    k = list(t[4])
    k[p[0]] = change(k[p[0]], p[1:], f)
    return put(t,k)
def addresses(t, pred, p=()):
    if pred(t):
        yield p
    for i,c in enumerate(t[4]):
        yield from addresses(c,pred,p+(i,))
def free(t):
    if t[0]=='v':
        return {t[1]}
    if t[0]=='l':
        return free(t[4][0]) - {t[1]}
    return free(t[4][0]) | free(t[4][1])
def beta(t):
    l, operand = t[4]
    assert t[0]=='a' and l[0]=='l'
    x = l[1]
    fv = free(operand)
    uses = []
    def subst(u, p):
        if u[0]=='v':
            if u[1]!=x:
                return u
            uses.append(p)
            return weight(operand, operand[2]+u[2])
        if u[0]=='l':
            if u[1]==x:
                return u
            assert u[1] not in fv or x not in free(u)
        return put(u,[subst(v,p+(i,)) for i,v in enumerate(u[4])])
    ans = subst(l[4][0], ())
    if t[3]:
        assert len(uses)<=1
        for path in uses:
            for i,edge in enumerate(path):
                if edge==1:
                    ans=change(ans,path[:i],lambda n:origins(n,n[3]|t[3]))
    return weight(ans, ans[2]+t[2]+l[2]+1)
def fire(t,p):
    return change(t,p,beta)
def release(t,p=()):
    return fire(fire(t,p+(0,)), p)
def reset(t):
    return walk(t,lambda n,p:origins(n,frozenset()))
def flags(t):
    # Only the administrative expansion redex and its dummy supply.
    def live(n,p):
        if n[0]=='a' and n[4][0][0]=='a' and n[4][0][4][0][0]=='l':
            name=n[4][0][4][0][1]
            if name=='frec':   # Keep the entire fresh R R S0 opaque
                return
            if name.startswith('tr'):
                yield p
        for i,kid in enumerate(n[4]):
            yield from live(kid,p+(i,))
    return list(live(t,()))
def finish(t,p,inside=False):
    while fs:=flags(get(t,p)):
        t=release(t,p+(max if inside else min)(fs,key=len))
    return t

I=lam('i',var('i'))
O=ap(lam('o',ap(var('o'),var('o'))),lam('o',ap(var('o'),var('o'))))
P=ap(var('b'),var('b'))
def pair(k,x):
    return lam('h',ap(var('h'),k,x))
def body(r,side):
    def field(j):
        if j==r:
            return P
        k=var('a' if not j else 'K')
        x=field(j+1)
        l=var('l'+str(j))
        tr='tr'+str(j)
        def exp(v,arg):
            return ap(lam(tr,lam('unused',v)),arg,I)
        front=ap(l,var(tr) if side==0 else pair(k,x))
        if side==1:
            front=exp(ap(l,pair(k,var(tr))),x)
        tail=var('g')
        if not j:
            tail=ap(ap(var('J'),ap(l,pair(var('c'),var('z')))),tail)
        root=ap(O,var('c' if not j else 'K'),lam(l[1],ap(var('f'),front,tail)),P)
        return exp(root,pair(k,x)) if side==0 else root
    return field(0)

def controller(r,side):
    return lam('z',lam('d',body(r,side)))
def source(r):
    s0,s1=(controller(r,i) for i in [0,1])
    f,s=var('frec'),var('s')
    R=lam('frec',lam('s',ap(s,ap(f,f,s0),I)))
    ct=count(10)
    return walk(ap(R,R,s1),lambda n,p:weight(n,next(ct)))
def middle(x,p):
    t=release(release(x,p),p)
    return change(t,p,lambda b:walk(b,lambda n,q:
                        origins(n,frozenset({q})) if n[0]=='a' else n))
def check(r,side,inside):
    x=source(r)
    if side==0:
        # X -> S1 Z -> S Z. Compare early vs delayed change in Z.
        x=finish(release(x),(0,0))
        early=release(finish(x,(0,1,1)))
        late=release(x)
        p,=addresses(body(r,None),lambda n:n[0]=='v' and n[1]=='z')
    else:
        early=finish(x,(1,))
        late=x
        p=()
    a=release(release(early,p),p)
    m=middle(late,p)
    assert len(flags(get(m,p)))==r
    b=finish(m,p,inside)
    assert a==reset(b)
    # Right edges into V, into the pair at f's wrapper, then into x.
    j=get(b,p)
    ancestral=defaultdict(list)
    for i in range(r):
        for k,q in enumerate([(0,), (0,1,0,0,1), (0,1,0,0,1,1,0)]):
            edge=get(j,q)
            assert edge[0]=='a'
            for start in edge[3]:
                ancestral[start].append(3*i+k)
        j=get(j,(0,1,0,0,1,1,0,1))
    assert j[0]=='a' and j[4][0][1]=='b'
    groups={tuple(v) for v in ancestral.values() if len(v)>1}
    expected={(3*i+side,3*i+side+1) for i in range(r)}
    assert groups==expected,(groups,expected)
    assert not any((3*i+1-side,3*i+2-side) in groups for i in range(r))
    return len(groups)
for r in (1,2,3,7,12):
    for order in [False,True]:
        print(r, 'inner' if order else 'outer', *(check(r,side,order) for side in [0,1]))
