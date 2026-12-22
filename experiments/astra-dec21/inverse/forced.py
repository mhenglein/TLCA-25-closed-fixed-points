"""Independent finite congruence diagnostic for the one-class operator.
Only uses the chain, fixed-point and congruence rules on a finite prefix.
A forced equality in the unplanted runs is a consequence of those rules.
A missing equality can be an artefact of truncation. No lambda syntax.
"""
import itertools
def h(i): return 2*i+2
def run(n, xs, P, extra=()):
    # node ids: ('W',m,p), ('Y',j,p), U single
    idx={}; nodes=[]
    def nid(k):
        if k not in idx: idx[k]=len(nodes); nodes.append(k)
        return idx[k]
    U=nid(('U',))
    for m in range(n):
        for p in range(P+1): nid(('W',m,p))
    for j in range(n):
        for p in range(P+1): nid(('Y',j,p))
    par=list(range(len(nodes)))
    def f(a):
        while par[a]!=a: par[a]=par[par[a]]; a=par[a]
        return a
    def un(a,b):
        a,b=f(a),f(b)
        if a!=b: par[a]=b; return True
        return False
    def node(base,p):
        if base[0]=='U': return U
        if p>P: return None
        return idx[(base[0],base[1],p)]
    def succ(k):
        if k[0]=='U': return U
        if k[2]+1>P: return None
        return idx[(k[0],k[1],k[2]+1)]
    for j,(base,off) in enumerate(xs):
        a=node(base,off+h(j)); b=node(('W',j),h(j)+1)
        if a is not None and b is not None: un(a,b)
    for (bm,pm) in extra: un(idx[('W',bm,pm)],U)
    changed=True
    while changed:
        changed=False
        # congruence
        rep={}
        for i,k in enumerate(nodes):
            s=succ(k)
            if s is None: continue
            r=f(i)
            if r in rep:
                if un(rep[r],s): changed=True
            else: rep[r]=s
        # certificate: fixed class = U
        for i,k in enumerate(nodes):
            s=succ(k)
            if s is not None and f(s)==f(i) and f(i)!=f(U):
                un(i,U); changed=True
    return nodes,idx,f,U
def check(n,xs,P,extra=()):
    nodes,idx,f,U=run(n,xs,P,extra)
    uu=f(U)
    R=lambda i,p: idx[('W',i,p)]
    def A(j):
        base,off=xs[j]
        if base[0]=='U': return U
        q=off+h(j)-1
        return idx[(base[0],base[1],q)] if q<=P else None
    B=lambda j: R(j,h(j))
    bad=[]
    # separation off U among all names R(i,p), p<=h_i
    names=[(i,p) for i in range(n) for p in range(h(i)+1)]
    seen={}
    for nm in names:
        c=f(R(*nm))
        if c==uu: continue
        if c in seen: bad.append(('sep',seen[c],nm))
        else: seen[c]=nm
    b={}
    for i in range(n):
        for p in range(P+1):
            if f(R(i,p))==uu: b[i]=p; break
    col=[i for i in range(n) if i in b and b[i]<=h(i)]
    for k in col:
        a=A(k)
        if a is not None and f(a)==uu: bad.append(('selfloop',k))
        if b[k]<k+2: bad.append(('protect',k,b[k]))
        for m in range(b[k]+1,h(k)+1):
            if not any(j in b and b[j]==m and h(j)<m for j in range(n)): bad.append(('supplier',k,m))
    # fibre over U minus U: classes c!=U with F c = U (via any node)
    def Fc(i):
        s=None
        k=nodes[i]
        if k[0]=='U': return uu
        if k[2]+1<=P: return f(idx[(k[0],k[1],k[2]+1)])
        return None
    fib=set()
    for i,k in enumerate(nodes):
        if f(i)!=uu and Fc(i)==uu: fib.add(f(i))
    # deleted graph components
    cp={c:c for c in fib}
    def g(c):
        while cp[c]!=c: c=cp[c]
        return c
    for j in range(n):
        a=A(j);
        if a is None: continue
        x,y=f(B(j)),f(a)
        if x in fib and y in fib:
            gx,gy=g(x),g(y)
            if gx!=gy: cp[gx]=gy
    t={i:f(R(i,b[i]-1)) for i in col}
    srcs={f(B(j)) for j in range(n)}
    for c in fib:
        if c not in srcs and c not in t.values():
            # nonsource that is not a t_i: only legit if truncation hides it
            k=[nodes[i] for i in range(len(nodes)) if f(i)==c]
            if all(kk[2]<P-1 for kk in k if kk[0]!='U'):
                bad.append(('extra_sink',k[:3]))
    exits={i:[k for k in col if A(k) is not None and f(A(k)) in fib and g(f(A(k)))==g(t[i])] for i in col}
    for i in col:
        if len(exits[i])!=1: bad.append(('exits',i,exits[i]))
    for k in col:
        a=A(k)
        if a is None or f(a)==uu or f(a) not in fib or not any(g(f(a))==g(t[i]) for i in col):
            bad.append(('unassigned',k))
    return bad,b
def choices(n,j):
    out=[(('U',),0),(('Y',j),0)]
    for m in range(n):
        for p in range(0,4): out.append((('W',m),p))
    return out

def test(n,P,expected):
    total=collapsed=early=0
    for xs in itertools.product(*(choices(n,j) for j in range(n))):
        bad,b=check(n,xs,P)
        assert not bad,(n,xs,bad,b)
        total+=1
        collapsed+=any(i in b and b[i]<=h(i) for i in range(n))
        early+=any(i in b and b[i]<h(i) for i in range(n))
    print(n,P,total,collapsed,early)
    assert (total,collapsed,early)==expected


if __name__=="__main__":
    assert __debug__
    for n,P,expected in [(2,14,(100,21,0)),(3,16,(2744,637,0)),(4,14,(104976,25847,0))]:
        test(n,P,expected)
    pair=[(('W',1),0),(('W',0),0)]
    assert check(2,pair,14)==([],{})
    assert check(2,pair,14,[(1,3)])==([],{0:4,1:3})
    for xs,extra in [([(('W',0),0)],[(0,1)]),(pair,[(1,2)])]:
        failures,_=check(len(xs),xs,14,extra)
        print("planted",extra,failures)
        assert any(err[0]=="protect" for err in failures)
