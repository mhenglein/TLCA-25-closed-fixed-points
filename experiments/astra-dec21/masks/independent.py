# Independent full-beta check of saturated routing words (examples.md), incl. f(0)<k.
# Terms: ('v',i) de Bruijn, ('x',) free x, ('l',b), ('a',f,a). All one-step contractions incl. under binders.
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(10000)
X=('x',)
def V(i): return ('v',i)
def Lm(n,b):
    for _ in range(n): b=('l',b)
    return b
def Ap(*ts):
    t=ts[0]
    for u in ts[1:]: t=('a',t,u)
    return t
@lru_cache(maxsize=None)
def shift(t,d,c=0):
    k=t[0]
    if k=='v': return ('v',t[1]+d) if t[1]>=c else t
    if k=='x': return t
    if k=='l': return ('l',shift(t[1],d,c+1))
    return ('a',shift(t[1],d,c),shift(t[2],d,c))
@lru_cache(maxsize=None)
def subst(t,j,s):
    k=t[0]
    if k=='v': return s if t[1]==j else t
    if k=='x': return t
    if k=='l': return ('l',subst(t[1],j+1,shift(s,1)))
    return ('a',subst(t[1],j,s),subst(t[2],j,s))
def beta(b,a): return shift(subst(b,0,shift(a,1)),-1)
@lru_cache(maxsize=None)
def steps(t):
    k=t[0]; out=[]
    if k=='l': out=[('l',u) for u in steps(t[1])]
    elif k=='a':
        if t[1][0]=='l': out.append(beta(t[1][1],t[2]))
        out+= [('a',u,t[2]) for u in steps(t[1])]
        out+= [('a',t[1],u) for u in steps(t[2])]
    return tuple(out)
@lru_cache(maxsize=None)
def hasx(t):
    k=t[0]
    if k=='x': return True
    if k=='v': return False
    if k=='l': return hasx(t[1])
    return hasx(t[1]) or hasx(t[2])
def xhead(t):
    while t[0]=='a': t=t[1]
    return t==X
def passes(t): return xhead(t) or not hasx(t)
def token(k,f,leaf=None):
    # P_f = λx1..xk. x_f(0) x_f(1) ... x_f(k); x_i has index k-i
    body=[X if j==leaf else V(k-f[j]) for j in range(k+1)]
    return Lm(k,Ap(*body))
def M(k,f,tok=None,leaf=None):
    return Ap(*[token(k,f,leaf if i==tok else None) for i in range(k+1)])
def orbit_full(k,f):
    seen=[0]; a=0
    for _ in range(k): a=f[a]; seen.append(a)
    return len(set(seen))==k+1
def bfs_pass(t,cap):
    seen={t}; fr=[t]
    while fr:
        nx=[]
        for u in fr:
            if passes(u): return True
            for v in steps(u):
                if v not in seen:
                    seen.add(v); nx.append(v)
                    if len(seen)>cap: return None
        fr=nx
    return False   # finite graph exhausted without pass
def lo(t):
    # leftmost-outermost single step
    k=t[0]
    if k=='l':
        u=lo(t[1]); return None if u is None else ('l',u)
    if k=='a':
        if t[1][0]=='l': return beta(t[1][1],t[2])
        u=lo(t[1])
        if u is not None: return ('a',u,t[2])
        u=lo(t[2])
        if u is not None: return ('a',t[1],u)
    return None
def lo_pass(t,n):
    for _ in range(n):
        if passes(t): return True
        t=lo(t)
        if t is None: return False
    return passes(t)
def reach(src,tgt,cap):
    seen={src}; fr=[src]
    while fr:
        nx=[]
        for u in fr:
            if u==tgt: return True
            for v in steps(u):
                if v not in seen:
                    seen.add(v); nx.append(v)
                    if len(seen)>cap: return None
        fr=nx
    return False
cap=int(sys.argv[1]) if len(sys.argv)>1 else 300
for k in (1,2,3):
    agree=mism=unk=0; words=0
    for f in itertools.product(range(1,k+1),repeat=k+1):
        words+=1; pred=orbit_full(k,f)
        res=[]
        for tok in range(k+1):
            for leaf in range(k+1):
                t=M(k,f,tok,leaf); r=lo_pass(t,200)
                res.append(True if r else bfs_pass(t,cap))
        if pred:
            ok = all(r is True for r in res)
        else:
            # predicted SF fails: some leaf must not pass; bounded search can only show 'no pass found'
            ok = any(r is not True for r in res)
        if ok: agree+=1
        else: mism+=1; print("MISMATCH",k,f,res)
        if any(r is None for r in res): unk+=1
    print("k",k,"words",words,"consistent",agree,"mismatch",mism,"words-with-capped-leaf",unk)
    assert mism == 0
# recurrence for f(0)<k (not covered by author's full-graph check): every reduct to depth d reaches M_f again
for k,f in [(2,(1,1,1)),(2,(1,2,1)),(2,(1,1,2)),(2,(1,2,2)),(3,(1,2,3,1)),(3,(2,3,1,2)),(3,(1,1,1,1))]:
    m=M(k,f); seen={m}; fr=[m]; d=0
    while d<4 and len(seen)<150:
        fr=[v for u in fr for v in steps(u) if v not in seen]
        fr=list(dict.fromkeys(fr)); seen.update(fr); d+=1
    r=[reach(u,m,4000) for u in seen]
    assert all(x is True for x in r)
    print("recurrence k",k,"f",f,"reducts checked",len(seen),"return True",r.count(True),"False",r.count(False),"capped",r.count(None))

# Test reading both markers with a separate bounded traversal.
I=Lm(1,V(0)); K=Lm(2,V(1)); KI=Ap(K,I); dl=Lm(1,Ap(V(0),V(0))); OM=Ap(dl,dl)
def fill(m,q,dep=0):   # replace free x by q (closed except index shifted)
    k=m[0]
    if k=='x': return shift(q,dep)
    if k=='v': return m
    if k=='l': return ('l',fill(m[1],q,dep+1))
    return ('a',fill(m[1],q,dep),fill(m[2],q,dep))
def driver(m,A,t):
    D=Lm(3,fill(m,Ap(V(0),A,t,V(0))))   # λu p d. m[d A t d]
    return Ap(D,A,t,D)
def first(t,A,vis,path=()):
    if t==A: return path
    if t[0]=='l': return first(t[1],A,vis,path+(1,))
    if t[0]=='a':
        p=first(t[1],A,vis,path+(1,))
        if p is not None: return p
        if vis and t[1]==OM: return None
        return first(t[2],A,vis,path+(2,))
    return None
def read(t,A,vis):
    p=first(t,A,vis)
    if p is None or len(p)<2 or p[-2:]!=(1,2): return ('bad',p)
    h=t
    for i in p[:-2]: h=h[i]
    if h[1][1][0]!='v': return ('bad',p)
    return h[2]
def explore(s,n):
    seen={s}; fr=[s]
    while fr and len(seen)<n:
        nx=[]
        for u in fr:
            for v in steps(u):
                if v not in seen: seen.add(v); nx.append(v)
        fr=nx
    return seen
def run(name,m,A,vis,tags,n):
    sets={}
    for nm,t in tags:
        S=explore(driver(m,A,t),n); R=explore(t,100); bad=[u for u in S if read(u,A,vis) not in R]
        assert not bad
        sets[nm]=S; print(name,"tag",nm,"reducts",len(S),"misread",len(bad))
    a,b=list(sets.values())
    assert not (a & b)
    print(name,"common reducts found",len(a&b))
P=Lm(2,Ap(V(0),V(0),V(0)))
mF=Ap(P,P,Lm(2,Ap(V(0),Ap(X,V(0)),V(0))))          # F z = P P (λa b. b (z b) b), passive routing
run("passive-routing A=I",mF,I,False,[("K",K),("KI",KI)],4000)
C=Lm(3,Ap(V(2),V(1),V(0),V(2)))                      # normal filler, makes B larger than Omega
B=Lm(1,Ap(V(0),I,C))
mG=Ap(OM,I,X)                                         # G z = Omega I z : plain (L) fails for I, visible (ii) holds
run("Omega-I-z visible B",mG,B,True,[("K",K),("KI",KI)],4000)
# negative control: plain first-B reading on the visible example should be fine too, but first plain I is a decoy
S=explore(driver(mG,I,K),2000); print("control plain A=I on Omega I z misreads",sum(read(u,I,False)!=K for u in S),"of",len(S))

assert all(read(u,I,False)!=K for u in S)
