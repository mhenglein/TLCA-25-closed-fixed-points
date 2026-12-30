# Private scalar tabulation for B. No install or object program execution.
from pathlib import Path
from hashlib import sha256
doc=(Path(__file__).resolve().parent.parent/'LB/candidate.md').read_bytes()
assert sha256(doc).hexdigest()=='a81cf79b7abae3bb9042e3ff1f95cc3b8f2c5f15816866d90a30d67a2c1362fe'
src=doc.split(b'```python\n')[1].split(b'```')[0]
assert sha256(src).hexdigest()=='8f1d6517393e3dcae43881da5cd5f6b967a760493ebcbcd185c6b0d9839711f6'
# Only reviewed, hash-locked constructor definitions. Exclude install and CLI.
ns={}
exec(src[:src.index(b'def install(')]+src[src.index(b'def summary('):src.index(b'if __name__')],ns)
k,u,w=ns['controls']()
frame=ns['frame']()
for t in (frame,k,ns['kernel'](),u,w):
    digest,scope,nodes=ns['summary'](t)
    assert digest.encode() in doc
    print(digest,scope,nodes)
# Triples are bit length, applications and sum over applications of binder depth.
def v(i):return (3+i,0,0)
def l(a):return a[0]+2,a[1],a[1]+a[2]
def a(x,y):return x[0]+y[0]+2,1+x[1]+y[1],x[2]+y[2]
def db(t,d=0,holes=()):
    if type(t)==int:return v(t) if t<d else holes[t-d]
    if len(t)==1:return l(db(t[0],d+1,holes))
    return a(*(db(b,d,holes) for b in t))
pi=l(l(v(1)))
def box(t):return l(l(t))
def g(d,x,y):return a(a(a(v(d),pi),box(x)),box(y))
# G_{t pi}(tr(controller)), carrying current index of t and distances to binders.
def metric(t,d,env):
    if type(t)==int:return g(d,g(d+2,v(d+4-env[-1-t]),pi),pi)
    if len(t)==1:
        env.append(d+1)
        result=l(metric(t[0],d+1,env))
        env.pop()
        return result
    return g(d,metric(t[0],d+2,env),box(metric(t[1],d+4,env)))
# Cross-check this scalar formula against the explicit translation on small closed terms.
for t in (ns['db'](ns['delta']),ns['db'](ns['E']),ns['db'](ns['parse']('[x y.x [z.z y x]]'))):
    for depth in (9,11):
        body=ns['guard'](ns['tr'](ns['names'](t)),ns['ap']('t',ns['pi']))
        explicit=ns['db'](body,('free',)*depth+('t',))
        assert metric(t,depth,[])==db(explicit,depth+1)
f=metric(u,11,[])
b=metric(w,9,[])
zero=(0,0,0)
key=db(k)
V=db(frame,0,(f,b,key,zero))
print('key, front insert, back insert, V(K,hole) without hole bits',key,f,b,V)
K=key[0]
I,M,delta=5,9,10
def app(*xs):return sum(xs)+2*(len(xs)-1)
Om=app(delta,delta)
def C(h):return K+9*h
def O(h,z):return app(Om,C(h),V[0]+9*h+z)
# old s s under t,u,a,h. j is index 4 before descent into the protected trees.
ss=app(7,7)
def D(h,supplied=False):
    def protected(t):return t[0]+(7*t[1] if supplied else 9*t[1]+t[2])
    extra=9*h+(0 if supplied else h*key[1])
    return (8 if supplied else 10)+app(5 if supplied else 7,delta,delta,protected(key)+extra,protected(V)+extra+ss)
B=2+app(3,M,3,D(0),I,app(3,3))
P=app(B,B)
X=app(B,M,B,D(0),I,P)
def F(h,z):return app(O(h,z),P)
def E(h,z):return app(O(h,z)+2,I,P)
def stages(h):
    tail=I,app(M,M),B,D(0),I,P
    return [app(M,M,M,D(h),*tail),app(7,M,D(h),*tail),app(5,D(h),*tail),app(D(h),*tail),
            app(D(h,True),*tail[1:]),app(6+O(h,ss),B,D(0),I,P),app(4+O(h,P),D(0),I,P),E(h,X)]
Y=stages(0)[0]
print('D, B, P, X, Y',D(0),B,P,X,Y)
def record(c,ls,rs,end):
    n=len(ls)+len(rs)+2+c+ls[0]+sum(ls)+sum(rs)+end
    print('p q c x T bit lengths',len(ls),len(rs),c,ls[0],end)
    print('left',ls,'right',rs,'n',n)
    assert n>128
record(C(36),stages(18),[F(36-r,stages(18-r)[0]) for r in range(18)],F(18,Y))
record(C(40),[E(20,P),F(20,X)]+[F(20,z) for z in stages(0)[:7]],
       [F(40-r,E(20-r,X if r else P)) for r in range(20)],F(20,E(0,X)))
def off(z):return app(Om,Om,V[0]-K+Om+z,P)
R=2+off(app(5,5))
default=app(R,R)
record(Om,[default],[],off(default))
