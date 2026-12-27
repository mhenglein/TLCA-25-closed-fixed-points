"""C0 numerical test of two-site context and a hidden mark. No controller.
Keep the actual two generators but set both outputs to the finite pair
[KEY,P] and the successor to identity. Inner openings are exactly payments.
"""
from chain import *
from heights import pair,fill,bind,app,two

def toy(z):
    a,f,g,t,y,w="a","f","g","t","y","w"
    cell=(a,pair(p.KEY,p.P))
    child=app(f,f,g,t,y,app(g,f,g,t))
    r=bind("f g t y w",app(f,f,g,t,cell,(child,w)))
    s=bind("f g t",app(f,f,g,t,cell,app(g,f,g,t),app(g,f,g,t)))
    tail=app(s,r,s,p.I)
    L=bind("a",app(r,r,s,p.I,(a,pair(p.KEY,z)),tail))
    return app(p.OMEGA,p.KEY,L,p.P)
def heads(x,pref,n,good=True):
    for _ in range(n):
        pos=pref+p.head(p.at(x,pref))
        a,b=p.at(x,pos)
        if good: assert two(a) or two(b) or a==p.I or b==p.I
        x=p.contract(x,pos)
    return x
def edit(s,r,u):
    if not r:return u
    i=int(r[0])
    return s[:i]+(edit(s[i],r[1:],u),)+s[i+1:]
m=2
front=heads(toy("old"),"010",5,False)
back=heads(toy("visit"),"0101",3,False)
o,=[a for a,t in p.positions(front) if t=="old"]
v,=[a for a,t in p.positions(back) if t=="visit"]
assert not o.startswith(v) and not v.startswith(o)
assert p.at(front,v)==p.P and p.at(back,o)==p.P
T=edit(front,v,"visit")
assert T==edit(back,o,"old")
def Q(z,d):
    return fill(fill(T,'old',z),'visit',d)
print("positions",o,v)
Z=p.bind("z d",app("z","z",H(m,"d")))
C=lambda d:app(Z,Z,d)
R=bind("r d a i",Q(app("r","r","d","a",p.I),"a"))
Y=lambda d,a:app(R,R,d,a,p.I)
X=app(bind("h i",Y(C("h"),"h")),p.P,p.I)
assert heads(X,"",2)==Y(C(p.P),p.P)
def y(k):return Y(C(H(m*k,p.P)),p.P)
seed, witness='0011','01'
def right(a):return seqhead(a,seed[:-1],2,True)
def pay(a,k):
    log=[]
    for j in range(m*k,m*(k+1)):
        path=seed+OLD*j
        out,charged=unfold(at(a,path))
        log.append(charged)
        a=put(a,path,out)
    a=seqhead(a,"",4,True)
    return a,tuple(log)
def see(z,bills):
    for b in bills:
        new,record=unfold(z)
        assert b==record
        z=at(new,OLD)
    return z

x=seqhead(number(X),"",2,True)
assert heads(y(0),"",4)==Q(y(0),p.P)
assert at(x,seed)[1]==at(x,witness)[1] and at(x,seed)!=at(x,witness)
a0,bills=pay(x,0)
u=right(x)
assert bare(u)==y(1)
target=heads(toy(X),'010',5,False)
target=heads(target,o,2)
target=heads(target,o+seed[:-1],2,False)
assert bare(a0)==target==Q(y(1),p.P)
a=at(a0,o)
fresh=number(y(1))
alpha,beta=images(tuple(table(a))),images(tuple(table(u)))
for k in range(1,5):
    q,real=pay(a,k)
    qu,w=pay(fresh,k)
    assert bare(q)==Q(y(k+1),p.P)==bare(qu)
    assert tuple(tuple(alpha(j) for j in l) for l in w)==real
    assert tuple(tuple(beta(j) for j in l) for l in w)==bills[-m:]
    bills+=real
    # Compare against a literal additional reading at THIS row, from its own P.
    assert at(q,v)[1]==at(x,witness)[1]
    assert at(q,v)[0]!=at(x,seed)[0]
    assert see(at(q,v),bills)==at(q,o+seed+OLD*(m*(k+1)))
    assert at(q,v)!=at(q,o+seed+OLD*(m*(k+1)))
    assert heads(y(k),"",4)==Q(y(k),p.P)
    a=at(q,o)
    fresh=at(qu,o)
    print("ok",k,"links",len(bills),"openings",sum(map(len,bills)),"operators")
