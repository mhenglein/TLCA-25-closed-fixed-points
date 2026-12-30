"""One private position test. Import only the closed raw syntax, use fresh binder names.
The eight head operands are closed, so no renaming is needed during contraction.
An annotation on a bracket records its producing call and the exact variable site.
"""
from payments import P
from itertools import count
names=count()
slot='100010000010011101'
def height(w):
    return max(atom[2] for atom in w)
def token(k,w,site):
    return (k,w,height(w)+1,site)
def source(path,h,k):
    letter=('v',(),0,path)
    w=(letter,)
    for _ in range(h):
        w=(letter,token(k,w,'decoy'))
    return w
def named(tree,path='',env=()):
    h,k=labels.get(path,(0,'R'))
    w=source(path,h,k)
    if type(tree)==int:
        return (w,'v',env[tree])
    if len(tree)==1:
        x=next(names)
        return w,'l',x,named(tree[0],path+'0',(x,)+env)
    return w,'a',named(tree[0],path+'0',env),named(tree[1],path+'1',env)
def closed(t,env=()):
    if t[1]=='v':return t[2] in env
    if t[1]=='l':return closed(t[3],(t[2],)+env)
    return closed(t[2],env) and closed(t[3],env)
def insert(t,w):
    return (w+t[0],)+t[1:]
def head(t,date):
    w,k,f,x=t
    assert k=='a'
    if f[1]=='a':
        left,b=head(f,date)
        return (w,k,left,x),b
    b,k,y,body=f
    assert k=='l' and closed(x)
    def sub(v):
        p,c,name,*rest=v
        if c=='v':
            if name!=y:return v
            return insert(x,p+(token('A',b,(date,p[0][3])),))
        if c=='l':
            return v if name==y else (p,c,name,sub(rest[0]))
        return p,c,sub(name),sub(rest[0])
    return insert(sub(body),w+(token('R',b,date),)),b
def old(t):
    if t[1]=='a':
        if t[0][0][3]==slot and t[2][1]==t[3][1]=='l':yield t
        yield from old(t[2])
    if t[1]!='v':yield from old(t[3])
def first(w,k,h):
    return next(i for i,a in enumerate(w) if a[0]==k and a[2]>h)
def recover(w):
    s=w[first(w,'A',15)][1]
    r=max((a for a in s if a[0]=='R'),key=lambda a:a[2])[1]
    for h in (13,12,11,10):
        r=r[first(r,'R',h)][1]
    n=first(r,'A',9)
    o=r[n][1]
    assert o[:n]==r[:n] and o[n][0]=='A'
    if labels:
        assert o[first(o,'A',0)][3]=='decoy'
        assert w[first(w,'A',14)][3]=='decoy'
    return o[n]
for labels in ({},{'10':(14,'R'),'100':(13,'R'),'1000':(12,'R'),
                   '10000':(11,'R'),'100000':(10,'R'),'1000000':(9,'A'),
                   '100001':(60,'A'),'1000100':(14,'R'),
                   slot+'0':(15,'A'),slot+'1':(50,'A')}):
    t=named(P)
    dates=[8,16,101,1001]
    seen=[]
    for cycle,start in enumerate(dates):
        for d in range(8 if cycle<3 else 1):
            t,b=head(t,start+d)
            if d==0:
                seen.append(b)
                if cycle>=2:
                    paid=[a for a in t[0] if a[0]=='R' and a[2]>16][-1]
                    assert paid[3]==start
                    w=paid[1]
                    for prev in reversed(range(1,cycle)):
                        a=recover(w)
                        assert a[3]==(dates[prev],'1000000')
                        w=a[1]
                        assert w==seen[prev]
                    assert height(w)<16
        if cycle<3:
            shell=t[2][2][2]  # D, I and the independent terminal still pending
            assert shell[1]=='l' and shell[3][1]=='l'
            t,=old(shell)
    print("synthetic labels",bool(labels),"binder heights",list(map(height,seen)),
          "decoded second date",a[3][0],"at",a[3][1])
