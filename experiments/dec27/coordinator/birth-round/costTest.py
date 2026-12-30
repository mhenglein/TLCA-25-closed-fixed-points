"""Direct term controls for the maximum bracket count on an inclusion chain.
No quotienting by origins. Uses all initial node numbers as different letters.
Set PYTHONPATH as for fan.py, in the same private directory.
"""
from fan import *

@cache
def depth(w):
    return max([0]+[1+depth(j) for c,j in nodes[w] if c!='s'])
def expensive(w):
    # nonsingleton sources can have long strings. Check safety on the finite test.
    return max((depth(q) for q in table(w)),default=0)
def sequence(t,which):
    u=t
    hist=[]
    for k,rr in enumerate(which):
        hd=expensive(u)
        f=p.head(bare(u)) if k<8 else next(r for r in rr if bare(at(u,r))==p.P)
        assert f in rr
        head=at(u,f+'0')[0]
        hist.append(head)
        v,ls=advance(u,rr)
        assert p.round_at(bare(u),rr)==bare(v)
        assert max(map(depth,ls))<=hd and expensive(v)<=hd+1
        u=v
    return hist,u

def test(b,which):
    zpath='00010000010011101'
    assert bare(at(b,'1'+zpath))==(4,4)
    assert bare(b)==p.P and closed(b)
    Z=at(b,'1'+zpath)[0];W=at(b,'10')[0]
    hs,end=sequence(b,which)
    assert all(depth(a)<depth(c) for a,c in zip(hs,hs[1:]))
    assert depth(W)<=depth(hs[7])
    assert mass(W)<mass(hs[7])
    loc,=[r for r,z in p.positions(bare(end)) if z==C(p.B)]
    assert nodes[at(end,loc)[0]]==nodes[Z]+(('R',hs[-1]),)+nodes[W]
    assert any(nodes[hs[7]][k:k+len(nodes[W])]==nodes[W] for k in range(len(nodes[hs[7]])))
    return list(map(depth,hs)),end

def histories():
    b=number(p.P)
    f,w=test(b,cycle)
    assert f==list(range(9))
    print("basic heights",f)
    # defer the guards as well as t and u.
    spare=cycle.copy()
    spare[6]={min(cycle[6], key=len)}
    _,deferred=sequence(b,spare[:8])
    z,=[r for r,z in p.positions(bare(deferred)) if z==p.P and r!='1']
    spare[8]={z}
    f,d=test(b,spare)
    assert f==list(range(9))
    # pay t as well as the next opening
    extra=cycle.copy()
    extra[8]=cycle[8]|ops[8]
    f,other=test(b,extra)
    assert f==list(range(9))
    print("deferred guards and parallel t checked")
    assert bare(d)!=bare(w)!=bare(other)
    # Test arbitrary labels on W and on Z, with independently chosen depths.
    deep=0
    for q in range(14):deep=join(0,deep,0,"R")
    for addr in ('10','100010000010011101'):
        s=at(b,addr)
        n=put(b,addr,(deep,s[1]))
        f,_=test(n,cycle)
        print('depth 14 at',addr, '=>', f)
        assert f[-1]==(15 if addr=='10' else 8)
    # A *genuine* t=0 presentation of P with arbitrarily high label at Z.
    # Nesting comes from higher-order identities at the pair, erased before paying.
    right=p.B
    h=p.I
    for _ in range(13):h=(h,p.I)
    path='00010000010011101'
    a=put(number(right),path,number((h,(4,4))))
    u=number((p.B,bare(a)))
    while bare(u)!=p.P:
        u,_=step(u,'1'+path+p.head(bare(at(u,'1'+path))))
    f,_=test(u,cycle)
    assert max(f)==8
    print("actual Z-label depth",depth(at(u,'1'+path)[0]),"paid depth",f[-1])

def generic():
    # A redex is allowed to find an R of the same degree in its application.
    # D D -> let y=I in D D -> D D; look at the second y in the right D.
    D=p.bind('x',(p.bind('y',('x','x')),p.I))
    u=number((D,D))
    labs=[]
    for i in range(6):
        h=at(u,'0')[0]
        if i%2:
            labs.append(h)
            if i>=5:
                assert ('R',h) in nodes[u[0]]
        v,_=step(u,'')
        assert p.contract(bare(u),'')==bare(v)
        u=v
    # The first D is a distinct source. After two cycles the right D is reused.
    print("binder identities of inner calls",labs)

if __name__=="__main__":
    histories()
    generic()
