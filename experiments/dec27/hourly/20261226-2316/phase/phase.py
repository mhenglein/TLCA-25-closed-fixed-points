"""Finite necessary test on B2 ordered words. Python 3.12. No external data."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from padded_minimum import advance, bare, decorate, charge, positions, field, head
from payments import app, bind, at
from heights import K as pi, J as sigma

def paths(word, prefix=""):
    for atom in word:
        if isinstance(atom, int):
            yield prefix, atom
        else:
            c, w = atom
            assert c in "AR"
            yield from paths(w, prefix+c)

def matches(z, end, v):
    return all(z[(end-len(v)+i)%len(z)] == c for i,c in enumerate(v))

def graph(words,z):
    # states (x-node ID, prefix length mod period)
    edges=set()
    for a,b in words:
        assert isinstance(b[-1], int)
        for v,x in paths(a):
            for i in range(len(z)):
                if matches(z,i,v):
                    edges.add(((x,i), (b[-1],(i-len(v))%len(z)), len(v)-8))
    return sorted(edges)

def classify(edges):
    # difference constraints P[y] >= P[x]+weight
    vs={v for x,y,_ in edges for v in (x,y)}
    P={v:0 for v in vs}
    pred={}
    if not vs:
        return "CERT",0
    for _ in range(len(vs)):
        changed=None
        for x,y,d in edges:
            if P[x]+d>P[y]:
                P[y]=P[x]+d
                pred[y]=(x,d)
                changed=y
        if changed is None:
            assert all(P[x]+d<=P[y] for x,y,d in edges)
            return "CERT",max(P.values())
        c=changed
        seen=set()
        while c in pred and c not in seen:
            seen.add(c)
            c=pred[c][0]
        if c in seen:
            break
    else:
        c=changed
        for _ in range(len(vs)):
            c=pred[c][0]
    v=c
    cycle=[]
    while True:
        u,d=pred[v]
        cycle.append((u,v,d))
        if u==c: break
        v=u
    assert sum(d for x,y,d in cycle)>0 and set(cycle)<=set(edges)
    return "UNKNOWN", (len(cycle),sum(d for x,y,d in cycle))

def get(t,address):
    for c in address:
        t=t[1][int(c)]
    return t

def relay(n):
    def N(m,x):
        if not m: return x
        y=N(m-1,x)
        return app(y,pi,y)
    Nx=N(n,"s")
    F=lambda x: field(0,x)
    R=bind("m s",app("m","s",F(app(Nx,sigma,Nx))))
    x=app(R,sigma,R)
    b=decorate(x)
    t=b
    p=0
    for _ in range(4):
        t,_=advance(t,{head(bare(t))})
        p+=1
    [slot]=[s for s,v in positions(F("slot")) if v=="slot"]
    assert bare(t)==F(app(N(n,R),sigma,N(n,R)))
    for layer in range(n):
        sites=[slot+s for s,v in positions(at(bare(t),slot)) if v==app(R,pi,R)]
        assert len(sites)==2**(n-layer)
        for _ in range(4):
            raw=bare(t)
            marks={s+head(at(raw,s)) for s in sites}
            t,_=advance(t,marks)
            p+=1
    assert bare(t)==F(x)
    a=get(t,slot)
    labels=[(get(a,s)[0],get(b,s)[0]) for s,_ in positions(x)]
    assert all(len(w)==1 for _,w in labels)
    return p,labels

def controls():
    z="ARRRRRAA"
    y="ARRARRAA"
    assert len(y)==len(z)==8
    for n in range(1,5):
        p,labels=relay(n)
        depth=max(len(v) for a,b in labels for v,_ in paths(a))
        mass=max(2*charge(a)+1 for a,b in labels)
        assert depth<=p
        print("relay",n,"rounds",p,"nodes",len(labels),"max_mass",mass,"depth",depth,flush=True)
        for period in (z,y,z+y):
            outcomes=graph(labels,period)
            print("  ",period, "edges",len(outcomes),"max_match",max(8+d for _,_,d in outcomes),classify(outcomes),flush=True)
    # synthetic stress controls for both possible outcomes of the graph test
    def make(v):
        w=(0,)
        for c in reversed(v):
            w=(1,(c,w),2)
        return w
    for v in (z,z*2,"R"*21,"A"*21):
        outcomes=[classify(graph([(make(v),(0,))],period)) for period in (z,y)]
        print("synthetic",v,outcomes)
        assert (outcomes[0][0]=="UNKNOWN")==(v==z*2)
        assert outcomes[1][0]=="CERT"
if __name__=="__main__": controls()
