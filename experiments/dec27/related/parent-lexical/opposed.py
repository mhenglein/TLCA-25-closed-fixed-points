"""Two crossing interval histories on one path.
Run at root using python3.12 -B with directory experiments/resolution on the search path.
Uses the finite normal filler and the terminal B B of payments.py for the full check.
"""
from payments import field, bind, at, head, app, KEY, contract, positions
from heights import pair
from padded_minimum import reverse_step

D = bind("d s", ("s", app("d","d","s")))
H = field(0,"x")

def edit(t,p,z):
    if not p:
        return z
    j=int(p[0])
    return tuple(edit(v,p[1:],z) if i==j else v for i,v in enumerate(t))

def single_path(t,x="x"):
    [p]=[p for p,u in positions(t) if u==x]
    return p

def numbered(t):
    n=iter(range(sum(1 for _ in positions(t))))
    def inner(t):
        label=(next(n),)
        return label, tuple(map(inner,t)) if isinstance(t,tuple) else t
    return inner(t)

def erase(t):
    _,v=t
    return tuple(map(erase,v)) if isinstance(v,tuple) else v

# All actual operands in the repeated calculation are closed, except that
# the initial G0 fill has the surrounding x, and G1 sees the surrounding a.
def map_debruijn(t,f,d=0):
    w,v=t
    if isinstance(v,tuple):
        return w,tuple(map_debruijn(y,f,d+(len(v)==1)) for y in v)
    return f(t,d) if isinstance(v,int) and v>=d else t

def add(w,x):
    return w+x[0],x[1]

table = {}

def intern(v):
    return table.setdefault(v,len(table))

def beta(t,p):
    w,u=t
    if p:
        i=int(p[0])
        return w,tuple(beta(x,p[1:]) if i==k else x for k,x in enumerate(u))
    (b,(body,)),arg=u
    lifts={}
    def insert(x,d):
        v,j=x
        if j>d:
            return v,j-1
        if d not in lifts:
            lifts[d]=map_debruijn(arg,lambda h,_: (h[0],h[1]+d))
        return add(v+(("A",intern(b)),),lifts[d])
    return add(w+(("R",intern(b)),),map_debruijn(body,insert))

def check(H,K,n,side):
    target=single_path(H)
    assert target=="01001101"
    assert at(H,target[:-2])==pair(K,"x")
    if side==0:
        body=edit(H,target[:-2],"w")
        g=(bind("w",body),pair(K,"x"))
        red=""
    else:
        red=target[:-3]
        assert at(H,red)==(0,pair(K,"x"))
        # The second index 1 is w under the pair binder.
        g=edit(H,red,(((1,pair(K,1)),),"x"))
    slot=single_path(g)
    assert contract(g,red)==H
    S=bind("x",g)
    Sstar=bind("x",H)
    assert contract(S,"0"+red)==Sstar
    first=app(D,D,S)
    tgt=target*n+"1"  # follow also into the surviving terminal flag
    table.clear()
    answer=None
    seen_set=None
    for late in (False,True):
        t=first
        l=numbered(t)
        trace=[]
        def fire(p):
            nonlocal l,t
            trace.append((p,at(t,p)[0][0]))
            t=contract(t,p)
            l=beta(l,p)
        if not late:
            fire("10"+red)
        root=""
        split=[]
        for _ in range(n):
            for _ in range(3):
                fire(root+head(at(t,root)))
            if late:
                split.append(root+red)
            root+=slot if late else target
        if late:
            fire(root+"10"+red)
            for p in reversed(split):
                fire(p)
        assert erase(l)==t
        assert at(t,target*n)==app(D,D,Sstar)
        if answer is not None:
            assert l==answer
        answer=l
        # The argument of the long list application has width zero.
        # Only V, the pair after a, and its final x are charged.
        units=[1,0,1,1]*n+[0]
        u=tgt
        seen=set()
        for p,m in reversed(trace):
            u,units=reverse_step(p,m,u,units)
            j=0
            for k in units:
                if k>1:
                    seen.add((j,j+k))
                j+=k
        assert sum(units)==3*n
        sets=[{(3*j+b,3*j+b+2) for j in range(n)} for b in (0,1)]
        assert not sets[1-side]&seen
        if late:
            assert sets[side]<=seen
            assert not seen_set&sets[side]
        seen_set=seen
    return n

def main():
    # Keep the actual four right edges, replacing inert subterms by names for the long cases.
    small=app("constant",bind("a",app("spine",("a",pair("key","x")),"end")),"terminal")
    for mode,c,k,lens in [("whole",H,KEY,[1,2,4,8]),("reduced",small,"key",[1,2,3,7,13,22,32])]:
        total=sum(check(c,k,n,b) for n in lens for b in (0,1))
        print(mode,lens,total,"opposed groups, both orders matched full histories")
if __name__=="__main__":
    main()
