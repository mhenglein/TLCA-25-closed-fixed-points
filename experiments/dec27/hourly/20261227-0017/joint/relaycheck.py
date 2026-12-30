"""Small independent checks on the closed B2 relay, without expanding the installed list."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"20261226-2316/phase"))
from phase import advance, bare, decorate, app, bind, pi, sigma, head, get, graph, positions
from phase import paths
from walk_words import binder
Z,Y="ARRRRRAA","ARRARRAA"
tiles=("RR","RRA","AA","AR")
# Verify the rotation and k=5 tiling argument on all cyclic periods up to 9.
def tile(w):
    return ["RR","AA","AR","RR"] if w==Z else ["RRA","AA","RRA"]
for n in range(1,10):
    for seq in product((Z,Y),repeat=n):
        word="".join(seq)
        code=[s for w in seq for s in tile(w)]
        assert all(w in tiles for w in code)
        assert "".join(code)==word[-4:]+word[:-4]
        c=code*5
        chunks=["".join(c[i:i+5]) for i in range(0,len(c),5)]
        assert 10<=min(map(len,chunks)) and sum(map(len,chunks))==40*n
print('period rotations and 5-token cuts',2**10-2)
def split(w):
    return tuple((c,split(v)) for c,v in (a for a in w if isinstance(a,tuple)))
def box(c,w):return ((c,w),)
def layer(w):
    def chain(p,w):
        for k in reversed(p):w=box(k,w)
        return w
    return sum((chain(s,w) for s in tiles),())+w
def atom(w,s):
    if not s:return (w,)
    return tuple(r for c,v in w if c==s[0] for r in atom(v,s[1:]))
def tree(w):
    return any(atom(v,"RRRAA") and atom(v,"ARRAA") for v in atom(w,"ARR"))
# Shape on the two actual new K roots, using a closed finite filler.
def check(n):
    def N(m,x):
        if not m:return x
        y=N(m-1,x)
        return app(y,pi,y)
    # A neutral binary frame that does no work and never touches its operand.
    D=bind("p",("p","p"))
    frame=lambda z: app(D,D,z)
    K=bind("m s",app("m","s",frame(app(N(n,"s"),sigma,N(n,"s")))))
    x=app(K,sigma,K)
    t=decorate(x)
    r=get(t,"1")[0][-1]
    nodes=dict(positions(x))
    for pos,u in nodes.items():
        if isinstance(u,int):binder(nodes,pos)
    for _ in range(4):t,_=advance(t,{head(bare(t))})
    expected=box("A",box("R",()))
    for _ in range(n):
        sites=[p for p,u in positions(bare(t)) if u==app(K,pi,K)]
        for _ in range(4):
            t,_=advance(t,{s+head(bare(get(t,s))) for s in sites})
        expected=layer(expected)
    assert bare(t)==frame(x)
    for p in ["100","11"]:
        assert split(get(t,p)[0])==expected
    w=get(t,"11")[0]
    # Check every concatenation of at most n tiles at the ORIGINAL right binder.
    allp={v for v,c in paths(w) if c==r}
    assert all("".join(seq) in allp for i in range(n+1) for seq in product(tiles,repeat=i))
    assert not tree(expected)
    print("relay",n,"right-origin paths",len(allp),"depth",max(map(len,allp)),flush=True)
for n in range(4):check(n)
