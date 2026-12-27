"""Finite delivered front. Check literal masked suffix and the ordered equations.
Use m=1 to keep explicit images small. No controller execution. Do not count
the dummy guest's hidden seed as a visible exposure.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'delay'))
import variant3 as c
from useful import nodes
c.m=1
c.Z=c.bind('z d s',c.app('z','z',c.H('d'),'s'))
def omit(tree,path):
    if not path:return ((), 'inert')
    w,children=tree
    i=int(path[0])
    return w,tuple(omit(u,path[1:]) if i==j else u for j,u in enumerate(children))
def image(word,table):
    out=[]
    for u in word:
        if isinstance(u,int):out.extend(table[u])
        else:out.append((u[0],image(u[1],table)))
    return tuple(out)
def number(tree):return [w for p,w in nodes(tree)]
def mask(t):
    assert c.old.startswith('0100') and not c.guest.startswith('0100')
    return omit(c.sub(t,'01'),'00')
def plain(t):return c.bare(mask(t))
def close(row,k): # row is at layer k
    for _ in range(2-k):row=c.both(row,[c.guest])
    return row
def run():
    x=c.decorate(c.y(0))
    t0,_=c.act(x,0)
    au=c.sub(t0,c.old);bu=c.both(x,[c.arg])
    assert c.bare(au)==c.bare(bu)==c.y(1)
    alpha,beta=number(au),number(bu)
    fresh=c.decorate(c.y(1))
    layers=[t0]
    for s in [1,2]:
        t,_=c.act(fresh,s)
        layers.append(t)
        fresh=c.sub(t,c.old)
    assert len({c.count(plain(t)) for t in layers})==3
    rows=[close(t,s) for s,t in enumerate(layers)]
    assert plain(rows[0])==plain(rows[1])==plain(rows[2])
    assert plain(layers[0])!=plain(rows[0])
    v=number(mask(rows[0]))
    for j in [1,2]:
        w=number(mask(rows[j]))
        assert len(w)==len(v)
        assert all(image(a,beta)==b for a,b in zip(w,v))
        nxt=[image(a,alpha) for a in w]
        assert nxt!=v
        print('layer',j,'masked words',len(v),'matched, swapped labeling rejected')
        v=nxt
    # Compare applying the outer reduction under the old supplied stack
    # with executing it after the inner expansion, decorated words included.
    left=c.both(layers[1],[c.guest])
    left,_=c.act(left,2,c.old)
    right,_=c.act(layers[1],2,c.old)
    assert plain(right)!=plain(rows[1])
    right=c.both(right,[c.guest])
    assert left==right
    assert mask(left)==mask(rows[1])
    assert mask(c.sub(left,c.old))==mask(rows[2])
    print("disjoint extension in both orders, identical labeled outputs")
if __name__=='__main__':run()
