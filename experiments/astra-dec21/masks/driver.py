"""Finite stress tests of the first-marker argument, using recognize.py.
This tests actual full beta contractions at every enumerated node.
The proof that the grammar covers all finite reductions is in left.md.
"""
from recognize import X,app,lam,isapp,islam,shift,steps,graph,closed
I=lam(1,0)
K=lam(2,1)
delta=lam(1,app(0,0))
O=app(delta,delta)
W=lam(2,app(1,1,0))
B=lam(1,app(0,K,lam(1,app(0,0,0))))
assert closed(B) and not list(steps(B))
def insert(t,q,depth=0):
    if t==X:
        return shift(q,depth)
    if isapp(t):
        return app(insert(t[1],q,depth),insert(t[2],q,depth))
    if islam(t):
        return lam(1,insert(t[1],q,depth+1))
    return t
def make(m,t):
    D=lam(3,insert(m,app(0,B,t,0)))
    s=app(D,B,t,D)
    assert closed(s)
    u=s
    for _ in range(3):
        u=next(steps(u))   # preorder, root, then operator
    assert u==insert(m,s)
    return s
def first(t,visible,path=()):
    if t==B:
        return path
    if islam(t) or isapp(t):
        p=first(t[1],visible,path+(1,))
        if p is not None:
            return p
    if isapp(t) and not (visible and t[1]==O):
        return first(t[2],visible,path+(2,))
    return None
def read(t,visible):
    p=first(t,visible)
    if p is None or p[-2:]!=(1,2):
        return None
    h=t
    for i in p[:-2]:
        h=h[i]
    if type(h[1][1]) is not int:
        return None
    return h[2]
def scan(m,t,visible,limit):
    allowed=graph(t)
    start=make(m,t)
    seen=set()
    frontier={start}
    for _ in range(limit+1):
        for u in frontier:
            assert read(u,visible) in allowed
        seen.update(frontier)
        frontier={v for u in frontier for v in steps(u)} - seen
    return seen
def tests():
    examples=[
      ("earlier than a false marker in a hidden operand",app(O,app(X,B)),False),
      ("duplication while preparing a call",app(O,app(delta,app(X,B))),False),
      ("erasure of only some calls",app(O,app(K,X,app(X,B))),False),
      ("moving loop and binder reductions",app(W,W,app(X,B)),False),
      ("visible below a binder, earlier decoy in Omega",app(O,B,lam(1,app(0,app(X,0,B)))),True),
      ("visible outside the first Omega argument",app(O,B,X),True),
    ]
    tags=(app(I,B),app(I,K))
    assert graph(tags[0]).isdisjoint(graph(tags[1]))
    for name,m,visible in examples:
        a,b=[scan(m,t,visible,7) for t in tags]
        assert a.isdisjoint(b)
        print(name,len(a),len(b))
    assert read(make(app(O,B,X),I),False) is None
    print("negative control: the unfiltered first marker can be a decoy")
if __name__=='__main__':
    tests()
