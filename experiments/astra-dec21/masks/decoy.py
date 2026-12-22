"""A transient marker generated even before the first free z.
Control for the two-history proof. All comparisons are de Bruijn syntax.
"""
from recognize import app, lam, X, visit, steps, closed, head
from driver import K, I, O, delta
import driver
# P = lambda s d k. k (s s d k) (d d)
P=lam(3,app(0,app(2,2,1,0),app(1,1)))
U=app(P,P,delta,K)
def has(t,sub):
    return any(s==sub for _,s in visit(t))
def step(t):
    return next(steps(t))
def advance(t,k):
    for _ in range(k):
        t=step(t)
    return t
def scan(t,limit):
    seen=set()
    frontier={t}
    for depth in range(limit+1):
        for r in frontier:
            u=r
            for n in range(500):
                if u==t:
                    break
                u=step(u)
            else:
                raise RuntimeError("UNKNOWN: head return exceeded bound")
        seen.update(frontier)
        frontier={v for u in frontier for v in steps(u)} - seen
    return len(seen)
if __name__=='__main__':
    assert closed(U) and not has(U,O) and len(list(steps(U)))==1
    assert advance(U,3)==app(K,U,O)
    assert advance(U,5)==U
    print('U ->3 K U Omega ->2 U, single initial redex, no initial Omega')
    print('full-reduction states through depth 10 returning via head',scan(U,10))
    driver.B=O
    for m in (app(U,X),app(U,app(X,O))):
        x=driver.make(m,I)
        assert driver.read(x,False)==I
        y=advance(x,3)
        assert driver.read(y,False)==I
        y=advance(y,3)
        assert driver.read(y,False)!=I
        assert driver.read(advance(y,2),False)==I
        print('at head depths 3, 6, 8 the first-Omega tag test passes, fails, passes')
