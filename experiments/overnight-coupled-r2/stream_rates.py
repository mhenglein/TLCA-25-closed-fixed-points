"""Small literal beta joins for rational shifts in §50. Run python3 -B.

The rows use the constant-print fixture. Each surviving path is checked once
per level because the recursive inputs to the two fields agree literally.
This tests upper bounds only. It does not decide semantic freeness.
"""
from functools import lru_cache
from check import (ap, counts, fields, fst, head_path, i, ident, normal,
                   pair, parse, probes, snd, spine, step)
from shared_gate import enter
from single_gate import half, label

sides = (fst, snd)
field_source = " ".join(label(ident, "x", s) for s in sides)
f = parse("λx h.h " + field_source)
b = parse("λr x m.m x (r r (λh.h " + field_source + "))")
d = step(ap(half("base"), i))
p = ap(i,d,d,i)
gate = enter(p,2)


def setup():
    for name, point in probes(None,f):
        out = fields(point)
        assert any(fields(ap(f,t)) == out for t in head_path(point,24)), name
        counts["standard and diagonal probes"] += 1
    assert normal(d) and step(gate) == step(ap(f,p))
    assert enter(ap(b,b,p),2) == pair(p,ap(b,b,step(gate)))


def make(paid,width):
    def update(j):
        shift,slot = divmod(j+paid,width)
        a = f"z{slot}"
        for _ in range(shift):
            a = "(λm.m (q d d q) " + a + ")"
        return a

    regs = " ".join(update(j) for j in range(width))
    names = " ".join("z"+str(j) for j in range(width))
    child = "(q r r " + regs + " q)"
    code = " ".join(label("q",child,s) for s in sides)
    n = step(ap(parse(f"λd r {names} q h.h " + code),d))
    assert normal(n)
    return lambda a: ap(i,n,n,*a,i)


def front(u,n):
    for _ in range(n):
        u = pair(p,u)
    return u


def project(v,paid):
    q = len(v)
    return [front(v[(r+paid)%q],(r+paid)//q) for r in range(q)]


@lru_cache(maxsize=16)
def power(n):
    return p if n == 0 else step(ap(f,power(n-1)))


def exchange(u,old,new):
    if u == old:
        counts["leaves changed"] += 1
        return new
    return u if isinstance(u,int) else tuple(exchange(s,old,new) for s in u)


def prepare(u):
    return exchange(u,p,gate)


def advance(u):
    return exchange(u,gate,step(gate))


def observe(s,expanded):
    """Follow an actual right-hand stream from C(P) to the final left data."""
    t = ap(b,b,p)
    depth = 0
    for price in expanded:
        v,t = fields(t)
        assert price >= depth and v == power(depth)
        for _ in range(price-depth):
            v = advance(prepare(v))
        a,s = fields(s)
        assert a == v
        counts["aligned entries"] += 1
        depth += 1
    assert t == ap(b,b,power(depth))
    return t


def check(paid,q,depth):
    x = make(paid,q)
    v = [ap(b,b,p)]*q
    assert enter(x(v),q+3) == step(ap(f,x(project(v,paid))))
    rounds = (depth*paid+q-1)//q
    heights = [[] for _ in range(q)]
    for n in range(depth):
        # Only preliminary beta steps before the paid head.
        pending = enter(x(v),q+2)
        assert len(spine(pending)[1]) == 1 and pending[1] == i
        ready = prepare(pending)
        # All old P's are in the stream arguments. Charge their last
        # applications and the outside one in one inside-first round.
        applied = step(advance(ready))
        v = project([advance(prepare(t)) for t in v],paid)
        heights = [[rounds-n-1]*((j+paid)//q)+heights[(j+paid)%q]
                   for j in range(q)]
        assert applied == step(ap(f,x(v)))
        counts["paid openings"] += 1

    for _ in range(rounds-depth):
        v = [advance(prepare(t)) for t in v]
    for j,(t,h) in enumerate(zip(v,heights,strict=True)):
        assert len(h) == (j+depth*paid)//q
        tail = observe(t,h)
        for _ in range(rounds-len(h)):
            tail = advance(prepare(tail))
        for z in reversed(h):
            tail = pair(power(z),tail)
        assert tail == t
        counts["aligned streams"] += 1
    print("ratio",paid,q,"layers",depth,"charged rounds",rounds,
          "entry advances",heights)


def ordinary(paid,q,n):
    # Count all parallel rounds. During each head step on the controller,
    # simultaneously move every active P in the old stream data one step.
    forms = (p,step(p),gate)
    def go(u):
        if u in forms:
            counts["ordinary stream moves"] += 1
            return step(u)
        return u if isinstance(u,int) else tuple(go(t) for t in u)

    x = make(paid,q)
    v = [ap(b,b,p)] * q
    u = x(v)
    r = q+3
    total = max(j*r+3*(((n-j+1)*paid+q-1)//q-1) for j in range(1,n+1))
    # Record the first available round of each group of inserted entries.
    birth = [[] for _ in range(q)]
    for j in range(1,n+1):
        for _ in range(r):
            u = step(go(u))
            v = [go(t) for t in v]
        v = project(v,paid)
        birth = [[j*r]*((a+paid)//q)+birth[(a+paid)%q] for a in range(q)]
        assert u == step(ap(f,x(v)))
        u = x(v)
    # Overdevelopment at an old stream entry is also possible on the right.
    for _ in range(total-n*r):
        v = [go(t) for t in v]
    assert max(t+3*l for row in birth for l,t in enumerate(row)) == total
    for got,row in zip(v,birth,strict=True):
        right = ap(b,b,p)
        for j,t in enumerate(row):
            a,got = fields(got)
            b0,right = fields(right)
            assert b0 == power(j) and total-t >= 3*j
            for _ in range(total-t-3*j):
                b0 = go(b0)
            assert a == b0
        assert total >= 3*len(row)
        for _ in range(total-3*len(row)):
            right = go(right)
        assert got == right
        counts["matched ordinary schedules"] += 1
    print("all steps",paid,q,n,"rounds", total)


def arithmetic():
    # Newly exposed entry j has at least j rounds left. Also count
    # every beta round, including the q+2 preliminary steps.
    for q in range(1,7):
        for paid in (q,q+1,2*q+1):
            for n in range(1,13):
                h = (paid*n+q-1)//q
                delay = q+3
                total = max(j*delay+3*(((n-j+1)*paid+q-1)//q-1) for j in range(1,n+1))
                assert max(n*delay,3*h) <= total <= max(n*delay,3*h)+delay
                need = 0
                for r in range(q):
                    index = r
                    pos = 0
                    for j in range(n,0,-1):
                        shift,index = divmod(index+paid,q)
                        pos += shift
                        assert pos-1 <= h-j
                        need = max(need, j*delay + 3*(pos-1))
                        assert 3*(pos-1) <= total-j*delay
                        counts["schedule tests"] += 1
                    assert pos == (r+n*paid)//q
                assert need == total
    assert (3+1)//2 == 2 and 3 < 2*2  # batching two layers saves a round


if __name__ == "__main__":
    setup()
    for case in ((1,1,1),(2,1,2),(3,2,1),(3,2,2),(4,3,2),(5,2,1)):
        check(*case)
    arithmetic()
    for case in ((1,1,2),(2,1,2),(3,2,2),(4,3,2),(5,2,1)):
        ordinary(*case)
    print("PASS",dict(counts))
