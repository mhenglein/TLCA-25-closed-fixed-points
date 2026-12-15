"""Finite beta checks for the rate-transfer note. No random input."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
pr = runpy.run_path(str(root/"experiments/regular-separation/probe.py"))
app, lam, walk, redex, one, need = (pr[n] for n in
    ("app", "lam", "walk", "redex", "one", "need"))
O, I, K = (pr[n] for n in ("omega", "I", "K"))
lift = pr["old"]["lift"]


class Trace:
    def __init__(self):
        self.steps = 0

    def step(self, t, path):
        self.steps += 1
        return one(t, path)

    def head(self, t, n):
        for _ in range(n):
            q, path = t, ()
            while not redex(q):
                need(isinstance(q, tuple) and len(q) == 2, "no head step")
                path, q = path+(0,), q[0]
            t = self.step(t, path)
        return t

    def until(self, t, u, bound=32):
        for n in range(bound + 1):
            if t == u:
                return n
            if n != bound:
                t = self.head(t, 1)
        raise AssertionError("target was not on the head path")


    def parallel(self, t, paths):
        need(len(set(paths)) == len(paths), "duplicate selection")
        need(set(paths) <= {p for p, a in walk(t) if redex(a)}, "not a parallel round")
        for p in sorted(paths, key=len, reverse=True):
            t = self.step(t, p)
        return t


def packet(*args):
    return lam(1, app(0, *(lift(a, 1) for a in args)))


def advance(a):
    return lam(1, app(lift(a, 1), app(0, I)))


def rep(f, x, count):
    for _ in range(count):
        x = app(f, x)
    return x


def layer(v):
    return lam(1, app(0, lift(v, 1)))


def controller(m, power):
    fields = list(range(m, 0, -1))
    s = lam(m+2, packet(m+1, *fields[1:], rep(m+1, m, power), app(0, I)))
    d = lam(2, app(1, 1, app(0, s)))
    return d, s


B = lam(2, app(0, 1))


def slow(h):
    half = lam(h+1, app(0, app(1, *([I]*(h-1)), 1)))
    return app(half, *([I]*(h-1)), half)


def test_blocks(run):
    checks = 0
    for m, power in product(range(1, 5), range(4)):
        d, s = controller(m, power)
        need(not any(redex(u) for _, u in walk(d)), "normal state controller")
        values = [app(O, slow(i+1)) for i in range(m)]
        term = packet(B, *values, 0)
        for i in range(1, 2*m+2):
            term = app(term, s)
            stop = run.head(term, (m+3)*i)
            # Read the rotation independently by initial location and complete wraps.
            wanted = [rep(B, values[(k+i) % m], power*((k+i)//m)) for k in range(m)]
            need(stop == packet(B, *wanted, app(0, *([I]*i))), "rotation")
            checks += 1
    return checks


def test_join(run, n, h):
    # Build the upper bound from the proof at C=B with a slow input X.
    x = slow(h)
    d, s = controller(1, 1)
    a = lam(1, app(d, d, packet(B, x, 0)))
    # Free f at index 0. Each use under two binders is shifted by two.
    half = lam(2, app(2, app(1, 1, advance(0))))
    source = app(half, half, a)
    body = source
    # On a head descent ignore f itself and continue in its argument.
    arg = a
    for _ in range(n):
        branch = run.head(body, 2)
        arg = advance(arg)
        need(branch == app(0, app(half, half, arg)), "visible time")
        body = branch[1]

    left = source
    payload = next(p for p, w in walk(left) if w == x)
    seed = (0,)
    apps = []
    for j in range(n*h):
        # Unique active contraction in the originally supplied X.
        path = next(p for p, w in walk(left)
                    if p[:len(payload)] == payload and redex(w))
        work = [path]
        if j < n:
            apps.append(seed[:-1])
            work.append(seed)
            seed += (0, 1, 0)
        left = run.parallel(left, work)
    left = run.parallel(left, apps)
    # At this point the last argument is g^n(A') with X' displayed n layers deep.
    w = x
    for _ in range(n):
        w = layer(w)
    fresh = lam(1, app(d, d, packet(B, w, 0)))
    for _ in range(n):
        fresh = advance(fresh)
    need(left == rep(0, app(half, half, fresh), n), "pending arguments")
    gate = (1,)*(n+1)
    left = run.parallel(left, [gate+(0,)+(0, 0)*i for i in range(n)])
    # Right path starts with n outside layers and advances the entire state.
    raw = rep(0, source, n)
    start = gate+(0,)
    right = raw
    for _ in range(n):
        right = run.step(right, start+(0,))
        right = run.step(right, start)
    # In the final state, first expose the triple and then develop the B applications.
    for _ in range(4*n):
        state = right
        pos = start+(1,)
        for i in pos:
            state = state[i]
        while not redex(state):
            state = state[0]
            pos += (0,)
        right = run.step(right, pos)
    # Entry x in [B,x,z], skipping J, tuple binder and two applications.
    inner = start+(1, 0, 0, 1)
    right = run.parallel(right, [inner+(1,)*i for i in range(n)])
    need(left == right, "two paths do not meet")
    return max(n,n*h)+2

def test_reader(run):
    # F=B. H(x)=x I reads one B layer. Use Q I convertible to B.
    q = lam(1, B)
    l = lam(6, app(4, I, app(1, 0)))
    k = lam(2, app(1, l, q, app(1, 1), advance(0)))
    need(not any(redex(a) for _, a in walk(k)), "K is normal")
    seen = []
    for state in [0, I, O]:
        for n in range(6):
            call = app(k, k, state)
            term = app(call, *([I]*n))
            final = state
            for _ in range(n):
                final = advance(final)
            seen.append(run.until(term, app(k, k, final), 120))
            run.until(app(k, k, final), layer(app(k, k, advance(final))))
    return seen


def finite():
    # Equality after synchronous updates. Compare a direct product-graph
    # test with equality at one fixed depth, and check the induced action.
    tables, pairs = 0, 0
    for m in range(1, 6):
        for f in product(range(m), repeat=m):
            def later(x):
                for _ in range(m):
                    x = f[x]
                return x
            tables += 1
            for x, y in product(range(m), repeat=2):
                p, q, seen = x, y, set()
                while p != q and (p, q) not in seen:
                    seen.add((p, q))
                    p, q = f[p], f[q]
                need((p == q) == (later(x) == later(y)), "synchronous kernel")
                pairs += 1
            image = {later(x) for x in range(m)}
            need(len({f[x] for x in image}) == len(image), "permutation")
            need(all(later(f[x]) == f[later(x)] for x in range(m)), "action")
            need({x for x in image if f[x] == x} ==
                 {x for x in range(m) if f[x] == x}, "fixed classes")
    return tables, pairs


def check():
    run = Trace()
    rotations = test_blocks(run)
    prices = [[test_join(run, n, h) for n in range(1, 6)] for h in range(1, 6)]
    terminals = test_reader(run)
    tables, pairs = finite()
    return {"rotations": rotations, "charged_rounds": prices, "terminal_times": terminals,
            "contractions": run.steps, "maps": tables, "pairs": pairs}


if __name__ == "__main__":
    answer = check()
    print(json.dumps(answer, sort_keys=True))
    need(answer == json.loads((root/"results/rate-transfer/trace.json").read_text()),
         "changed result")
