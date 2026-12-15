"""Finite beta checks for the orbit-returns note. No random input."""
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


def packet(*args):
    return lam(1, app(0, *(lift(a, 1) for a in args)))


def advance(a):
    return lam(1, app(lift(a, 1), app(0, I)))


def seed(run, h, tag, f):
    # D = lambda [h-1 dummy binders] r q. q I (r I...r q)(r I...r tag)
    # tag and q are closed normal programs receiving I and two arguments.
    chain = app(1, *([I]*(h-1)), 1)
    half = lam(h+1, app(0, I, app(chain, 0), app(chain, tag)))
    r = app(half, *([I]*(h-1)), half)
    current = r
    for _ in range(h):
        positions = [p for p, u in walk(current) if redex(u)]
        need(len(positions) == 1 and len(current) == 2, "pending state")
        current = run.step(current, positions[0])
    want = lam(1, app(0, I, app(r, 0), app(r, tag)))
    need(current == want, "last marked step")
    value = app(r, f)
    read = run.head(value, h+1)
    need(read == app(f, I, value, app(r, tag)), "reading")
    # f is the program for a literal one-layer prefix.
    run.until(read, packet(I, value))
    return r


def seeds(run):
    f = lam(3, packet(I, 1))
    for h in range(1, 13):
        for target in (I, K, O, app(O, O)):
            # Protect every application in target by a variable.
            tag = lam(3, lift(pr["delayed"](target), 2))
            r = seed(run, h, tag, f)
            out = run.head(app(r, tag), h+4)
            # Develop the inserted identities in the argument tree first.
            while out != target:
                positions = [p for p,u in walk(out) if redex(u) and u[0] == I]
                need(positions, "tag reconstruction")
                out = run.step(out, max(positions, key=len))
    return 48


def controls(run):
    # One stream layer, with the classifier left free and never evaluated.
    # Test that exact syntactic shift and interpolation hold also at zeros.
    controller = lam(3, packet(2, app(2, 1), app(0, I)))
    d = lam(2, app(1, 1, app(0, controller)))
    states = []
    count = 0
    for c, x in product((I, K, O), (I, O, app(O, K))):
        def state(y):
            return lam(1, app(d, d, packet(c, y, 0)))
        a = state(x)
        b = state(app(c, x))
        # A(c,x) and g(A(c,c x)) join under one binder.
        left = run.step(a, (0, 0))
        left = run.step(left, (0,))
        right = run.step(advance(b), (0,))
        for _ in range(4):
            z, pos = left[0][1], (0, 1)
            while not redex(z):
                pos += (0,)
                z = z[0]
            left = run.step(left, pos)
        need(left == right, "shift join")
        states.append(a)
        s = lam(2, packet(app(2, 0), app(1, 1, advance(0))))
        run.until(app(s, s, a), packet(app(0, a), app(s, s, advance(a))))
        count += 1
    for a, b in zip(states, reversed(states)):
        for selector, result in ((K,a), (lam(2,0),b)):
            arg = lam(1, app(selector, app(a, 0), app(b, 0)))
            for _ in range(3):
                p, t = (0,), arg[0]
                while not redex(t):
                    t, p = t[0], p+(0,)
                arg = run.step(arg, p)
            need(arg == result, "interpolation at a projection")
            count += 1
    return count


def cancel_offsets(run):
    # Apply to lambda v_1...v_r.z. Two distinct open names stand for
    # the state and for z. Head reduction must stop at the state.
    checks = 0
    for r, d in product(range(1, 9), range(6)):
        left = 0
        for _ in range(r+d):
            left = advance(left)
        left = run.head(app(left, lam(r, r+1)), r+d)
        value = left[1]
        for _ in range(r):
            value = run.head(value, 1)
        expected = app(1, *([I]*d)) if d else 1
        need(app(left[0], value) == app(0, expected), "offset cancellation")
        checks += 1
    return checks


def graphs():
    # Test arbitrary finite state transitions, including transient
    # predecessors that are impossible for the literal g. Compare a
    # guard for periodic states against indiscriminate acceptance.
    tables = cases = extra = 0
    for size in range(1, 5):
        for f in product(range(size), repeat=size):
            tables += 1
            def advance_state(i, n):
                for _ in range(n):
                    i = f[i]
                return i
            periodic = {advance_state(x, size) for x in range(size)}
            def stream_equal(i, j, accept):
                for _ in range(size+1):
                    if i == j:
                        return True
                    if (i in accept) != (j in accept):
                        return False
                    i, j = f[i], f[j]
                return False
            for x in range(size):
                for n in range(1, size+1):
                    y = advance_state(x, n)
                    test = (x in periodic and stream_equal(x,y,periodic))
                    need(test == (x == y), "exact positive return")
                    if x != y and stream_equal(x, y, set(range(size))):
                        extra += 1
                    cases += 1
    need(extra > 0, "negative control for indiscriminate acceptance")
    return tables, cases, extra


def depths():
    # Infinite injective rays y |-> y+1. A shifted code (x,k) has
    # advanced last field k+i and stored value x+i. Check by direct
    # enumeration of meetings with time-zero image codes.
    hits = misses = 0
    for x,k in product(range(10), repeat=2):
        hit = any(k+i == j and x+i == y+1+j
                  for i in range(4) for j in range(14) for y in range(11))
        need(hit == (k < x), "ray depth")
        hits += int(hit)
        misses += int(not hit)
    return hits, misses


def check():
    run = Trace()
    samples = seeds(run)
    checks = controls(run)
    offsets = cancel_offsets(run)
    tables, periods, false = graphs()
    hit, miss = depths()
    return {"offset_tests": offsets, "delayed_seeds": samples, "state_and_stream_checks": checks,
            "contractions": run.steps, "finite_graphs": tables,
            "period_tests": periods, "false_returns_with_all_states_accepted": false,
            "ray_hits": hit, "ray_misses": miss}


if __name__ == "__main__":
    answer = check()
    print(json.dumps(answer, sort_keys=True))
    need(answer == json.loads((root/"results/orbit-returns/trace.json").read_text()),
         "changed result")
