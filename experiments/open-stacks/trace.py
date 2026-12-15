"""Direct packet and stack checks in de Bruijn syntax. No random input."""
from collections import Counter
import json
from pathlib import Path
import runpy


root = Path(__file__).resolve().parents[2]
lab = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, J, O, need, one, code, head, replay = (
    lab[k] for k in ("app", "lam", "I", "K", "J", "omega", "need",
                     "one", "code", "head", "replay"))
lift = lab["old"]["lift"]
S = lam(3, app(2, 0, app(1, 0)))
W = lam(3, app(0, app(1, S), app(1, K), app(1, I),
               app(2, 2, (app(3, 3, (app(3, app(1, 0)),)),)),
               app(2, 2, I), app(2, 2)))
D = lam(2, app(0, app(1, 1)))
core = app(D, D)
R = lam(2, app(0, J, 1))
T = lam(2, app(1, 1, 0))
N = app(O, app(W, W))
A = (app(0, app(T, T), N),)
right = lam(2, 0)


def pair(a, b):
    return (app(0, lift(a, 1), lift(b, 1)),)


def wrap(w):
    return (app(0, lam(2, app(1, lift(w, 3)))),)


def loop(t):
    return app(T, T, t)


F = (wrap(loop(pair(N, app(0, A)))),)


def half(a, q, growth=core):
    rec = app(3, 3, I, R, q)
    return lam(3, app(1, (app(1, rec),), app(1, W, W, growth, lift(a, 3))))


def seed(v):
    return app(v, v, I)


def exposed(t, f):
    q = code(f)
    v = half(t, q)
    p = seed(v)
    step = one(one(p, (0,)), ())
    # Expose W W before the discard, retaining the other branch.
    alt = one(step, (0, 1, 0, 0, 0))
    need(alt[0][1][0][0] == app(W, W), "missing generator")
    step = one(one(step, (0, 0)), (0,))
    need(step == (app(0, lift(app(p, R, q), 1)),), "unfold")
    term = app(step, R, q)
    restored, n = replay(head(term, 4), f, (0,))
    need(restored == app(f, app(p, R, q)), "fixedness")
    return 4+4+n


def inline(t, env, k=0):
    if not env:
        return t
    if isinstance(t, int):
        if t < k:
            return t
        if t-k >= len(env):
            return t-len(env)
        return lift(inline(*env[t-k]), k)
    return tuple(inline(a, env, k+(len(t) == 1)) for a in t)


def observe(t, slot, how_many):
    """Stop after the specified count of completed pushes at one slot."""
    env, stack, visits, pushes = (), [], [], []
    hits = 0
    for time in range(100000):
        if isinstance(t, int):
            visits.append("lookup")
            need(t < len(env), "unexpected rigid head")
            t, env = env[t]
        elif len(t) == 2:
            visits.append("push")
            stack.append(((t[1], env), time))
            t = t[0]
        else:
            visits.append("pop")
            need(stack, "unexpected display")
            arg, start = stack.pop()
            h = len(stack)
            pushes.append((start, h, time-start+1, inline(*arg)))
            if h == slot:
                hits += 1
                if hits == how_many:
                    return visits, pushes
            t, env = t[0], (arg,)+env
    raise AssertionError("UNKNOWN at finite cap")


def packet_comparison(rounds):
    q = code(I)
    nested = seed(half(0, q))
    larger = one(core, ())
    left, other = half(K, q), half(nested, q, larger)
    a = app(seed(left), R, q)
    b = app(seed(other), R, q)
    x, p = observe(a, 3, rounds)
    y, r = observe(b, 3, rounds)
    need(x == y and len(p) == len(r), "control words differ")
    tally = Counter()
    for (s, h, n, v), (s1, h1, n1, w) in zip(p, r):
        need((s, h, n) == (s1, h1, n1), "frame mismatch")
        if v == w:
            tally["same"] += 1
        elif (v, w) == (left, other):
            need(h == 3, "self push outside slot 3")
            tally["halves"] += 1
            tally["longest_half"] = max(tally["longest_half"], n)
        elif (v, w) == (a, b):
            tally["packets"] += 1
        elif n == 3 and h == 2:
            need((v, w) == ((app(R, a),), (app(R, lift(b, 1)),)), "discard binder")
            tally["binders"] += 1
        else:
            need(n == 6 and h == 1, "unexpected changed operand")
            tally["discards"] += 1
    need(tally["longest_half"] > 6 and tally["discards"], "no exceptions tested")
    return dict(visits=len(x), completed=len(p), **tally)


def bottom(t, n=28):
    visits, all_pushes = observe(t, 0, n)
    pushes = [(span, a) for _, i, span, a in all_pushes if i == 0]
    # Allow a finite initial prefix from exterior applications.
    last = pushes[-20:]
    spans = [r for r, _ in last]
    need(spans == list(range(spans[0], spans[0]+len(last))) and spans[0] >= 4,
         "return lengths")
    need(all(q == last[0][1] for _, q in last), "unstable slot")
    return last[0][1], len(visits)


def layers(n):
    layers = [0]
    for _ in range(n):
        layers.append(app(F, layers[-1]))
    metrics = []
    for i in range(1, n+1):
        a = app(layers[i], A)
        history = []
        for j in reversed(range(i)):
            data = pair(N, app(layers[j], A))
            need(head(a, 5) == loop(loop(data)), "two loops")
            first, p = bottom(a)
            second, q = bottom(first)
            need((first, second) == (loop(data), data), "wrong open operands")
            a = head(app(second, right), 3)
            need(a == app(layers[j], A), "projection")
            history.append(p+q)
        need(a == app(0, A), "fresh variable")
        metrics.append([i, sum(history)])
    need(head(app(wrap(0), A), 4) == loop(0), "split head")
    return metrics


def tests():
    need(not any(lab["redex"](v) for _, v in lab["walk"](W)), "normal W")
    control = observe(loop(0), 0, 30)[1]
    need([(r, x) for _, h, r, x in control if h == 0] ==
         [(4+j, 0) for j in range(30)], "loop")
    return dict(unfold=[exposed(x, f) for x in [I, 0, seed(half(K, code(I)))]
                        for f in [I, F]], packets=packet_comparison(40),
                readings=layers(6))


if __name__ == "__main__":
    r = tests()
    need(r == json.loads((root/"results/open-stacks/trace.json").read_text()),
         "changed output")
    print("PASS", r)
