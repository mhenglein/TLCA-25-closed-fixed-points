"""Move a cut, replay the choices and check nested parallel rounds."""
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
m = runpy.run_path(str(root / "experiments/exceptional-feedback/trace.py"))
app, lam, I, O, K, stage, get, hp, subst, lift, one, need, redex = (
    m[k] for k in ("app", "lam", "I", "O", "K", "stage", "get", "hp",
                   "subst", "lift", "one", "need", "redex"))
# One concrete list. Only its syntax and the stage substitutions are used.
A = (stage(O, app(1, 0)),)
B = lam(2, app(0, 1))
C = (stage(O, app(0, 1)),)
g = (app(B, app(A, 0)),)
payload = (0, 0, 1)
steps = rounds = 0


def develop(t, paths):
    global steps, rounds
    need(paths and len(set(paths)) == len(paths), "empty or repeated redex")
    need(all(redex(get(t, p)) for p in paths), "new redex in this round")
    for p in sorted(paths, key=len, reverse=True):
        # Each contraction checks de Bruijn substitution against fresh names.
        t = one(t, p)
        steps += 1
    rounds += 1
    return t


def contract(t, path=()):
    return develop(t, [path])


def head(t, path=()):
    return contract(t, hp(t, path))


def apply(u, t):
    return subst(u[0], t)


def v(f, h):
    return lam(h+2, app(lift(f, h+2), app(1, *([I]*h), 1, 0)))


def word(u, h, t):
    return app(u, *([I]*h), u, t)


def check_cut(h, t):
    var = v(0, h)
    u = x = word(var, h, t)
    for _ in range(h+2):
        u = head(u)
    need(u == app(0, x), "open choice equation")
    body = (0,)*(h+2)
    w = v(g, h)
    need(subst(var, g) == w, "open specialization")
    r = contract(contract(w, body), body)
    r = contract(r, body + (0, 1))
    call = app(2, *([I]*h), 2, 1)
    need(r == lam(h+3, app(0, apply(A, call))), "stage controller")
    lifted = contract(app(A, word(r, h, t)))
    need(get(lifted, payload) == app(word(r, h, t), 0), "transferred tag")
    return lifted


def delay(h, x, k):
    pre = rounds
    current = x
    tag_positions = []
    call = payload + (0,)
    for _ in range(k):
        for _ in range(h+1):
            current = head(current, call)
        need(redex(get(current, call)), "absent tag redex")
        tag_positions.append(call)
        # lambda x v.v H( ... x ) is about to receive its tag.
        call = call + (0, 0, 0, 1) + payload + (0,)
    current = develop(current, tag_positions)
    below = payload
    observers = []
    for _ in range(k):
        observers.append(below)
        below = below + (0, 0, 1) + payload
    current = develop(current, observers)
    target = x
    for _ in range(k):
        target = apply(C, target)
    need(current == target, "wrong transfer of tags through the cut")
    need(rounds - pre == k*(h+1)+2, "clock")
    return rounds - pre


def edit_check():
    # Two inert terms open in the observation name, at successive stages.
    n = 0
    for z in (I, O):
        for y in (I, K, O):
            u = stage(z, app(0, y))
            w = stage(z, app(0, K))
            for _ in range(8):
                u, w = head(u, (0,)), head(w, (0,))
            q = (0, 1, 0, 0, 1)
            need(get(u, q) == app(0, y) and get(w, q) == app(0, K), "origin")
            need(get(u, payload) == get(w, payload), "other item changed")
            for _ in range(8):
                u, w = head(u, (0, 1, 0)), head(w, (0, 1, 0))
            q2 = (0, 1, 0, 1, 0, 0, 1)
            need(get(u, q2) == app(0, y) and get(w, q2) == app(0, K), "next origin")
            need(get(u, q) == get(w, q), "other payload changed")
            n += 1
    return n


def test():
    s = contract(app(A, app(B, 0)))
    need(head(head(s, payload), payload) == contract(app(C, 0)), "open split")
    cases = []
    for h in (0, 1, 3, 7):
        for t in (K, app(I, O)):
            x = check_cut(h, t)
            cases.append([h+1, *[delay(h, x, k) for k in (1, 2, 4)]])
    edits = edit_check()
    return dict(costs=cases, edits=edits, contractions=steps, rounds=rounds)


if __name__ == "__main__":
    result = test()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/moving-cut/trace.json"
    need(result == json.loads(out.read_text()), "result changed")
