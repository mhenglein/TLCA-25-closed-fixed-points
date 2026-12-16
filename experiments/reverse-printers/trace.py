"""Local open-index and charged-prefix checks for the reverse comparison."""
import json
from collections import Counter
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, code, one, walk, redex, need = (
    lib[k] for k in ("app", "lam", "code", "one", "walk", "redex", "need"))
I, J, zero, omega = (lib[k] for k in ("I", "J", "K", "omega"))
lift = lib["old"]["lift"]
counts = Counter()
half = lam(2, app(0, app(1, 1, 0)))
theta = app(half, half)
succ = lam(3, app(0, 2))
keep = lam(4, app(0, 3, 2))
G = (app(omega, 0),)  # sample closed program, no kernel assumption


def installed(m):
    return (app(omega, lift(m, 1)),)


Y = installed(omega)
D = app(omega, I)


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


E = (pair(Y, app(D, 0)),)


def layer(x):
    # Stages.lean with the observation variable a free at 0. Use
    # a nonnormal partner subprogram to check that we need not run it.
    partner = app(I, I)
    a = lam(5, app(4, 2, app(5, app(E, 2)),
                   app(4, app(succ, 2), 1, app(3, app(succ, 2)), 0)))
    b = lam(3, app(2, app(succ, 0), app(3, app(E, app(partner, 0))),
                   app(1, app(succ, 0)), app(1, 0)))

    def fix_f(a, g):
        return app(theta, (app(lift(a, 1), 0, lift(g, 1)),))

    g = app(theta, (app(lift(b, 1), fix_f(lift(a, 1), 0), 0),))
    return (app(fix_f(a, g), zero, app(0, lift(x, 1)), app(g, zero)),)


def eta(x):
    return (app(lift(x, 1), 0),)


def change(t, x):
    return (app(lift(x, 1), (app(1, app(0, keep, t)),)),)


def get(t, path):
    for i in path:
        t = t[i]
    return t


def develop(t, paths, group):
    need(paths and len(set(paths)) == len(paths), "empty or repeated")
    need(all(redex(get(t, p)) for p in paths), "new redex")
    for p in sorted(paths, key=len, reverse=True):
        t = one(t, p)
        counts[group + "_steps"] += 1
    counts[group + "_rounds"] += 1
    return t


def guard(tag):
    rr = app(0, 0)
    w = (layer(pair(app(G, change(tag, rr)), eta(rr))),)
    p = app(w, w)
    old = pair(app(G, change(tag, p)), eta(p))
    raw = layer(old)
    need(develop(p, [()], "first") == raw, "first binder")
    right = develop(eta(p), [(0, 0)], "eta")
    right = develop(right, [(0,)], "eta")
    need(right == raw, "eta did not restore layer")

    # The two head steps under the binder insert a changed observer.
    left = develop(change(tag, p), [(0, 0)], "change")
    left = develop(left, [(0,)], "change")
    marks = []
    for pos, n in walk(left):
        if redex(n) and isinstance(n[0][0], tuple) and len(n[0][0]) == 2:
            body = n[0][0]
            if isinstance(body[0], int) and body[1] == app(0, keep, tag):
                marks.append(pos)
    need(all(get(raw, r)[1] == get(left, r)[1] for r in marks), "payload")
    printed = [r for r in marks if get(left, r)[1][0] == E]
    need(len(printed) == 5 and len(marks) == 6, "wrong number of wrappers")
    left = develop(left, marks, "change")
    left = develop(left, [r + (1, 0, 0) for r in printed], "change")
    for op in ((1, 0), (1, 0, 0), (1, 0), (1,)):
        left = develop(left, [r + op for r in marks], "change")
    right = develop(right, [r + (1,) for r in printed], "eta")
    need(left == right, "failed at an open index")
    need(get(left, next(r for r in marks if r not in printed))[1] == old,
         "changed recursive call")
    counts["guard_cases"] += 1



def restore_pair(tag, x):
    # S_tag(x), binder indices under b are b=0, v=1, a=2.
    send = lam(3, app(3, 2, 1))
    psi = (app(1, (app(1, send, tag),)),)
    return (app(lift(x, 1), psi),)


def changed_successor(tag):
    rr = app(0, 0)
    w = (layer(pair(app(G, rr), restore_pair(tag, rr))),)
    p = app(w, w)
    old = pair(app(G, p), restore_pair(tag, p))
    right = develop(p, [()], "plain")
    need(right == layer(old), "changed template")
    left = develop(restore_pair(tag, p), [(0, 0)], "restore")
    left = develop(left, [(0,)], "restore")
    send = lam(3, app(3, 2, 1))
    marks = []
    for path, node in walk(left):
        if not redex(node):
            continue
        body = node[0][0]
        if (isinstance(body, tuple) and len(body) == 2 and isinstance(body[0], int)
                and body[1] == (app(1, send, tag),)):
            marks.append(path)
    printed = [r for r in marks if get(left, r)[1][0] == E]
    need(len(printed) == 5 and len(marks) == 6, "wrong new observers")
    left = develop(left, marks, "restore")
    left = develop(left, [r + (1, 0, 0, 0) for r in printed], "restore")
    for op in ((0,), (0, 0), (0,), ()):
        left = develop(left, [r + (1, 0) + op for r in marks], "restore")
    right = develop(right, [r + (1,) for r in printed], "plain")
    need(left == right, "failed under fresh binder")
    need(get(left, next(r for r in marks if r not in printed))[1] == old,
         "changed second field")
    counts["new_cases"] += 1


def expanded(x):
    # lambda a. x (lambda v. v (lambda p q. a <e(p),q>))
    j = lam(2, app(3, pair(eta(1), 0)))
    return (app(lift(x, 1), (app(0, j),)),)


def open_pair(tag):
    rr = app(0, 0)
    w = (layer(pair(installed(change(tag, rr)), expanded(rr))),)
    p = app(w, w)
    old = pair(installed(change(tag, p)), expanded(p))
    right = develop(p, [()], "open_plain")
    need(right == layer(old), "wrong open template")
    left = develop(expanded(p), [(0, 0)], "open")
    left = develop(left, [(0,)], "open")
    marks = []
    for path, node in walk(left):
        if not redex(node):
            continue
        body = node[0][0]
        if isinstance(body, tuple) and len(body) == 2 and body[0] == 0:
            j = body[1]
            if (isinstance(j, tuple) and len(j) == 1
                    and isinstance(j[0], tuple) and len(j[0]) == 1
                    and isinstance(j[0][0], tuple) and len(j[0][0]) == 2
                    and j[0][0][1] == pair(eta(1), 0)):
                marks.append(path)
    printed = [r for r in marks if get(left, r)[1][0] == E]
    need(len(printed) == 5 and len(marks) == 6, "wrong gamma count")
    left = develop(left, marks, "open")
    left = develop(left, [r + (0,) for r in printed], "open")
    for op in ((), (0,), (), (1, 0, 0, 1, 0)):
        left = develop(left, [r + op for r in marks], "open")
    right = develop(right, [r + (1,) for r in printed], "open_plain")
    need(left == right, "failed to restore binder key")
    need(get(left, next(r for r in marks if r not in printed))[1] == old,
         "old pair moved")
    counts["open_cases"] += 1

def prefix():
    for i in range(4):
        addr = zero
        for _ in range(i):
            addr = app(succ, addr)
        q = (app(omega, I, 0),)
        u = app(lam(12, code(q)), *([I] * 12), J, addr)
        for j in range(12):
            paths = [p for p, x in walk(u) if redex(x) and p[:1] != (1,)]
            need(paths == [(0,) * (13 - j)], "other external redex")
            if i and not j:
                paths.append((1,))
            u = develop(u, paths, "prefix")
        need(u[0] == app(code(q), J), "wrong program")
        counts["prefix_cases"] += 1


if __name__ == "__main__":
    prefix()
    for tag in (I, omega, app(omega, zero), app(I, app(omega, I))):
        guard(tag)
        changed_successor(tag)
        open_pair(tag)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
