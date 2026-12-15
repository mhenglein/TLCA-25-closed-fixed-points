"""Check marked stages and simultaneous reductions of nonnormal controllers."""
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
lab = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O = (lab[k] for k in ("app", "lam", "I", "K", "omega"))
one, walk, redex, need, subst = (lab[k] for k in ("one", "walk", "redex", "need", "subst"))
lift = lab["old"]["lift"]
D = lam(2, app(0, app(1, 1, 0)))
Y = app(D, D)
S = I  # next index, not the selector in the note
partner = K
initial = I


def programs(z):
    # Stages.lean, in the body with free observation a at index 0.
    e = lam(2, z)  # closed z, E n = lambda w.z
    a = lam(5, app(4, 2, app(5, app(e, 2)),
                   app(app(4, app(S, 2), 1, app(3, app(S, 2))), 0)))
    b = lam(3, app(2, app(S, 0), app(3, app(e, app(partner, 0))),
                   app(1, app(S, 0)), app(1, 0)))

    def fix_f(a, g):
        return app(Y, (app(lift(a, 1), 0, lift(g, 1)),))

    g = app(Y, (app(lift(b, 1), fix_f(lift(a, 1), 0), 0),))
    return e, fix_f(a, g), g


def stage(z, p):
    _, f, g = programs(z)
    return (app(f, initial, p, app(g, initial)),)


def get(t, path):
    for i in path:
        t = t[i]
    return t


def hp(t, path):
    u = get(t, path)
    while not redex(u):
        need(isinstance(u, tuple) and len(u) == 2, "head stuck")
        path, u = path + (0,), u[0]
    return path


def trace():
    steps = rounds = slots = changed = controls = 0

    def develop(t, paths):
        nonlocal rounds, steps
        need(len(set(paths)) == len(paths) and paths, "empty or duplicate")
        need(all(redex(get(t, p)) for p in paths), "created during round")
        for p in sorted(paths, key=len, reverse=True):
            t = one(t, p)
            steps += 1
        rounds += 1
        return t

    def head(t, pos):
        return develop(t, [hp(t, pos)])

    def slot(t):
        nonlocal slots
        # Free p applied to the outer a, even through pending binders.
        found = []
        for path, node in walk(t):
            if not isinstance(node, int):
                continue
            depth = sum(len(get(t, path[:i])) == 1 for i in range(len(path)))
            if node >= depth:
                need(node == depth and get(t, path[:-1]) == app(depth, depth-1),
                     "free name away from selected position")
                found.append(path[:-1])
        need(len(found) == 1, "lost or copied payload")
        slots += 1
        return found[0]

    for z in (O, app(O, O), I):
        e, f, g = programs(z)
        k = app(S, initial)
        tail = app(g, initial)
        q = app(1, 0)
        u = stage(z, q)
        end = (app(f, initial, app(0, app(e, initial)), app(app(f, k, q, app(g, k)), tail)),)
        stops = [u]
        for _ in range(8):
            u = head(u, (0,))
            stops.append(u)
        need(u == end, "literal stage block")
        v = tail
        for _ in range(6):
            v = head(v, ())
        need(v == app(app(f, k, app(0, app(e, app(partner, initial))), app(g, k)), tail),
             "companion block")
        u = stops[7]
        need(redex(u[0]), "pending binder")
        for _ in range(8):
            u = head(u, (0, 0, 0))
            stops.append(u)

        for index, s in enumerate(stops):
            path = slot(s)
            for y in (O, app(O, I), app(I, app(O, K))):
                # Substitute p = lambda a.a y, then expose the argument.
                actual = subst(s, (app(0, y),))
                actual = develop(actual, [path])
                need(get(actual, path) == app(get(s, path)[1], y), "marked y at wrong depth")
                # Independently replay the stage steps with a y present.
                b = stage(z, app(0, y))
                for _ in range(7 if index > 8 else index):
                    b = head(b, (0,))
                for _ in range(max(0, index-8)):
                    b = head(b, (0, 0, 0))
                need(b == actual, "replacement and travel disagree")

        # Extra occurrences of the input outside the designated a d.
        for y in (I, O, app(O, K)):
            d = app((y,), z)
            r = stage(z, app((app(1, d),), y))
            r = develop(r, [(0, 0, 1)])
            r = develop(r, [(0, 0, 1, 1)])
            need(r == stage(z, app(0, y)), "argument projection")
            w = stage(z, app((app(2, 1),), y))
            w = develop(w, [(0, 0, 1)])
            need(w == stage(z, q), "free-payload projection")
            controls += 1

        if z != O:
            continue
        for h, i, j in ((0, 0, 7), (1, 7, 0), (4, 8, 2), (8, 6, 5)):
            def half(s):
                call = app(2, *([I]*h), 2, 1)
                return lam(h+3, app(0, subst(s, call)))

            # Change both halves and the tag alongside the very first spine step.
            t = app(I, O)
            left = app(half(stops[i]), *([I]*h), half(stops[j]), t, 0)
            inside = (0,)*(h+3) + (1, 0)
            a = (0,)*(h+3) + inside
            b = (0, 0, 1) + inside
            left = develop(left, [hp(left, ()), hp(left, a), hp(left, b), (0, 1)])
            first = head(stops[i], (0,))
            second = head(stops[j], (0,))
            for _ in range(h):
                need(get(left, (0, 1)) == O, "tag consumed early")
                left = head(left, ())
            left = head(head(left, ()), ())
            nxt = app(half(second), *([I]*h), half(second), O)
            need(left == app(0, subst(first, nxt)), "new half or tag not preserved")
            old = app(half(stops[j]), *([I]*h), half(stops[j]), t)
            need(left != app(0, subst(stops[i], old)), "silent syntax restoration")
            changed += 1
    return dict(steps=steps, rounds=rounds, marked_stops=slots,
                changed_halves=changed, extra_argument_cases=controls)


if __name__ == "__main__":
    out = root / "results/exceptional-feedback/trace.json"
    result = trace()
    print(json.dumps(result, sort_keys=True))
    need(result == json.loads(out.read_text()), "stored result differs")
