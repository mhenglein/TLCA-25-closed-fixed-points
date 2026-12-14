"""Exact β traces for the binary comparison construction and controls.

A natural number is a de Bruijn index. A unary tuple is a binder and a
binary tuple an application. Check every contraction against fresh names.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
old = runpy.run_path(str(root / "experiments/fixed-descent/control.py"))
app, lam, subst, named = (old[k] for k in ("app", "lam", "subst", "named_step"))
I, K, J, omega = (old[k] for k in ("I", "K", "J", "omega"))
bits = K, lam(2, 0)
decode = (app(0, J),)


def need(ok, message):
    if not ok:
        raise AssertionError(message)


def delayed(t, depth=0):
    if isinstance(t, int):
        need(0 <= t < depth, "open code")
        return t
    if len(t) == 1:
        return (delayed(t[0], depth + 1),)
    return app(depth, delayed(t[0], depth), delayed(t[1], depth))


def code(t):
    return (delayed(t),)


def label(s):
    t = lam(3, 2)
    for b in reversed(s):
        t = lam(3, app(1 - b, t))
    return t


def branches(s, go, lo, hi):
    e, l, r = go, (hi,), (hi,)
    for b in reversed(s):
        nxt = (app(0, e, l, r),)
        e, l, r = lo, (lo,) if b else nxt, nxt if b else (hi,)
    return e, l, r


def operator(s, f, a, b):
    go = lam(2, app(1, code(f), 0))
    lo, hi = (lam(2, app(1, code(y))) for y in (a, b))
    return lam(2, app(1, *branches(s, go, lo, hi), decode, 0))


def half(s, w):
    return lam(2, app(0, label(s), app(1, 1, w)))


def walk(t, pos=()):
    yield pos, t
    if isinstance(t, tuple):
        for i, u in enumerate(t):
            yield from walk(u, pos + (i,))


def redex(t):
    return isinstance(t, tuple) and len(t) == 2 and isinstance(t[0], tuple) and len(t[0]) == 1


def contract(t, p):
    if not p:
        need(redex(t), "expected redex")
        return subst(t[0][0], t[1])
    i = p[0]
    return t[:i] + (contract(t[i], p[1:]),) + t[i + 1:]


def one(t, p):
    a = contract(t, p)
    need(a == named(t, p), "named substitution disagrees")
    return a


def head(t, count):
    for _ in range(count):
        q, p = t, ()
        while isinstance(q, tuple) and len(q) == 2 and not redex(q):
            q, p = q[0], p + (0,)
        t = one(t, p)
    return t


def restore(t, target):
    """Undo only the J instructions. Never contract an original redex."""
    if isinstance(target, int):
        need(t == target, "incorrect index")
        return []
    if len(target) == 1:
        need(len(t) == 1, "binder missing")
        return [(0,) + p for p in restore(t[0], target[0])]
    need(t[0][0] == J, "decoder absent")
    return [(0,), ()] + [(i,) + p for i, child in enumerate((t[0][1], t[1]))
                           for p in restore(child, target[i])]


def replay(t, target, prefix=()):
    x = t
    for i in prefix:
        x = x[i]
    paths = restore(x, target)
    for p in paths:
        t = one(t, prefix + p)
    return t, len(paths)

def cases():
    yield "identity", I, omega, app(omega, omega)
    # Zero with no head normal form. The two exact recursions keep different final tags.
    f = omega
    d = lam(2, app(f, app(1, 1, 0)))
    yield "zero", f, app(d, d, bits[0]), app(d, d, bits[1])


def compare(s, t, f, a, b, w, vs, vt, counts):
    # Follow precisely W_s tag_t (Z_t W_t) through the first disagreement.
    w_t = operator(t, f, a, b)
    original = app(vs, vt, w)
    x = app(vt, vt, w_t)
    # The mixed pair unfolds to <s, Z_t W_s>, hence the external decoder
    # W_s first sees s in either case. Test the inner call separately.
    first = one(app(vs, vt), ())
    need(first == (app(0, label(s), app(vt, vt, w)),), "pair exposed")
    inner = app(vt, vt, w)
    need(head(inner, 2) == app(w, label(t), x), "self-application")
    u = head(inner, 4)
    lengths = [i for i, (l, r) in enumerate(zip(s, t)) if l != r]
    initial = lengths[0] if lengths else min(len(s), len(t))
    steps = initial * 4 + 3 + int(len(t) > initial)
    u = head(u, steps + 4)  # branch, payload, decoder and code binder
    r = (t > s) - (t < s)
    y = (f, b, a)[r]
    prefix = (0,) if r == 0 else ()
    out, extra = replay(u, y, prefix)
    need(out == (app(f, x) if r == 0 else y), "wrong branch")
    if s == t:
        need(original == x, "diagonal")
    counts[("equal", "higher", "lower")[r]] += 1
    counts["checked_steps"] += 1 + 2 + 4 + steps + 4 + extra


def exercise():
    labels = [s for i in range(3) for s in product((0, 1), repeat=i)]
    rows = {}
    for name, f, a, b in cases():
        for x in (a, b):
            if name == "identity":
                need(one(app(f, x), ()) == x, "identity control")
            else:
                need(head(x, 2) == app(f, x), "zero control")
        ctr = Counter()
        ops = {s: operator(s, f, a, b) for s in labels}
        halves = {s: half(s, ops[s]) for s in labels}
        for v in halves.values():
            need(not any(redex(u) for _, u in walk(v)), "reducible half")
            code(v)  # closedness
        for s in labels:
            for t in labels:
                compare(s, t, f, a, b, ops[s], halves[s], halves[t], ctr)
        rows[name] = dict(ctr)
    return rows


def regular_control(depth):
    # M ::= d d | λu.R       R ::= M anything | λp.R p
    # Exit languages are R tag_i. The wildcard may depend on its binder.
    d = lam(3, app(2, 2, 1, 0))

    def is_m(t):
        return t == (d, d) or (isinstance(t, tuple) and len(t) == 1 and is_r(t[0]))

    def is_r(t):
        if not isinstance(t, tuple):
            return False
        if len(t) == 2:
            return is_m(t[0])
        a = t[0]
        return isinstance(a, tuple) and len(a) == 2 and a[1] == 0 and is_r(a[0])

    sizes = []
    edges = 0
    for i in range(2):
        todo = {app(d, d, omega, bits[i])}
        seen = set()
        for _ in range(depth):
            layer = todo - seen
            seen |= layer
            todo = set()
            for x in layer:
                for path, y in old["steps"](x):
                    need(y == named(x, path), "different contraction in regular language")
                    need(y[1] == bits[i] and is_r(y[0]), "exit language escaped")
                    todo.add(y)
                    edges += 1
        sizes.append(len(seen | todo))
    return {"states": sizes, "edges": edges, "depth": depth}


def flip_control():
    # Two-stage finite analogue of the infinite normal-packet test.
    # In phase j use the half for bit i xor j. The decoder projects its
    # label and swaps halves, so every later packet still determines i.
    f, a, b = I, omega, app(omega, omega)
    halves = [half(s, operator(s, f, a, b)) for s in ((), (0,))]
    p = {(j, i): (app(0, bits[j], halves[i ^ j]),)
         for j in range(2) for i in range(2)}

    def switch(j):
        # The old label is empty for i = j. Otherwise it starts in 0.
        return app(0, I, K, p[1-j, j], (p[1-j, 1-j],), (p[1-j, 1-j],))

    trans = lam(2, app(1, switch(0), switch(1)))
    d = lam(2, app(1, 1, app(0, trans)))
    need(len(set(p.values())) == 4, "packet alias")
    for u in (*p.values(), d):
        need(not any(redex(v) for _, v in walk(u)), "packet not normal")
    sizes = []
    for (j, i), src in p.items():
        start = app(d, d, src)
        target = app(d, d, p[1-j, i])
        after = head(start, 2)
        need(after == app(d, d, app(src, trans)), "head step")
        steps = 2
        while after != target and steps < 24:
            path = next((path for path, u in walk(after[1]) if redex(u)), None)
            need(path is not None, "wrong phase or bit")
            after = one(after, (1,) + path)
            steps += 1
        if after != target:
            raise TimeoutError("bounded packet trace")
        sizes.append(steps)
    return sizes


def folded_word(s):
    t = 0
    for b in reversed(s):
        t = app(2 - b, t)
    return lam(3, t)


def loop_control():
    # A Church fold builds the three Scott branches under binders. Delay
    # the data and the fixed program code so their literal form matters.
    projections = tuple(lam(3, i) for i in (2, 1, 0))
    def arms(t):
        return tuple(app(t, p) for p in projections)

    def normalize(t):
        for length in range(601):
            p = next((p for p, v in walk(t) if redex(v)), None)
            if p is None:
                return t, length
            t = one(t, p)
        raise TimeoutError("fold normalization")

    results = {}
    for name, f, a, b in cases():
        q = app(I, code(f))
        go = lam(2, app(1, q, 0))
        lo, hi = (lam(2, app(1, app(I, code(y)))) for y in (a, b))
        base = (app(0, go, (hi,), (hi,)),)
        # λr p.p lo (λu.u (r π₀) ... (r π₂)) (λu.hi), or its 1 variant
        rec = (app(0, *arms(2)),)
        left = lam(2, app(0, lo, rec, (hi,)))
        right = lam(2, app(0, lo, (lo,), rec))
        lengths, norms = [], []
        for s in (s for i in range(3) for s in product((0, 1), repeat=i)):
            table = app(I, folded_word(s), left, right, base)
            w = lam(2, app(1, *arms(table), decode, 0))
            v = lam(2, app(0, app(I, label(s)), app(1, 1, w)))
            code(v)
            wn, nw = normalize(w)
            vn, nv = normalize(v)
            need(wn == operator(s, f, a, b) and vn == half(s, wn), "fold spelling")
            norms.append([nw, nv])
            initial = app(v, v, w)
            target = app(decode, q, initial)
            t = initial
            for n in range(121):
                if t == target:
                    break
                t = head(t, 1)
            if t != target:
                raise TimeoutError("exact weak-head loop")
            lengths.append(n)
        results[name] = {"head": lengths, "normalize_w_v": norms}
    return results


def driver_control():
    # Expose the continuation's actual argument before entering it.
    d = lam(2, app(0, app(1, 1, 0)))
    step = lam(4, app(2, app(0, 1), (app(4, 0, lam(2, app(0, 4)), 1),)))
    driver = app(d, d, step)
    code(driver)
    lengths = []
    literal, count = K, app(I, K)
    for i in range(5):
        row = []
        for c in (literal, count):
            t = app(driver, c, K, I)
            for n in range(100):
                if t == app(I, literal):
                    break
                t = head(t, 1)
            if t != app(I, literal):
                raise TimeoutError("literal Scott accumulator")
            row.append(n)
        lengths.append(row)
        literal = lam(2, app(0, literal))
        count = app(I, lam(2, app(0, count)))
    return lengths


def restart_control():
    # A136 with one arbitrary tag. Stand-in normal code for the identity.
    q = old["code_i"]
    q_thunk = app(I, q)
    def dec(c):
        return app(c, J, old["S"], K, I)

    def until(t, goal, limit=120):
        for n in range(limit + 1):
            if t == goal:
                return n
            if n < limit:
                t = head(t, 1)
        raise TimeoutError("restart spelling")

    def normal(t, goal):
        for n in range(301):
            pos = next((p for p, u in walk(t) if redex(u)), None)
            if pos is None:
                need(t == goal, "restart component")
                return n
            if n < 300:
                t = one(t, pos)
        raise TimeoutError("restart normalization")

    rows = []
    u = (app(0, I),)
    numeral_body = 0
    for h in range(5):
        m = app(I, lam(2, numeral_body))
        numeral_body = app(1, numeral_body)
        ids = [I] * h
        def g(prefix):
            return lam(4, app(0, app(dec(2), app(prefix, 3, 2, 1))))
        literal = lam(h, g(app(3, *ids)))
        built = app(m, K, g(app(m, u, 3)))
        norm = normal(built, literal)
        spine = until(app(m, u, built), app(built, *ids))
        charges = []
        for tag in (I, omega, app(I, omega)):
            p = app(literal, *ids, literal, q, tag)
            pp = app(m, u, built, built, q_thunk, tag)
            # The free 0 is the argument a of the open payload.
            a = until(app(p, 0), app(0, app(dec(q), p)))
            b = until(app(pp, 0), app(0, app(dec(q_thunk), pp)))
            need(a == h + 4, "literal delay")
            charges.append([a, b])
        # Advance a nonnormal tag before any of the spine contractions.
        t = app(literal, *ids, literal, q, app(I, omega))
        t = one(t, (1,))
        n = until(app(t, 0), app(0, app(dec(q), t)))
        need(n == h + 4, "changed delay after tag reduction")
        rows.append({"norm": norm, "spine": spine, "returns": charges, "changed": n})
    return rows


def wrapper_control():
    # The free 0 in w is the location of the operator. It can be used
    # repeatedly and below binders, including inside a discarded branch.
    wrappers = [
        0,
        app(I, 0),
        app((1,), omega),
        app(K, 0, (app(0, 1),)),
        app((app(K, 1, (2,)),), app(0, omega)),
        app((app(0, 0),), (1,)),
    ]
    rows = {}
    for name, f, a, b in cases():
        w0 = operator((), f, a, b)
        v = half((), w0)
        rec = app(v, v, w0)
        # Also close the open base K f z with a nonnormal argument.
        for kind, base, args, actual in [
            ("", f, [], f),
            ("_open", (app(K, f, 0),), [app(I, code(omega))], app(K, f, omega)),
        ]:
            q = app(I, code(base))
            params = [app(arg, 0) for arg in args]
            lengths = []
            for w in wrappers:
                cw = app(I, code((w,)))
                compiled = (app(cw, 0, app(q, 0, *params)),)
                goal = code(subst(w, actual))
                t = compiled
                for i in range(61):
                    if t == goal or i == 60:
                        break
                    pos = next((p for p, u in walk(t) if redex(u)), None)
                    need(pos is not None, "wrong compiled spelling")
                    t = one(t, pos)
                if t != goal:
                    raise TimeoutError("operator code")
                t, target = app(decode, compiled, rec), app(q, J, *(app(arg, J) for arg in args), rec)
                for j in range(81):
                    if t == target or j == 80:
                        break
                    t = head(t, 1)
                if t != target:
                    raise TimeoutError("operator wrapper")
                lengths.append([i, j])
            rows[name + kind] = lengths
    return rows


def simultaneous_control():
    # Each pair of paths contracts disjoint redexes from the same source.
    rows = []
    for h in range(3, 8):
        ids = [I] * h
        tag = app(lam(h + 1, 0), *ids, I)
        t = app(lam(h + 2, app(0, 1)), *ids, tag, 0)
        for n in range(h, 0, -1):
            p = (0,) * (n + 1)
            q = (0, 1) + (0,) * n
            need(p[:2] != q[:2], "overlap")
            v = one(one(t, p), q)
            need(v == one(one(t, q), p), "commutation")
            t = v
        need(head(one(t, (0, 1)), 2) == app(0, I), "stripped tag")
        need(head(tag, h + 1) == I, "tag delay")
        rows.append([h, h + 3, h + 1])
    return rows


def run():
    counts = exercise()
    return {"cases": counts, "regular": regular_control(5), "switch_lengths": flip_control(),
            "folds": loop_control(), "driver": driver_control(),
            "restart": restart_control(), "wrappers": wrapper_control(),
            "simultaneous": simultaneous_control()}


if __name__ == "__main__":
    try:
        report = run()
        print(json.dumps(report, sort_keys=True))
        path = root / "results/regular-separation/traces.json"
        status = "PASS" if json.loads(path.read_text()) == report else "FAIL"
        summary = "Binary exits, folds, packets, grammar and restarts " + status
    except (TimeoutError, MemoryError, RecursionError) as e:
        status, summary = "UNKNOWN", type(e).__name__
    print(json.dumps({"status": status, "summary": summary}, sort_keys=True))
