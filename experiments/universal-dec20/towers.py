"""Check the exposed and pending calls of §9, using two substitutions.

Use the literal stages with a short constant menu on selected paths.
Use much smaller payload abstractions for the bounded full reductions.
Neither test certifies the infinite list enumeration or the general theorem.
"""
from collections import Counter

from one_history import (I, K, abstract, beta, omega, spine, stats,
                         well_scoped)
from readers import is_lam, is_app
from replay import app, at, lam, nodes

checks = Counter()
d, x, r, s, v, i, a, z, t, f, g, p, q = range(-1, -14, -1)


def bind(*args):
    term = args[-1]
    for b in reversed(args[:-1]):
        term = lam(abstract(term, b))
    return term


def stages(u, listing=I):
    """Stages.lean with s, d, t₀ all I. The payload is a single site."""
    e, advance, link, start = listing, I, I, I
    half = bind(d, v, spine(v, spine(d, d, v)))
    theta = app(half, half)
    leader = bind(f, g, x, z, t,
                  spine(f, x, app(a, app(e, x)),
                        spine(f, app(advance, x), z, app(g, app(advance, x)), t)))
    tail = bind(f, g, x,
                spine(f, app(advance, x), app(a, app(e, app(link, x))),
                      app(g, app(advance, x)), app(g, x)))

    def first(y):
        return app(theta, bind(f, spine(leader, f, y)))

    second = app(theta, bind(g, spine(tail, first(g), g)))
    return bind(a, spine(first(second), start, app(a, u), app(second, start)))


def tiny(u):
    return bind(a, app(a, u))


def delayed(u):
    return bind(a, app(I, app(a, u)))


def lost(_):
    return bind(a, I)


def operators(j):
    def body(call, base):
        return bind(s, app(s, j(spine(call, spine(call, base, s), s))))

    half = bind(d, x, r, body(app(d, d), x))
    rec = app(half, half)
    function = bind(x, body(rec, x))
    predecessor = bind(x, bind(s, app(s, j(x))))
    root = bind(v, spine(v, spine(d, d, v, i)))
    split = bind(d, s, i, j(spine(rec, spine(rec, root, s), s)))

    def tagged(label):
        return bind(v, app(v, spine(split, split, v, label)))

    assert all(well_scoped(u) for u in
               (function, predecessor, rec, split, tagged(I)))
    return rec, function, predecessor, split, tagged


def open_call(term, pos=()):
    for tail in ((0, 0), (0,), ()):
        term = beta(term, pos + tail)
    return term


def extra(j):
    half = bind(d, i, j(bind(v, spine(v, spine(d, d, i)))))
    return half, lambda label: bind(v, spine(v, spine(half, half, label)))


def tie():
    # The menu remains a variable. The step must insert each of the two
    # literal operators with the same listing under all their binders.
    free = -14
    half = bind(d, v, spine(v, spine(d, d, v)))
    _, fn, pred, _, _ = operators(lambda value: stages(value, free))
    build = bind(free, t, spine(p, t, fn, pred))
    listing = spine(half, half, build)
    _, actual_fn, actual_pred, _, _ = operators(
        lambda value: stages(value, listing))
    for raw in (I, app(I, I), app(K, omega)):
        current = app(listing, raw)
        for pos in ((0, 0), (0,), (0,), ()):
            current = beta(current, pos)
        assert current == spine(p, raw, actual_fn, actual_pred)
        checks["literal tie"] += 1


def selected_paths():
    for j, slot in ((tiny, (0, 1)), (delayed, (0, 1, 1)),
                    (stages, (0, 0, 1, 1))):
        rec, fn, pred, split, tagged = operators(j)
        pos = (0, 1) + slot
        for arg in (x, I, omega, app(I, K)):
            result = beta(app(fn, arg), ())
            assert open_call(spine(rec, arg, q)) == result
            assert open_call(spine(rec, arg, omega)) == result
            # Both sides contract to λs.s(J°(body(body(arg)))).
            target = open_call(open_call(result, pos + (0, 1)), pos)
            other = beta(app(pred, app(fn, app(fn, arg))), ())
            other = beta(beta(other, pos + (1,)), pos)
            assert target == other
            checks["predecessor"] += 1
        for label in (I, K, omega, app(I, K)):
            term = tagged(label)
            assert open_call(term, (0, 1)) == beta(app(fn, term), ())
            checks["tagged"] += 1
            _, second = extra(j)
            other = second(label)
            assert beta(beta(other, (0, 1, 0)), (0, 1)) == beta(
                app(pred, other), ())
            checks["extra"] += 1


def next_terms(term):
    for pos in nodes(term):
        here = at(term, pos)
        if is_app(here) and is_lam(here[0]):
            yield beta(term, pos)


def reach(term, depth):
    visited, active = {term}, {term}
    for _ in range(depth):
        active = {u for current in active for u in next_terms(current)} - visited
        visited.update(active)
        if not active:
            break
    return visited


def witness(start, target, budget):
    # Factor by head steps, then compare the two children separately.
    # The per-branch budget may be reused in a sibling. Early reduction
    # under a binder can be copied into several positions by the head step.
    if start == target:
        return 0
    if is_lam(start) and is_lam(target):
        return witness(start[0], target[0], budget)
    if is_app(start) and is_app(target):
        left = witness(start[0], target[0], budget)
        if left is not None:
            right = witness(start[1], target[1], budget)
            if right is not None:
                return left + right
    here, pos = start, ()
    while is_app(here) and not is_lam(here[0]):
        here, pos = here[0], pos + (0,)
    if is_app(here) and budget:
        rest = witness(beta(start, pos), target, budget-1)
        if rest is not None:
            return 1 + rest
    return None


def projected(body, endpoint, depth):
    cost = witness(body, endpoint, 2 * depth)
    assert cost is not None, "bounded miss UNKNOWN"
    checks["maximum total after exposure"] = max(
        checks["maximum total after exposure"], cost)
    if cost > depth - 2:
        checks["over short total bound"] += 1


def exposed(term):
    assert is_lam(term) and is_app(term[0]) and term[0][0] == 0
    assert is_lam(term[0][1])


def bounded(depth):
    for j in (tiny, delayed):
        rec, fn, _, split, tagged = operators(j)
        for arg in (I, app(I, K), omega, spine(rec, x, p)):
            values = reach(arg, depth)
            main = spine(rec, arg, q)
            body = beta(app(fn, arg), ())
            for term in reach(main, depth):
                if is_lam(term):
                    exposed(term)
                    projected(body, term, depth)
                    checks["exposed"] += 1
                else:
                    assert is_app(term) and term[1] == q
                    op = term[0]
                    if is_lam(op):
                        exposed(op[0])
                        projected(body, op[0], depth)
                        checks["pending after input"] += 1
                    else:
                        assert is_app(op) and op[1] in values
                        checks["pending before input"] += 1
        for label in (I, K, app(I, K), omega):
            values = reach(label, depth)
            start = spine(split, split, s, label)
            body = open_call(start)
            for term in reach(start, depth):
                if is_lam(term):
                    projected(body, term, depth)
                    checks["tagged binder"] += 1
                else:
                    assert is_app(term) and term[1] in values
                    checks["tagged pending"] += 1
            extra_half, _ = extra(j)
            other = spine(extra_half, extra_half, label)
            body = beta(beta(other, (0,)), ())
            for term in reach(other, depth):
                if is_lam(term):
                    projected(body, term, depth)
                    checks["extra binder"] += 1
                else:
                    assert is_app(term) and term[1] in values
                    checks["extra pending"] += 1


def controls():
    # A constant payload loses injectivity despite the predecessor law.
    rec, fn, pred, _, tagged = operators(lost)
    point = beta(app(fn, I), ())
    assert point == beta(app(fn, K), ()) == beta(app(pred, point), ())
    assert open_call(tagged(I), (0, 1)) == open_call(tagged(K), (0, 1))
    # The argument must be free at the pending call, and its erasure
    # must leave the displayed binder immediately.
    rec, _, _, _, _ = operators(tiny)
    closed = spine(rec, I, I)
    assert all(at(closed, pos) != q for pos in nodes(closed))
    late = beta(app(bind(r, app(I, I)), q), ())
    assert late == app(I, I) and is_app(late)
    # Peeling only the final argument does not compare equal inputs.
    assert spine(rec, K, q)[1] == spine(rec, I, q)[1]
    assert K != I
    checks["controls"] += 4


if __name__ == "__main__":
    tie()
    selected_paths()
    bounded(4)
    controls()
    assert all(checks[key] for key in ("pending before input",
               "pending after input", "exposed", "tagged binder", "tagged pending",
               "extra binder", "extra pending"))
    print(dict(sorted(checks.items())), dict(stats))
