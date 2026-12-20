"""Direct checks of the two open readings in §8. Python 3.12, one process.

Negative integers in templates are free names. A unary tuple binds, a
binary tuple applies. Compare each contraction to fresh named substitution.
No decision on arbitrary beta-conversion is attempted.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import runpy

from replay import app, at, graft, lam, nodes, step

named = runpy.run_path(str(Path(__file__).resolve().parents[1]
                           / "fixed-descent" / "control.py"))["named_step"]
stats = Counter()
I, K = lam(0), lam(lam(1))
delta = lam(app(0, 0))
omega = app(delta, delta)
x, y = -1, -2


def change(t, images):
    """All images used below lack free de Bruijn indices."""
    if isinstance(t, int):
        return images.get(t, t)
    return tuple(change(c, images) for c in t)


def indices(t, depth=0):
    if isinstance(t, int):
        return t if t >= 0 else depth-1-t
    return tuple(indices(c, depth+(len(t) == 1)) for c in t)


def abstract(t, name, depth=0):
    if isinstance(t, int):
        return depth if t == name else t
    return tuple(abstract(c, name, depth+(len(t) == 1)) for c in t)


def well_scoped(t, depth=0):
    if isinstance(t, int):
        return t < depth
    return all(well_scoped(u, depth+(len(t) == 1)) for u in t)


def beta(t, pos):
    u = step(t, pos)
    assert indices(u) == named(indices(t), pos)
    stats["contractions"] += 1
    return u


def spine(*terms):
    out = terms[0]
    for t in terms[1:]:
        out = app(out, t)
    return out


def response(template, value, order):
    # Pass value via a shared argument and carry an extra unused copy.
    program = lam(abstract(template, x))
    t = app(lam(app(program, app(I, 0))), value)
    t = app(lam(t), value)
    assert well_scoped(t)
    t = beta(t, ())
    if order:
        t = beta(t, (0, 0, 1))
        t = beta(t, ())
    else:
        t = beta(t, ())
        t = beta(t, (1,))
    t = beta(t, ())
    assert t == change(template, {x: value})
    return t


def diagram(q, p, w, r):
    # Generate a join and separately replay each arm with its input free.
    assert response(q, w, 1) == response(p, r, 0)
    a, b = response(q, x, 1), response(p, y, 0)
    slots = [s for s in nodes(b) if at(b, s) == y]
    kernels = [at(a, pos) for pos in slots]
    body = a
    for j, pos in enumerate(slots):
        assert change(kernels[j], {x: w}) == r
        body = graft(body, pos, -3-j)
        if kernels[j] == x:
            stats["coincident"] += 1
        elif x in (at(kernels[j], s) for s in nodes(kernels[j])):
            stats["strictly internal"] += 1
        else:
            stats["unchanged"] += 1
    stats["exterior"] += sum(at(body, s) == x for s in nodes(body))
    stats["empty lists"] += int(not slots)
    assert change(body, {-3-j: v for j, v in enumerate(kernels)}) == a
    assert change(body, {x: w, **{-3-j: y for j in range(len(slots))}}) == b
    stats["diagrams"] += 1


def all_diagrams():
    for r in (omega, app(omega, I), app(omega, omega),
              app(omega, lam(app(omega, 0)))):
        sites = [pos for pos in nodes(r) if at(r, pos) == omega]
        fields = []
        for mask in product((0, 1), repeat=len(sites)):
            field = r
            for enabled, pos in zip(mask, sites):
                if enabled:
                    field = graft(field, pos, x)
            fields.append(field)
        for length in range(4):
            for row in product(fields, repeat=length):
                for exterior in product([omega, x], repeat=2):
                    # Both exterior sites sit under a binder.
                    q = lam(spine(0, exterior[0], *row, exterior[1]))
                    p = lam(spine(0, omega, *([x]*length), omega))
                    diagram(q, p, omega, r)


def edge_cases():
    # A raw zero inside a not-yet-clean w mark can be erased as the mark
    # advances. The P reading must still use the same endpoint after this.
    w = app(lam(omega), omega)
    assert beta(w, ()) == omega
    p = app(lam(omega), x)
    assert change(p, {x: omega}) == w and beta(p, ()) == omega
    diagram(x, omega, omega, omega)
    # Lost diagonal if one treats a coincident w as purely exterior.
    assert change(x, {x: omega}) == omega and omega != y
    # This direct replay fails when r=K supplies a binder. A different
    # diagram (E(y,z)=y z I with a constant K filling) still works.
    t = spine(K, omega, I)
    assert beta(beta(t, (0,)), ()) == omega
    assert spine(y, omega, I) != omega
    assert beta(beta(spine(K, x, I), (0,)), ()) == x
    # I and K I differ as normal forms. Their G results reduce to I.
    assert I != lam(I)
    assert beta(app(I, I), ()) == I
    assert beta(app(beta(app(K, I), ()), I), ()) == I
    # (23) at p=a forbids the second pattern even with no quantification
    # over all pins. At each a=b the test needs a distinct d.
    for n in range(2, 9):
        for a, b in product(range(n), repeat=2):
            d = a if a != b else (a+1) % n
            assert (a != b and a == d) or (a == b and a != d)
            stats["triples"] += 1
    assert all(stats[t] > 0 for t in
               ("exterior", "coincident", "strictly internal", "empty lists"))


if __name__ == "__main__":
    all_diagrams()
    edge_cases()
    print(dict(sorted(stats.items())))
