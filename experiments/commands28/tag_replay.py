"""Audit the archived tagged control. Run the independent binder check too.

The imported raw reducer is used only to reproduce the superseded run.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import raw_tag_control as old
from raw_tag_control import A, L, V, I, F_LINEAR, shift


def archived():
    old.main()
    for name, f in [("I", I), ("linear", F_LINEAR)]:
        for h in (3, 4):
            a, b = [old.reachable(old.delay(h, old.tag(i), f), 6) for i in range(2)]
            print(f"PASS extended F={name} h={h}, depth=6: "
                  f"intersection={len(a & b)}, states={len(a)}/{len(b)}")


def apply(term, arg, depth=0):
    if isinstance(term, V):
        if term.i == depth:
            return shift(arg, depth)
        return V(term.i - 1) if term.i > depth else term
    if isinstance(term, A):
        return A(apply(term.f, arg, depth), apply(term.x, arg, depth))
    return L(apply(term.b, arg, depth + 1))


def next_terms(term):
    if isinstance(term, A):
        if isinstance(term.f, L):
            yield apply(term.f.b, term.x)
        for t in next_terms(term.f):
            yield A(t, term.x)
        for t in next_terms(term.x):
            yield A(term.f, t)
    if isinstance(term, L):
        for t in next_terms(term.b):
            yield L(t)


# Independent implementation. Assign distinct names to all binders in a
# closed tree. One contraction cannot capture by binder-name equality. Copies
# are renamed on the next call by decoding the closed output again.
def named(term, env, supply):
    if isinstance(term, V):
        assert 0 <= term.i < len(env)
        return env[term.i]
    if isinstance(term, L):
        x = next(supply)
        return ("l", x, named(term.b, (x,) + env, supply))
    return ("a", named(term.f, env, supply), named(term.x, env, supply))


def indices(t, env=()):
    if isinstance(t, int):
        return V(env.index(t))
    if t[0] == "l":
        return L(indices(t[2], (t[1],) + env))
    return A(indices(t[1], env), indices(t[2], env))


def replace_name(t, x, v):
    if isinstance(t, int):
        return v if x == t else t
    if t[0] == "l":
        assert t[1] != x
        return ("l", t[1], replace_name(t[2], x, v))
    return ("a", replace_name(t[1], x, v), replace_name(t[2], x, v))


def named_children(t):
    if isinstance(t, int):
        return
    if t[0] == "l":
        for z in named_children(t[2]):
            yield ("l", t[1], z)
        return
    _, f, v = t
    if not isinstance(f, int) and f[0] == "l":
        yield replace_name(f[2], f[1], v)
    for z in named_children(f):
        yield ("a", z, v)
    for z in named_children(v):
        yield ("a", f, z)


def verified_children(t):
    from itertools import count
    z = named(t, (), count())
    assert indices(z) == t
    direct = set(next_terms(t))
    assert {indices(w) for w in named_children(z)} == direct
    return direct


def explore(t, depth):
    seen = {t}
    layer = {t}
    disagree = 0
    for _ in range(depth):
        todo = set()
        for v in layer:
            fresh = verified_children(v)
            disagree += int(fresh != old.one_steps(v))
            todo.update(fresh)
        layer = todo - seen
        seen.update(layer)
    return seen, disagree


def check():
    # Bound variable 1 must become 0 after deleting the inside binder.
    test = L(A(L(V(1)), I))
    assert verified_children(test) == {I}
    assert old.one_steps(test) == {L(V(1))}
    print("archived deletion mismatch at lambda x.(lambda y.x) I")
    for name, f in [("I", I), ("linear", F_LINEAR)]:
        for h in range(5):
            depth = 5 if h < 3 else 6
            (a, u), (b, v) = [explore(old.delay(h, old.tag(i), f), depth) for i in range(2)]
            print(f"{name} h={h} steps={depth} states={len(a)}/{len(b)} "
                  f"common={len(a & b)} parents_differing={u+v}")
            assert not a & b
    print("PASS indexed reductions equal fresh-name reductions on all visited parents")
    print("Unbounded common reduct UNKNOWN")


if __name__ == "__main__":
    if sys.argv[1:] == ["--archived"]:
        archived()
    else:
        check()
