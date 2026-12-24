"""Try to break the disjoint-call argument. No search result implies coverage."""
from beta import app, lam, parse, steps, subst
from probe import I, OMEGA, example
import reference


Q = parse("λq n v w r.v w")
TAGS = (parse("λx y.x"), parse("λx y.y"))
OPEN_HALVES = [r"(\a.a (\q n v w r.v w) (" + b + r") v (\s.s) (a a))"
               for b in (r"\x y.x", r"\x y.y")]


def half(tag, v):
    # λa. a Q tag v I (a a), closed for closed v
    return ((((((0, Q), tag), v), I), (0, 0)),)


def encode(t, depth=3):
    if isinstance(t, int):
        return t
    if lam(t):
        return (encode(t[0], depth+1),)
    return (depth, encode(t[0], depth)), encode(t[1], depth)


def program(f):
    return ((((encode(f),),),),)


def decode(t, pos):
    if lam(t):
        yield from decode(t[0], pos + (0,))
    if app(t):
        yield pos + (0,)
        yield from decode(t[0], pos + (0,))
        yield from decode(t[1], pos + (1,))


def advance(t, loc, pos):
    """Track disjoint root marks {path: depth} through one contraction."""
    redex = t
    for i in pos:
        redex = redex[i]
    body, arg = redex[0][0], redex[1]
    new = {}

    def uses(u, depth, p):
        if isinstance(u, int):
            if u == depth:
                yield p
        else:
            for i, v in enumerate(u):
                yield from uses(v, depth + lam(u), p + (i,))

    for path, level in loc.items():
        if path == pos:
            assert subst(body, arg)[1] == redex
            new[pos + (1,)] = level + 1
        elif path[:len(pos)] != pos:
            assert pos[:len(path)] != path
            new[path] = level
        elif path[len(pos)] == 0:
            new[pos + path[len(pos)+2:]] = level
        else:
            for sub in uses(body, 0, pos):
                new[sub + path[len(pos)+1:]] = level
    out = dict(steps(t))[pos]
    assert dict(reference.steps(t))[pos] == out
    for path in new:
        u = out
        for i in path:
            u = u[i]
        assert u == core_at(t, loc) and [p for p, _ in steps(u)] == [()]
    return out, new


def core_at(t, marks):
    for i in next(iter(marks)):
        t = t[i]
    return t


def prefix():
    # H H -> H Q N V I (H H) ->* V I N V I (H H) ->* F^I (H H)
    return [(), (0,)*4] + [(0,)*n for n in range(8, 3, -1)] + [(0,)*n for n in range(4, 0, -1)]


def run(t, paths):
    marks = {(): 0}
    for pos in paths:
        t, marks = advance(t, marks, pos)
    return t, marks


def cut(t, marks, f, d, path=(), depth=0):
    """Replace the remaining calls with F^(d-h) x, x bound outside."""
    if path in marks:
        assert marks[path] <= d
        u = depth
        for _ in range(d - marks[path]):
            u = f, u
        return u
    if isinstance(t, int):
        return t
    return tuple(cut(u, marks, f, d, path + (i,), depth + lam(t))
                 for i, u in enumerate(t))


def check_cuts():
    f = parse("λx y.y x x")
    p = (half(TAGS[0], program(f)),)*2
    unfold = prefix() + list(decode(f, (0,)))
    right = (0,1)
    trace = unfold + [()] + [right + pos for pos in unfold + [()]]
    u, marks = p, {(): 0}
    for pos in trace:
        before = (cut(u, marks, f, 3),)
        v, next_marks = advance(u, marks, pos)
        after = (cut(v, next_marks, f, 3),)
        if pos in marks:
            # Reversing a marked step requires decoding the enclosing call.
            for path in unfold[1:]:
                after = dict(reference.steps(after))[(0,) + pos + path]
            assert before == after
        else:
            assert dict(reference.steps(before))[(0,) + pos] == after
        u, marks = v, next_marks
    assert sorted(marks.values()) == [1, 2, 2]
    print("open cut replayed under binders at depths 1, 2, 2")


def check_core():
    for f in [I, OMEGA, (I,), example()[0], parse("λx y.y (x y)"), parse("λx.x x")]:
        for tag in TAGS:
            h = half(tag, program(f))
            p = h, h
            assert [path for path, _ in steps(p)] == [()]
            assert run(p, prefix()+list(decode(f, (0,)))) == ((f, p), {(1,): 1})
    print("12 one-redex fixed points unfolded to literal F P")


def check_collision():
    # A special normal V deliberately manufactures the other core before
    # returning a constant. Both origins survive into a shared reduct.
    h = OPEN_HALVES
    dup, erase = r"(\a b c.c (a a) (b b))", r"(\x y s.s)"
    v = parse(fr"\i n v w p.n (i {dup} p (i {h[1]} {h[1]}) {erase})"
              fr" (i {dup} (i {h[0]} {h[0]}) p {erase})")
    assert not list(steps(v))
    pts = [(half(tag, v),)*2 for tag in TAGS]
    for j, p in enumerate(pts):
        left, right = (0,0,1), (0,1)
        u, marks = run(p, prefix() + [(), (0,), (), (0,0,0), (right if j == 0 else left) + (0,)])
        assert u == (((parse(dup), pts[0]), pts[1]), parse(erase))
        assert marks == {(left if j == 0 else right): 1}
        for pos in [(0,0), (0,), ()]:
            u, marks = advance(u, marks, pos)
        assert u == ((parse(erase), (pts[0],)*2), (pts[1],)*2)
        assert marks == {((0,1) if j == 0 else (1,)) + (i,): 1 for i in (0,1)}
        u, marks = advance(u, marks, (0,))
        u, marks = advance(u, marks, ())
        assert (u, marks) == (I, {})
    print("forced collision with both origins, duplication and erasure passed")


def check_swap():
    # Replacing an argument in either position works for a rotating pair.
    # The outer lambda closes the free x for the independent verifier.
    t = parse("λt x y.t t y x")
    h = t, t
    d = (((h, (0, 0)), (0, 0)),)
    p = d, d
    assert dict(reference.steps(p))[()] == ((h, p), p)
    u = (((h, p), 0),)
    for pos in [(0,0,0), (0,0), (0,)]:
        u = dict(reference.steps(u))[pos]
    assert u == (((h, 0), p),)
    # Force a non-erasing join. One half recreates the other via v.
    # The two exposed operations agree by the join itself and H x y = H y x.
    left, right = OPEN_HALVES
    s = r"(\t x y.t t y x)"
    v = parse(fr"\i n v w p.n (i {s} {s} p (i {right} {right}))"
              fr" (i {s} {s} (i {left} {left}) p)")
    assert not list(steps(v))
    pts = [(half(tag, v),)*2 for tag in TAGS]
    slots = (0,1), (1,)
    for j, point in enumerate(pts):
        mine, other = slots[j], slots[1-j]
        trace = prefix() + [(), (0,), (), (0,0,0), other + (0,)]
        u, marks = run(point, trace)
        assert u == ((h, pts[0]), pts[1]) and marks == {mine: 1}
        for pos in [(0,0), (0,), ()]:
            u, marks = advance(u, marks, pos)
        assert u == ((h, pts[1]), pts[0]) and marks == {other: 1}
    print("forced collision without erasure, origins exchanged by rotation")


def check_erasure():
    # A step eliminating a call after filling a hole with a zero can be
    # replayed with any replacement. A lambda in the hole can break this.
    p = (half(TAGS[0], program(I)),)*2
    for arg in (OMEGA, p):
        u, marks = advance((arg, ((I,), p)), {(1,1): 0}, (1,))
        assert u == (arg, I) and not marks
    assert advance(((I,), p), {(1,): 0}, ()) == (I, {})
    assert () not in dict(reference.steps((p, p)))
    print("inert replay and failure of unrestricted replay passed")


if __name__ == "__main__":
    check_core()
    check_cuts()
    check_collision()
    check_swap()
    check_erasure()
