"""Search for a collision of two different delayed solutions with hidden erasure."""
from itertools import product

from beta import lam, parse, steps
from clocks import check_round, dev
from phases import contains, locations
from probe import I, OMEGA
import reference


def join(word, depth=3):
    """Each letter c can expand to the pattern with x filled by c."""
    def layer(prev):
        out = {}
        for src, path in prev.items():
            for i, c in enumerate(src):
                dst = src[:i] + word.replace("x", c) + src[i+1:]
                out.setdefault(dst, path + [i])
        return out

    a, b = {"a": []}, {"b": []}
    for _ in range(depth):
        a, b = layer(a), layer(b)
        common = sorted(a.keys() & b.keys())
        if common:
            end = common[0]
            return end, a[end], b[end]
    return None  # UNKNOWN


def half(n, v):
    q = I
    for _ in range(n+4):
        q = q,
    h = 0, q
    for _ in range(n):
        h = h, I
    return (((h, v), I), 0),


def j(n, r):
    # r in the body of λa (the half) and λi b (the program).
    body = (1, ((1, r), r)), (0, 0)
    return half(n, ((body,),))


def build(m, n):
    # In λi r y z, i is index 3. Inside J(r), r moves from 2 to 5.
    def call(delay):
        h = j(delay, 5)
        return (3, h), h

    body = call(m), (1, (1, (call(n), 0)))
    r = half(0, ((((body,),),),))
    return (r, r), (j(m, r),)*2, (j(n, r),)*2


def phases(term, delay, target):
    assert [p for p, _ in steps(term)] == [()]
    seen = []
    for _ in range(2*delay+9):
        assert not lam(term)
        seen.append(term)
        term = check_round(term)
    assert term == target
    return seen


def expand(src, path):
    # Replay the two head steps after unfolding a chosen letter to F c.
    # Use λa b z to keep a and b independent in the reference reducer.
    def word(w):
        t = 0
        for c in w[::-1]:
            t = (2 if c == "a" else 1), t
        return t

    # λy u.a (y (y (b u))), with all three outer binders in scope.
    f = (((4, (1, (1, (3, 0)))),),)
    for i in path:
        t = word(src[i:])
        t = ((f, t[0]), t[1])
        for c in src[:i][::-1]:
            t = (2 if c == "a" else 1), t
        t = ((t,),),
        pos = (0, 0, 0) + (1,)*i
        for p in (pos+(0,), pos):
            t = dict(reference.steps(t))[p]
        src = src[:i] + "a"+src[i]*2+"b" + src[i+1:]
        assert t[0][0][0] == word(src)
    return src


def test():
    hits = [("".join(w), join("".join(w))) for w in product("abx", repeat=4)
            if sorted(w) == list("abxx") and w[0] != "x"]
    end, pa, pb = dict(hits)["axxb"]
    assert expand("a", pa) == expand("b", pb) == end
    print("pattern axxb, joint word", end, "at positions", pa, pb)

    for m, n in ((0, 1), (2, 4), (5, 0)):
        f, a, b = build(m, n)
        assert a != b
        action = (((a, (1, (1, (b, 0)))),),)
        seen = (phases(f, 0, action) + phases(a, m, (f, a))
                + phases(b, n, (f, b)))
        print((m, n), len(seen), "non-lambda phases, three exact endpoints")
        # λz.A z never drops z. Compare with fixed constant solutions.
        t = (a, 0),
        for _ in range(32):
            assert not lam(t[0]) and list(locations(t[0], 0))
            t = dev(t)
        h = (((a, ((1, 1), 0)),),)  # λd t.A (d d t)
        for length in (2, 3, 4):
            tag = parse("λu v." + " ".join(["v"]*length))
            assert not any(contains(q, tag) for q in seen)
            z = (h, h), (OMEGA, tag)
            u = dict(reference.steps(z))[(0,)]
            assert dict(reference.steps(u))[()] == (a, z)
            x = (z,)
            assert dict(reference.steps((x, I)))[()] == z
            w = dict(reference.steps((action, x)))[()]
            assert dict(reference.steps(w))[(0, 1)] == ((a, z),)
    print("32 rounds of free-name retention per pair and 9 constant solutions")


if __name__ == "__main__":
    test()
