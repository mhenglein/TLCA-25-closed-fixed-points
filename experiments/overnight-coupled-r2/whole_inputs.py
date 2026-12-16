"""Local term and occurrence checks for §§71 and 74. Run with python3 -B.

The single-print fixture supports the list positions but omits proof
enumeration. No claim that a hidden tag is actually collapsed here.
"""
from check import ap, counts, i, k, k2, lam, normal, omega, pair, parse, probes, shift, spine, step
from power_paths import fixture
from shared_gate import enter


pairer = parse("λu v s.s u v")
om = parse(omega)


def six(g):
    # These head contractions substitute closed arguments only. Skip g
    # itself during each descent, since g too is closed. In particular
    # we need not rebuild the whole printer at each diagonal substitution.
    def closed(t, depth=0):
        if isinstance(t, int):
            return t < depth
        return all(closed(s, depth + lam(t)) for s in t)

    def replace(t, u, depth=0):
        if t is g:
            return t
        if isinstance(t, int):
            return u if t == depth else t - (t > depth)
        return tuple(replace(s, u, depth + lam(t)) for s in t)

    assert closed(g)
    for name, point in probes(None, g):
        seen, y = [], point
        for _ in range(9):
            h, args = spine(y)
            if h is g:
                assert len(args) == 1 and args[0] in seen, name
                break
            assert lam(h) and args
            seen.append(y)
            y = ap(replace(h[0], args[0]), *args[1:])
        else:
            raise AssertionError(name)
        counts["whole-operator probes"] += 1


def argument(t):
    # B_t = λu v w.w u t. The first projection selects u.
    return (((ap(0, 2, shift(t, 3)),),),)


def tag_input(key, x, s):
    if isinstance(key, tuple):  # A closed update program R in §74.
        return ap(x, argument(ap(key, ap(s, i, i, k2))), k)
    return {"direct": s, "through": ap(x, argument(s), k), "input": x}[key]


def program(f):
    # The built-in F already takes x and s. Put q in place of
    # the head I in each gated field for the tagged recursion.
    label_source = spine(f[0][0])[1]

    def row_open(side):
        # Under r,t,q,s,a the recursive call is q r r t q.
        front, args = spine(label_source[side][0])
        assert front == i and args[4] == (0, 2)
        assert spine(args[-1])[0] == i
        args[-1] = ap(2, *spine(args[-1])[1])
        args[4] = (0, ap(2, 4, 4, 3, 2))
        return (ap(2, *args),)

    half = ((((ap(0, row_open(0), row_open(1)),),),),)
    assert normal(half)

    def tag(t):
        return ap(i, half, half, t, i)

    def build(key):
        # Expand one block. The original position descends to its
        # first child. The new front is now the additional term.
        val = tag_input(key, 1, 0)
        root, args = spine(enter(label_source[0][0], 6))
        assert args[3][0] == 0
        assert spine(args[4][0])[1][3] == (0, 2)
        args[3] = (0, shift(tag(val), 1))
        g = ((ap(0, (ap(root, *args),), label_source[1]),),)
        six(g)
        return g
    return tag, build


def inspect(left, x, more):
    h, slots = spine(left[0])
    assert h == slots[0] and slots[3] == (0, shift(more, 1))
    assert spine(slots[4][0])[1][3] == (0, shift(x, 1))
    counts["two-slot readings"] += 1


def run(f):
    tag, build = program(f)
    for t in (0, k, k2, om):
        out = enter(tag(t), 4)
        assert out == step(ap(f, tag(t)))
        counts["tag equations"] += 1
    for key in ("input", "direct", "through"):
        g = build(key)
        for x, arg in ((om, om), (i, pairer), (1, 0)):
            raw = enter(ap(g, x, arg), 2)
            receiver, left, right = raw[0][0], raw[0][1], raw[1]
            assert receiver == arg
            assert right == enter(ap(f, x, arg), 2)[1]
            inspect(left, x, tag(tag_input(key, x, arg)))
        if key == "through":
            # Preserve z free. Pass B_z and then K even when
            # the hole under the binders is a fresh variable h.
            z = 0
            for _ in range(3):
                actual = enter(ap(g, 1, argument(z), k), 7)
                inspect(actual, 1, tag(ap(1, argument(argument(z)), k)))
                z = argument(z)
                counts["state transfers"] += 1
    for z in (0, i, k):
        # Ordinary independent pairs do not transmit z.
        for field in (om, i, k2):
            assert enter(ap(pair(field, k), argument(z), k), 6) == field
            counts["independent fields"] += 1


if __name__ == "__main__":
    program_f, _ = fixture()
    run(program_f)
    print(dict(counts))
