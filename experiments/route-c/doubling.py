"""Two beta reducers for the local arms, then independent route bookkeeping."""
from beta import parse, subst, steps
from copy_patterns import get
from directions import D, I, O
from perfect import check_step, heads, layer, num, stage, tail
from slot_order import insert, old, shape, table


# Both dummy prints reduce to I. Do not normalize the successor in advance.
s = f'(λh.t h {I})'
child = f'(p p q a {s} w {tail("a", s)})'
f = parse(f'(λp q a t w v.{stage("a", "t", f"(t {I})", f"({child} v)")})')
g = parse(f'(λp q a t.{stage("a", s, f"(t {I})", tail("a", s))} {tail("a", "t")})')
assert all(next(steps(h), None) is None for h in (f, g))


def install(body):
    return subst(subst(parse('λp q.' + body)[0], f)[0], g)


def c(u, v):
    n = f'(λh.{num(0)} h {I})'
    first = stage('a', n, v, tail('a', n))
    return f'(λa.a {D} {stage("a", num(0), u, f"({first} {tail('a', num(0))})")})'


B = install('λz.' + layer(1, 'z'))
R = install('λr y o.' + c('y', f'(r r {layer(1, layer(1, "y"))} o)'))
S = install(f'(λl v.{layer(1, "(l l v)")})')
w = ((S, S), parse(I))
root, slot, down = (0, 1), (0, 1, 1), (1, 0)
left = root + slot
right = root + down + slot


def x(t):
    return (((R, R), t), parse(O))


def power(t, k):
    for _ in range(k):
        t = subst(B[0], t)
    return t


def controllers():
    # The same two B layers per old choice appear on both controller levels.
    assert heads(w, (), 2) == power(w, 1)
    for start in [w, x(w)]:
        for i in range(5):
            arg = power(start, 2*i)
            field = heads(x(arg), (), 3)
            assert get(field, left) == arg
            assert get(field, right) == x(power(arg, 2))
    t = x(x(w))
    # Work on the base register before or after duplicating it twice.
    reg = (0, 1)
    paths = [reg+reg]
    ahead = heads(t, paths[0], 2)
    for p in [(), right]:
        t = heads(t, p, 3)
        ahead = heads(ahead, p, 3)
    inner = right+right+reg+left*4+reg
    for p in [left+reg, right+left*3+reg, inner]:
        assert get(t, p) == w
        t = heads(t, p, 2)
    assert t == ahead
    print("10 controller openings and three residual register copies")


def release(z, path, level):
    for depth in range(level+1):
        z = check_step(z, path+(0,)*depth)
    for depth in reversed(range(level+1)):
        z = check_step(z, path+(0,)*depth)
    return z


def align():
    # Two actual equal endpoints. In one arm the marked first payload is I.
    mark = parse(I)
    a = install(c(I, I))
    b = heads(power(mark, 1), root, 6)
    u, v, p = old, insert(old, (), -1), ()
    # On a keep track of the initial two tokens separately.
    u = insert(u, (), 1)
    for j in range(6):
        assert shape(u) == shape(v)
        lu, rv = table(u)[0], table(v)[0]
        assert rv[p][-1] < 0 and len(rv[p]) == j+1
        assert lu[(int(j>0),)] == (1,) and rv[(int(j>0),)] == ()
        q = root + down*j
        assert get(a, q+slot) == mark
        # Normalize the j copies of successor, then the numeral on I.
        z = release(b, q+slot, j)
        assert z == a
        if j == 5:
            break
        # Move the marked root down one level, then take opposite blocks.
        a = heads(a, q, 6)
        b = heads(b, q, 6)
        u, v = insert(u, p, -1), insert(v, p, -1)
        p += (0,)
        a = heads(a, q+down+(1,), 4)
        b = heads(b, q+down, 6)
        u, v = insert(u, p, 1), insert(v, p, -1)
        # Match the back at level j+1 with the old front at level j.
        path = q+down+down+slot
        a = release(a, path, j+1)
        b = release(b, path, j)
    print("six opposite-block alignments with unchanged old token")


# A route is recorded through the two controller exits and the B slots.
def route(a, b):
    return 'o'*a + 'e' + 'p'*(2*a) + 'o'*b + 'e' + 'p'*(2*b) + 'v'


def old_step(word):
    # Restrict to the inner register after the remaining old choices.
    n = word.index('e')
    assert n
    prefix = 'o'*(n-1) + 'e' + 'p'*(2*n-2)
    tail = word[1:][len(prefix):]
    assert tail.startswith('pp') and tail.endswith('v')
    return prefix + 'oo' + tail[2:-1] + 'ppppv'


def exit_step(word, layers):
    assert word.startswith('e'+'o'*layers)
    assert word.endswith('p'*(2*layers)+'v')
    return word[layers+1:-(2*layers+1)] + 'ev'


def registers():
    for layers in range(1, 26):
        for a in range(26):
            for b in range(26):
                if a:
                    assert old_step(route(a, b)) == route(a-1, b+2)
                elif b >= layers:
                    assert exit_step(route(0, b), layers) == route(b-layers, 0)
        for initial in (layers, layers+1):
            n = initial
            for i in range(7):
                word = route(n, 0)
                for _ in range(n):
                    word = old_step(word)
                n = layers + (initial-layers)*2**(i+1)
                assert exit_step(word, layers) == route(n, 0)
    print("25 layer counts with growing and stationary controls")


if __name__ == "__main__":
    controllers()
    align()
    registers()
