"""Ordered readings through actual shifts, using two-slot fields and a small Q."""
from beta import lam, parse
from directions import D, I, branches, fire, label, open_field, tag
from floor_test import arrive, expand, left, program, right
from recurrence import at, erase, positions

# Q J I I I -> I and Q J C K I -> λd x a.a d x.
Q = f'(λj c k i.k {I} (λw.{I}) (λd x a.a d x))'
P = parse(f'{D} {D} {Q}')
entry = (0, 1) + tag


def height(t, p):
    return max(map(len, branches(at(t, p)[0])))


def opening(t):
    assert erase(t) == P
    while not lam(erase(t)):
        p, s = (), erase(t)
        while not lam(s[0]):
            p, s = p+(0,), s[0]
        t = fire(t, p)
    assert erase(at(t, left)) == parse(D)
    assert erase(at(t, right)) == P
    return t


def observe(t):
    reading = at(t, entry)[0]
    for _ in range(2):
        field = opening(t)
        assert at(field, left+tag)[0] == reading
        t = at(field, right)
        assert at(t, entry)[0] == reading
    return max(map(len, branches(reading)))


def shifts(t, m):
    z, src = program(t)
    initial = label(src)
    # Build the Y exit by the input arm, or by advancing the initially
    # supplied register on the raw side. No actual decoder in the stub.
    current = initial
    raw = label(erase(at(open_field(initial), left)))
    count = 0
    for n in range(m+1):
        field = open_field(current)
        out = at(field, left)
        assert erase(out) == erase(raw)
        for k in range(m+1):
            dest = arrive(initial, k, n, z, t)
            expected = k-n+3 if n <= k else 0
            assert {height(dest, p) for p in positions(t) if p} == {expected}
            if t == P:
                assert observe(dest) == expected
        for k in range(n):
            p = right + right*k + left
            assert erase(at(out, p)) == erase(at(raw, p)) == t
            if t == P:
                assert observe(at(out, p)) == 0
                assert observe(at(raw, p)) == k+3
            count += 1
        current = at(field, right)
        if n < m:
            raw = expand(raw, right + right*n, t)
    assert count == m*(m+1)//2
    return count


def stack():
    # Two successive X -> Y -> input blocks. Do the high leg first
    # as a check that putting one register inside another adds heights.
    z, x = program(P)
    w, y = program(x)
    for a, b in ((0, 0), (1, 0), (0, 1), (1, 1)):
        u = arrive(label(y), 0, a, w, x)
        t = arrive(u, 0, b, z, P)
        assert observe(t) == 3*(2-a-b)
    print('nested registers: all four heights checked')


if __name__ == '__main__':
    print('simultaneously selected positions:', shifts(P, 5))
    shifts(parse('λu.(λx.x) u'), 3)
    stack()
