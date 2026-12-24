"""Stress-test the two orders of developing a pair of selected redex sets.

Use Python 3.12 without -O. This finite check is independent of the proof.
A marked node keeps its actual term and a separate formal reading. Compare
the latter up to beta only at the outermost surviving marks. Normalization
is used only on the chosen finite examples, where the readings normalize.
"""

from functools import lru_cache
from itertools import product


def V(index):
    return ("v", index)


def F(name):
    return ("f", name)


def L(body):
    return ("l", body)


def A(operator, operand, label=None):
    return ("a", operator, operand, label)


def M(actual, tag, reading):
    return ("m", actual, tag, reading)


I = L(V(0))
K = L(L(V(1)))


def see(e, formal):
    """Read the actual or formal term and forget labels used for scheduling."""
    match e:
        case ['a', p, q, _]:
            return A(see(p, formal), see(q, formal))
        case ['l', p]:
            return L(see(p, formal))
        case ['m', p, _, s]:
            return see(s if formal else p, formal)
        case _:
            return e


def lift(e, d=0):
    """Raise free de Bruijn indices when passing under a binder."""
    match e:
        case ['a', p, q, j]:
            return A(lift(p, d), lift(q, d), j)
        case ['l', p]:
            return L(lift(p, d + 1))
        case ['m', p, t, s]:
            return M(lift(p, d), t, lift(s, d))
        case ['v', n]:
            return V(n + int(n >= d))
        case _:
            return e


def sub(e, u, d=0):
    """Substitute the formal operand in a stored reading, the full operand elsewhere."""
    match e:
        case ['a', p, q, j]:
            return A(sub(p, u, d), sub(q, u, d), j)
        case ['l', p]:
            return L(sub(p, lift(u), d + 1))
        case ['m', p, t, s]:
            return M(sub(p, u, d), t, sub(s, see(u, True), d))
        case ['v', n]:
            return u if n == d else V(n - int(n > d))
        case _:
            return e


def consume(p, q):
    """Grow every mark on a lambda around the resulting application."""
    match p:
        case ['l', b]:
            return sub(b, q)
        case ['m', u, t, s]:
            return M(consume(u, q), t, A(s, see(q, True)))
        case _:
            raise AssertionError(('not-lambda', p))


def fire(e, labels):
    """Develop only old, selected labels, including their surviving copies."""
    match e:
        case ['a', p, q, j]:
            x, y = (fire(p, labels), fire(q, labels))
            return consume(x, y) if j in labels else A(x, y, j)
        case ['m', p, t, s]:
            return M(fire(p, labels), t, s)
        case ['l', p]:
            return L(fire(p, labels))
        case _:
            return e


@lru_cache(maxsize=5000)
def nf(e):
    match e:
        case ['a', p, q, _]:
            p = nf(p)
            if p[0] == 'l':
                return nf(sub(p[1], q))
            return A(p, nf(q))
        case ['l', p]:
            return L(nf(p))
        case _:
            return e


def sites(e, where='', outer=True):
    """Retain the entire mark layout and normalize only outermost stores."""
    match e:
        case ['a', p, q, _]:
            return sites(p, where + 'L', outer) + sites(q, where + 'R', outer)
        case ['l', p]:
            return sites(p, where + 'B', outer)
        case ['m', p, t, s]:
            return [(where, t, nf(s) if outer else None)] + sites(p, where, False)
        case _:
            return []


def labelled(e, where=''):
    """Record the surviving ordinary residuals and their positions."""
    match e:
        case ['a', p, q, j]:
            return ([(where, j)] if j is not None else []) + labelled(p, where + 'L') + labelled(q, where + 'R')
        case ['l', p]:
            return labelled(p, where + 'B')
        case ['m', p, _, _]:
            return labelled(p, where)
        case _:
            return []


def valid(e, d=0):
    """Check scope and require every remaining old label to mark a redex."""
    match e:
        case ['a', p, q, j]:
            if j is not None:
                assert see(p, False)[0] == 'l'
            valid(p, d)
            valid(q, d)
        case ['l', p]:
            valid(p, d + 1)
        case ['m', p, _, s]:
            valid(p, d)
            valid(s, d)
        case ['v', n]:
            assert 0 <= n < d
        case ['f', _]:
            pass
        case _:
            raise ValueError(e)


def verify(title, e):
    """Each old redex can belong to neither selection, either one, or both."""
    valid(e)
    tags = [j for _, j in labelled(e)]
    assert len(set(tags)) == len(tags)
    count = literal = 0
    for how in product(range(4), repeat=len(tags)):
        a, b = [{i for i, c in zip(tags, how) if c & z} for z in [1, 2]]
        x, y = (fire(fire(e, a), b), fire(fire(e, b), a))
        ref = fire(e, a | b)
        count += 1
        if x != y:
            literal += 1
        valid(x)
        valid(y)
        assert see(x, False) == see(y, False) == see(ref, False)
        assert sites(x) == sites(y) == sites(ref)
        assert labelled(x) == labelled(y) == labelled(ref)
        assert nf(see(x, True)) == nf(see(y, True)) == nf(see(e, True))
    print(title, 'ordered pairs', count, 'literal store differences', literal)
    return (count, literal)


def stress():
    # Copy under a binder. Stacked marks keep the argument lost to erasure.
    eraser = A(L(L(V(0))), V(0), 'erase')
    op = M(M(L(eraser), 'inner', F('r')), 'outer', F('s'))
    operand = A(I, M(V(0), 'arg', A(F('u'), V(0))), 'inside')
    red = A(op, operand, 'consume')
    two = L(L(A(A(V(0), V(1)), V(1))))
    result = verify('two lambda marks, erasure, copy and shift', L(A(two, red, 'dup')))
    assert result == (256, 64)

    # The formal argument travels farther than the ordinary one.
    site = M(A(L(L(V(0))), V(0), 'drop'), 'branch', A(F('w'), V(0)))
    incoming = A(M(I, 'identity', F('id')), A(I, F('z'), 'pulse'), 'use')
    trip = M(L(A(L(site), incoming, 'enter')), 'out', F('j'))
    result = verify('absorbed operand, nested growth', A(trip, A(I, I, 'arg'), 'outer'))
    assert result == (4096, 2176)

    # Nested scopes permit copying and erasing at different depths.
    left = M(L(A(V(1), V(0))), 'choice', A(F('a'), V(0)))
    nn = M(L(A(F('p'), V(1))), 'payload', A(F('b'), V(0)))
    cell = A(left, nn, 'left')
    both = L(A(A(F('w'), V(0)), L(A(L(V(1)), V(0), 'under'))))
    result = verify('local binders and unequal copies', A(L(A(both, cell, 'copy')), A(I, K, 'move'), 'close'))
    assert result == (1024, 256)

    # Negative control. Forgetting the operand changes the open row.
    x = A(M(L(I), 'c', F('v')), A(I, F('u'), 'inside'), 'cross')
    e = fire(fire(x, {'cross'}), {'inside'})
    f = fire(fire(x, {'inside'}), {'cross'})
    assert e != f and see(e, False) == see(f, False) == I
    assert nf(see(e, True)) == nf(see(f, True)) == A(F('v'), F('u')) != F('v')
    print('negative control: unequal literal stores, equal normal forms, lost argument detected')


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks require Python assertions. Remove -O.")
    stress()
