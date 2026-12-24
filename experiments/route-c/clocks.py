"""Challenge the clock bound using independent one-step and full developments."""
from functools import lru_cache
from beta import app, cone, lam, parse, steps, subst
from check import replay, terms
from mixed import T, decode
from patterns import H as PLAIN_PAIR
from probe import I, OMEGA
import reference


@lru_cache(maxsize=4096)
def dev(t):
    """Contract all original redexes in one Takahashi development."""
    if lam(t):
        return dev(t[0]),
    if app(t):
        if lam(t[0]):
            return subst(dev(t[0][0]), dev(t[1]))
        return dev(t[0]), dev(t[1])
    return t


def check_round(t):
    # A postorder traversal of ORIGINAL redexes gives an ordinary beta path.
    # Re-name each step to keep binder names globally fresh after duplication.
    named, _ = reference._named(t, [], 0)
    paths = list(reference._paths(named))
    u = t
    for pos in reversed(paths):
        named, _ = reference._named(u, [], 0)
        u = reference._debruijn(reference._contract(named, pos), [])
    assert u == dev(t)
    return u


def encode(t, d=0):
    # Input is a body with the variable x at index d. In V use a a for x,
    # and use i, one level farther out, to guard every old application.
    if lam(t):
        return encode(t[0], d+1),
    if app(t):
        return (d+1, encode(t[0], d)), encode(t[1], d)
    assert t <= d
    return (d, d) if t == d else t


def delayed(n, body):
    q = I
    for _ in range(n+4):
        q = q,
    v = ((encode(body),),)
    j = 0, q
    for _ in range(n):
        j = j, I
    j = (((j, v), I), 0),
    return j, j


def on_left(t, pair=(T, T)):
    while isinstance(t, tuple):
        if t == pair:
            return True
        t = t[0]
    return False


def check_monotonicity():
    count = 0
    for nodes in range(1, 10):
        for t in terms(nodes, 0):
            dt = check_round(t)
            for _, u in steps(t):
                for a, b in [(u, dt), (dt, dev(u))]:
                    path = cone(a, limit=64).path(b)
                    assert replay(a, path) == b
                count += 1
    print(count, "single steps tested in both directions of the strip argument")


def check_period():
    for f in (parse("λx.x"), parse("λx.x x"), parse("λx y.x y"),
              parse("λx y.x (λz.y x z)"), parse("λx y.y x x"),
              parse("λx.x (λz.z)"), (I,), (OMEGA,)):
        for n in (0, 1, 2, 7):
            p = t = delayed(n, f[0])
            for step in range(2*n + 9):
                if step < 2*n + 8:
                    assert len(list(steps(t))) == 1
                assert not on_left(t) and not on_left(t, PLAIN_PAIR)
                t = check_round(t)
            assert t == subst(f[0], p)
    print("32 exact unfoldings, delays 9, 11, 13 and 23")


def check_layer():
    total = 0
    for n in (0, 1, 3):
        period = 2*n + 9
        for partner in (0, I, OMEGA, (I, 0), ((0, I),)):
            # The first two fields here are T T and an arbitrary expression D[x].
            h = (T, T), (I, 0)
            body = (h, 0), partner
            p = delayed(n, body)
            history = [p]
            for step in range(3*period + 1):
                t = history[-1]
                assert on_left(t) == (step >= period)
                if step >= period:
                    x, y = decode(t)
                    assert history[step-period] in (x, y)
                    if partner == 0:
                        assert x == y
                    total += 1
                history.append(dev(t))
    print(total, "visible pairs checked, including equal and unequal fields")


def check_contexts():
    checked = 0
    for n in (0, 2):
        for source in ("λx y.y (x y)", "λx.x", "λx y.y x x", "λx y.y"):
            f = parse(source)[0]
            p = delayed(n, f)
            for context in ("λx u.x u", "λx u.u x x", "λx u.u"):
                b = parse(context)[0]
                cur = subst(b, p)
                for s in range(1, 5):
                    for _ in range(2*n+9):
                        cur, b = dev(cur), dev(b)
                    b = subst(b, f)
                    assert cur == subst(b, p)
                    checked += 1
    print(checked, "context checkpoints, including copying, binding and erasure")


def check_nested():
    # Two levels, first follow the second field, then the first field.
    outer = ((T, T), I)
    inner = ((T, T), OMEGA)
    body = (outer, I), ((inner, 0), 0)
    n = 1
    p = delayed(n, body)
    for s in range(4):
        u = p
        for _ in range(s):
            a, b = decode(u)
            assert I in (a, b)
            left, right = decode(a if b == I else b)
            assert left == right
            u = left
        assert not on_left(u)
        for _ in range(2*n+9):
            p = dev(p)
    # Deleting the control also makes the pair at the boundary visible.
    plain = (PLAIN_PAIR, 0), 0
    for n in (0, 1, 3):
        p = t = delayed(n, plain)
        for _ in range(2*n+9):
            assert not on_left(t, PLAIN_PAIR)
            t = check_round(t)
        assert on_left(t, PLAIN_PAIR) and t == ((PLAIN_PAIR, p), p)
    # A long delay with no recurring structure gives no separation.
    j = I
    for _ in range(9):
        old, j = j, ((0, j),)
        assert check_round(check_round((j, j))) == (old, old)
    print("nested swaps, pairs without controls and single-use delays passed")


def check_observer():
    # C[x] = x I. F x = λr.T T I (x r) I. The last active occurrence
    # still needs one open reduction before the clock is filled back in.
    f = (((((T, T), I), (1, 0)), I),)
    b = 0, I
    p = delayed(1, f)
    cur = p, I
    for s in range(1, 6):
        for _ in range(11):
            cur, b = dev(cur), dev(b)
        b = subst(b, f)
        assert subst(b, p) == cur
        # Take one more round on the OPEN term, so it doesn't fire p.
        u = subst(dev(b), p)
        for _ in range(s):
            x, y = decode(u)
            assert I in (x, y)
            u = x if y == I else y
        assert u == (p, I) and not on_left(u)
    print("observer and open reduction before filling passed through depth 5")


if __name__ == "__main__":
    check_monotonicity()
    check_period()
    check_layer()
    check_contexts()
    check_nested()
    check_observer()
