"""§§239–240. Unshared λ evaluation for finite event tables.

A prefix with no return does not certify divergence. Compare unrolled
controller calls with an independent trace formula, including replay starts.
The finite tables replace just the bounded program test.
"""
from collections import Counter
from itertools import permutations

tested = Counter()


def lam(names, term):
    for name in reversed(names.split()):
        term = ("λ", name, term)
    return term


def ap(t, *args):
    for a in args:
        t = (t, a)
    return t


def rec(names, body):
    t = lam("self " + names, body)
    return ap(t, t)


I = lam("id", "id")
YES, NO = lam("u v", "u"), lam("u v", "v")
ZERO = NIL = YES


def succ(t):
    return lam("zero next", ap("next", t))


def num(n):
    r = ZERO
    for _ in range(n):
        r = succ(r)
    return r


def thunk(t):
    return lam("unused", t)


def cons(t, ts):
    return lam("nil cons", ap("cons", t, ts))


def fields(xs):
    l = NIL
    for x in reversed(xs):
        l = cons(thunk(x), l)
    return l


GET = rec("xs n", ap("xs", "#bad", lam("w ws", ap(
    "n", "w", lam("m", ap("self", "self", "ws", "m"))))))
APP = rec("xs v", ap("xs", cons("v", NIL), lam("w ws", cons(
    "w", ap("self", "self", "ws", "v")))))
EQ = rec("a b", ap("a", ap("b", YES, lam("q", NO)), lam(
    "p", ap("b", NO, lam("q", ap("self", "self", "p", "q"))))))


def call(driver, mode, k, l):
    return ap(driver, driver, lam("read", ap("read", mode, k, l)))


def driver(events, cap):
    # A finite prefix, with a special free name if the table is exceeded.
    table = fields([num(events.get(k, -1)+1) for k in range(cap)])
    e = ap(GET, table, "k", I)
    new = ap(APP, "l", thunk(call("d", succ("k"), "k", "l")))
    move = thunk(call("d", ZERO, succ("k"), new))
    again = thunk(call("d", "b", succ("k"), new))
    active = ap(e, move, lam("i", ap(GET, "l", "i")))
    wait = ap(EQ, "b", e, move, again)
    switch = ap("b", active, lam("pred", wait))
    return lam("d p", ap("p", lam("b k l", switch), I))


def build(D, ev, n, layers=None):
    """The actual compiled list, including already-fired lower jobs."""
    prior = []
    for j in range(n+1):
        prior.append(call(D, num(j+1), num(j), fields(prior)))
    b = set(range(n)) - {i for k, i in ev.items() if k <= n}
    q = fields(prior[:n] + ["#y"])
    for _ in range(len(b) if layers is None else layers):
        q = fields([call(D, num(i+1), num(n+1), q) if i in b else prior[i]
                    for i in range(n)] + ["#y"])
    return call(D, ZERO, num(n+1), q), prior[-1]


def wh(t, env, stack):
    # The free names #succ and #zero are observation symbols only.
    for _ in range(100_000):
        if isinstance(t, str):
            if t.startswith("#"):
                return t, stack
            t, env = env[t]
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        else:
            assert stack
            env = env | {t[1]: stack.pop()}
            t = t[2]
    raise RuntimeError("UNKNOWN at observer bound")


def count(p, proj):
    t = ap("r", lam("b k l", proj))
    env = {"r": p}
    for i in range(64):
        h, args = wh(t, env, [("#succ", {}), ("#zero", {})])
        if h == "#zero":
            assert not args
            return i
        assert h == "#succ" and len(args) == 1
        t, env = args[0]
    raise RuntimeError("UNKNOWN at numeral bound")


def trace(t, cap, put=None):
    env, stack, rows = ({} if put is None else {"#y": (put, {})}), [], []
    for step in range(500_000):
        if isinstance(t, str):
            if t not in env:
                assert t == "#y" and not stack
                tested["returns"] += 1
                return rows, True
            t, env = env[t]
        elif len(t) == 2:
            if not stack:
                start = step
                guard = t[1] == I
            stack.append((t[1], env))
            t = t[0]
        else:
            assert stack
            arg = stack.pop()
            if not stack:
                if guard:
                    tested["guards"] += 1
                else:
                    b = count(arg, "b")
                    k = count(arg, "k")
                    rows.append((b, k, step-start+1))
                    if b == 0 and k == cap:
                        tested["prefix_UNKNOWN"] += 1
                        return rows, False
            env = env | {t[1]: arg}
            t = t[2]
    raise RuntimeError("UNKNOWN at call bound")



def expect(ev, cap, n=-1, put=False):
    ans = []
    floor = n+1
    for k in range(n+1, cap+1):
        ans.append((0, k))
        if k not in ev:
            continue
        i = ev[k]
        if i == n:
            if not put:
                return ans, True
            floor = 0
        start = max(floor, i)
        ans.extend((i+1, p) for p in range(start, k+1))
    return ans, False


def compare(rows, hit, wanted):
    assert ([(b, k) for b, k, _ in rows], hit) == wanted
    prev = None
    size = 0
    for b, k, length in rows:
        size = size+1 if prev == (b, k-1) else 1
        assert length >= size
        prev = (b, k)
    tested["records"] += len(rows)


def main():
    cap = 7
    events = [{}, {1: 0, 4: 1}, {2: 1, 3: 0, 5: 3}, {4: 2, 5: 1, 6: 0}]
    for order in permutations(range(3)):
        for mask in range(1, 8):
            events.append({4+j: i for j, i in enumerate(order) if mask >> i & 1})
    for ev in events:
        D = driver(ev, cap)
        compare(*trace(call(D, ZERO, ZERO, NIL), cap), expect(ev, cap))
        for n in range(4):
            t, w = build(D, ev, n)
            compare(*trace(t, cap), expect(ev, cap, n))
            compare(*trace(t, cap, w), expect(ev, cap, n, True))
            tested["open_and_filled"] += 1
    # In a controller without the extra reserved index the full budget
    # of lower jobs can really be required. Forget one of two layers.
    ev = {3: 0, 4: 1, 5: 2}
    D = driver(ev, cap)
    full, _ = build(D, ev, 2)
    short, _ = build(D, ev, 2, 1)
    assert trace(full, cap)[1]
    rows, hit = trace(short, cap)
    assert not hit and (3, 2) in [(b, k) for b, k, _ in rows]
    tested["lost_mark"] += 1
    # Uninterrupted S calls. Measure the pushes rather than just counting
    # lexical calls in a proposed expansion.
    rows, _ = trace(call(driver({}, 24), ZERO, ZERO, NIL), 24)
    lengths = [x[2] for x in rows]
    assert all(v == u+1 for u, v in zip(lengths, lengths[1:]))
    print("first/last", lengths[0], lengths[-1], dict(sorted(tested.items())))


if __name__ == "__main__":
    main()
