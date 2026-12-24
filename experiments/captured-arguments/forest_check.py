"""Small direct developments. The all-height, all-label test is on Lean stdin."""
from collections import Counter
from itertools import product
import json
import trace as execution
from background_check import (I, OMEGA, ap, complete, counts, head, isapp,
                              islam, lam, steps)
from origins_check import K
from sites_check import free, insert


def double(f):
    return lam("v", ap(f, ap(f, "v")))


D = lam("x", double("x"))


def repeated(n, f):
    for _ in range(n):
        f = double(f)
    return f


def t(j):
    return repeated(j, D)


def fork(a, b):
    return ap(OMEGA, a, b)


def bit(k, x):
    return lam("s", ap("s", (I, K)[k], x))


def layer(h):
    return lam("x", fork(ap(h, bit(0, "x")), ap(h, bit(1, "x"))))


B = lam("h", layer("h"))
A = lam("w", fork("w", OMEGA))
L = lam("s g", fork(ap("g", B, A, I), ap("s", "s", ap("g", D, D))))


def speeds():
    costs = []
    for j in range(5):
        source = ap(t(j), D)
        value = complete(source)
        assert value == t(2**j)
        assert complete(t(j)) == lam("x", repeated(2**j, "x"))
        costs.append([j, counts(source), counts(value)])
    return costs


def ticks():
    costs = []
    for j in range(3):
        arg = ap(t(j), D, D)
        a = complete(ap(L, L, arg))
        assert a == ap(head(ap(L, L)), ap(t(2**j), D))
        # Root plus all argument redexes. Leave the new L L under
        # the binder intact. There is no second contraction of L L here.
        assert isapp(a) and islam(a[0])
        after = head(ap(a[0], complete(a[1])))
        z = t(2**(2**j))
        assert after == fork(ap(z, B, A, I), ap(L, L, ap(z, D, D)))
        costs.append([j, 2**(2**j), counts(after)])
    return costs


def read(j, a):
    first = complete(ap(t(j), B, a, I))
    assert first == ap(repeated(2**j, B), a, I)
    second = complete(first)
    assert islam(second[0]) and second[1] == I
    third = complete(second)
    return third


def words(j, leaf):
    target = read(j, lam("w", leaf))
    depth = 2**(2**j)
    count = Counter()

    def visit(tr, n, label):
        assert isapp(tr) and isapp(tr[0]) and tr[0][0] == OMEGA
        if n == 0:
            assert tr == insert(leaf, {"w": label})
            assert not free(label) and not steps(label)
            count["leaves"] += 1
            return
        count["branches"] += 1
        visit(tr[0][1], n-1, bit(0, label))
        visit(tr[1], n-1, bit(1, label))

    visit(target, depth, I)
    assert count["branches"]+1 == count["leaves"] == 2**depth
    return dict(count, depth=depth)


def encode(v):
    t0 = I
    for b in v:
        t0 = bit(b, t0)
    return t0


# Run a different, active program on raw syntax, before any development.
# Use a single stack and actual allocation indices. Only the shares needed
# to read the words are inspected, never a pre-expanded numeral.
def active():
    # Use the offset-zero variant. At offset one even its first list
    # has 2^65536 calls, too many for a direct dynamic check.
    a, l = execution.app, execution.lam
    i, loop = l("user", "user"), execution.OMEGA

    def twice(f):
        return l("v", a(f, a(f, "v")))

    d = l("r", twice("r"))
    bits = (execution.I, l("left right", "left"))

    def add(bit):
        return l("m", a("m", bits[bit], "x"))

    e = l("q", a("q", l("a t", a(l("dropV", "t"), a(loop, "a")))))
    b = l("h x k", a("h", add(0), a("h", add(1), "k")))
    pair = l("sel", a("sel", "x", "k"))
    leaf = l("x k", a("e", pair))
    g = l("s g", a(l("e", a(a("g", b, leaf, i, i),
                              a("s", "s", a("g", d, d)))), e))
    term, env = a(g, g, a(d, d, d)), {}
    stack = []
    top = None
    bottom = shared = latest = None
    peak = total = leaves = 0
    depth = 16

    # Check every dynamic word. The newest stored bit is the lowest bit.
    def read_word(t, env):
        word = 0
        for bit in range(depth):
            assert t == "x"
            _, _, (t, env) = env[t]
            assert t == add(0) or t == add(1)
            word += (t == add(1)) << bit
            t = "x"
        _, _, (t, env) = env[t]
        assert t == i
        return word

    # Track the supply edges at both ends, including their order.
    target = {"q": ["sel"], "sel": ["a"], "t": ["user"], "dropV": [], "a": []}
    uses = {"q": 0, "sel": 0, "t": 0, "dropV": 0, "a": 0}
    to_next = {"q": "user", "sel": "user", "a": "t", "t": "user", "dropV": "user"}
    for tick in range(6_000_000):
        peak = max(peak, len(stack))
        if isinstance(term, str):
            name = term
            site, rank, (term, env) = env[name]
            if stack:
                stack[-1][1] = max(stack[-1][1], rank+1)
            if name == "e":
                assert shared == site and len(stack) == 2 and top is None
                bottom = stack[0] if bottom is None else bottom
                assert stack[0] is bottom
                top = stack[-1]
            if name in target:
                assert site == calls[name] and len(target[name]) == 1
                uses[name] += 1
                assert target[name][0] == ("user" if stack[-1] is bottom else term[1])
        elif term[0] == "A":
            stack.append([(term[2], env), 0])
            term = term[1]
        else:
            _, name, term = term
            frame = stack.pop()
            arg, rank = frame
            if stack:
                stack[-1][1] = max(stack[-1][1], rank + 1)
            total += 1
            env = {**env, name: (tick, rank, arg)}
            if name == "e":
                assert rank == 0 and not stack and shared is None
                shared = tick
                calls = {}
            if name == "q":
                assert all(uses[n] == leaves*len(t) for n, t in target.items())
                assert frame is top and rank == 1 and env["q"][2][0] == pair
                assert read_word("x", arg[1]) == leaves
                top, latest = None, leaves
                leaves += 1
            if name in target:
                assert latest is not None
                calls[name] = tick
                assert rank == {"q": 1, "sel": 2, "a": 3, "t": 4, "dropV": 0}[name]
                assert (stack[-1] is bottom) == (to_next[name] == "user")
                if name == "t":
                    assert tick == calls["a"]+1
                if name == "a":
                    assert term[0:2] == ("L", "t") and read_word(*arg) == latest
                if name == "dropV":
                    assert arg[0] == a(loop, "a")
                    assert read_word(*arg[1]["a"][2]) == latest
            if name == "user":
                assert frame is bottom and not stack and rank <= 11
                assert leaves == 2**depth
                assert all(uses[n] == leaves*len(t) for n, t in target.items())
                return dict(initial=0, depth=depth, leaves=leaves, visits=tick+1,
                            pops=total, peak=peak, rank=rank)
    raise AssertionError("visit limit, no inference")


if __name__ == "__main__":
    assert __debug__
    # Use a divergent payload and a payload with an extra binder.
    ordinary = fork("w", OMEGA)
    nested = fork("w", lam("r", ap("r", "w", I)))
    assert lam("w", ordinary) == A
    labels = {encode(v) for j in range(10) for v in product((0, 1), repeat=j)}
    assert len(labels) == 2**10-1 and all(not steps(x) for x in labels)
    print(json.dumps(dict(machine=active(), speed=speeds(), two_ticks=ticks(),
                          lists=len(labels), branches=[words(j, ordinary) for j in range(3)],
                          nested=words(1, nested)), indent=2, sort_keys=True))
