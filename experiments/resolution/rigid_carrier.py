"""Finite check of the demanded addresses in the driver of rigid-carrier.md.

Terms are variable strings, pairs (application) or triples (abstraction).
Locally replace each literal subtree by a fresh stuck symbol. Weak-head
evaluation uses closures and never contracts under an unapplied lambda.
After each announced answer, continue down its unique child. A miss is a
failed test. This is not a decision procedure for productivity.
"""

from itertools import product


def ap(t, *args):
    for arg in args:
        t = (t, arg)
    return t


def lam(names, t):
    for v in reversed(names):
        t = ("lam", v, t)
    return t


I = lam("a", "a")
K = lam("ab", "a")
S = lam("abc", (("a", "c"), ("b", "c")))
B = lam("ab", ("b", "a"))
PAD = ap("s", "i", "i", "i", ap("k", "i", "i"))


def driver(tree, kind):
    q = lam("ski", (PAD, tree))
    d = lam("dr", (ap("r", *([I] * 9)), ap("r", "d", "d", "r", q, S, K, I)))
    state = ap("q", "s", "k", "i", "x")
    if kind == "direct":
        payload = lam("xb", ("b", ap("u", "v", "r", state)))
    else:
        payload = lam("fx", ("f", ap("u", "v", "r", "f", state)))
    r = lam("uvrqski", ap("q", I, I, I, PAD, payload))
    prefix = ap(d, d, r)
    if kind != "direct":
        prefix = (prefix, "free" if kind == "free" else B)
    return (prefix, "state")


def cuts(t, pos=""):
    yield pos, "stop"
    if isinstance(t, str):
        return
    if len(t) == 3:
        for i, sub in cuts(t[2], pos + "b"):
            yield i, lam(t[1], sub)
    else:
        for i, sub in cuts(t[0], pos + "l"):
            yield i, (sub, t[1])
        for i, sub in cuts(t[1], pos + "r"):
            yield i, (t[0], sub)


def demand(t, kind, bound):
    stack = []
    env = {}
    seen = 0
    opened = False
    for _ in range(50000):
        if isinstance(t, str):
            if t in env:
                t, env = env[t]
            elif t in ("stop", "state"):
                return t, seen
            else:
                assert t == ("free" if kind == "free" else "bound")
                assert opened == (kind != "free") and len(stack) == 1
                seen += 1
                if seen == bound:
                    return "limit", seen
                t, env = stack.pop()
                opened = False
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        else:
            if not stack:
                assert kind != "free" and not opened
                opened = True
                stack.append(("bound", {}))
            env = {**env, t[1]: stack.pop()}
            t = t[2]
    raise RuntimeError("step cap")


def trees(n):
    if n == 1:
        yield from "ski"
    else:
        for i in range(1, n):
            yield from product(trees(i), trees(n - i))


def check(kind):
    total = address = 0
    histogram = [0] * 4
    for tree in [t for n in range(1, 4) for t in trees(n)] + [
        (("s", "i"), ("k", ("i", "s"))),
        (("s", "i"), "i"),
        ((("s", "i"), "i"), (("s", "i"), "i")),
    ]:
        root = driver(tree, kind)
        assert demand(root, kind, 6)[0] == "limit"
        total += 1
        for pos, term in cuts(root):
            status, n = demand(term, kind, 4)
            if pos == "r":
                assert status == "limit"
            else:
                assert status == "stop", (kind, tree, pos, status)
                address += 1
                histogram[n] += 1
    print(kind, "trials", total, "demanded", address, "earlier answers", histogram)


if __name__ == "__main__":
    for mode in ("direct", "free", "specialized"):
        check(mode)
