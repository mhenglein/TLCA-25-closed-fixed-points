"""Literal replay vs the closed-form kernel for tuple selectors. Python 3.12."""
from itertools import product


# Integers are bound indices, strings are free. The terms substituted in these
# scripts have no external binder references (free parameters are allowed).
def lam(t):
    return (t,)


def app(f, a):
    return f, a


def subst(t, arg, depth=0):
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        if t == depth:
            return arg
        return t - (t > depth)
    return tuple(subst(x, arg, depth + (len(t) == 1)) for x in t)


def contract(t):
    f, x = t
    if not isinstance(f, tuple) or len(f) != 1:
        return None
    return subst(f[0], x)


def selector(n, j):
    out = n - 1 - j
    for _ in range(n):
        out = lam(out)
    return out


def pack(args):
    t = 0
    for a in args:
        t = app(t, a)
    return lam(t)


def wrap(t, count):
    for _ in range(count):
        t = app("p", t)
    return t


def decorate(names, weights):
    # binder, receiver, application nodes in order, fields in order
    n = len(names)
    t = wrap(0, weights[1])
    for i, name in enumerate(names):
        t = wrap(app(t, wrap(name, weights[2+n+i])), weights[2+i])
    return wrap(lam(t), weights[0])


def use_field(t, n):
    # Replay exactly one pair opening, then n selector contractions. Descend
    # through p wrappers, including those surrounding an entire application.
    t = contract(t)
    if t is None:
        return None

    def consume(u, k):
        if u[0] == "p":
            v = consume(u[1], k)
            return None if v is None else app("p", v)
        if k == 1:
            return contract(u)
        f = consume(u[0], k-1)
        return None if f is None else contract(app(f, u[1]))

    return consume(t, n)


def replay(f, t, n):
    body, = contract(app(f, t))
    fields = []
    for _ in range(n):
        body, arg = body
        v = use_field(arg, n)
        if v is None:
            return None
        fields.append(v)
    assert body == 0
    return pack(reversed(fields))


def components(mapping):
    labels = list(range(len(mapping)))
    for i, j in enumerate(mapping):
        src, dst = labels[i], labels[j]
        labels = [dst if a == src else a for a in labels]
    return tuple("v" + str(i) for i in labels)


def main():
    maps = checks = accepted = 0
    for n in range(1, 5):
        for mapping in product(range(n), repeat=n):
            maps += 1
            f = lam(pack(app(1, selector(n, j)) for j in mapping))
            names = components(mapping)
            assert replay(f, pack(names), n) == pack(names)
            # Fill all coordinates with the same variable. Extra independent
            # recolourings are available precisely between components.
            flat = ("x",)*n
            assert replay(f, pack(flat), n) == pack(flat)
            for weights in product(range(2), repeat=2+2*n):
                t = decorate(flat, weights)
                actual = replay(f, t, n) == t
                fields = weights[2+n:]
                predicted = not any(weights[:2+n]) and all(
                    fields[i] == fields[j] for i, j in enumerate(mapping))
                assert actual == predicted, (mapping, weights)
                checks += 1
                accepted += actual
            # Additional nonbinary positive tests, one value per component.
            for fields in (tuple(int(q[1:])+2 for q in names), (7,)*n):
                t = decorate(names, (0,)*(2+n)+fields)
                assert replay(f, t, n) == t
    print(maps, 'maps,', checks, 'binary decorations,', accepted, 'accepted,',
          2*maps, 'nonbinary checks')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required')
    main()
