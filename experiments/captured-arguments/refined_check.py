"""Check actual splitting, the finite product argument and the path bound."""
from functools import lru_cache
from itertools import product
from random import Random
import json

from background_check import (OMEGA, ap, head, inst, isapp, islam, lam, paths, steps,
                              swap, walk, complete)
from nested_check import Q
from sites_check import free, insert, paint
from zeros_check import follow, path, replace


half = ap("d", "d", "z")
D = lam("d z", ap(half, half))
J = ap(D, D)
top = ap(J, "z")
assert not steps(D) and head(head(top)) == ap(top, top)


def make_fixed(layer):
    d = lam("d", layer(ap("d", "d")))
    a = ap(d, d)
    assert head(a) == layer(a)
    return a


def L(x, y):
    return ap(Q, swap(ap(J, x), ap(J, y)))


A0 = make_fixed(lambda x: L(x, x))
A1 = make_fixed(lambda x: ap(J, x))


def tree(t, at=()):
    # Return the argument sites of the leaves, including below contracted links.
    assert isapp(t)
    op, x = t
    if op == J:
        return [(at+(1,), x)]
    if islam(op):
        inner = tree(op[0])
        assert len(inner) >= 2 and all(v == 0 for _, v in inner)
        return [(at+(1,), x)]
    return tree(op, at+(0,)) + tree(x, at+(1,))


def check_j():
    pool, _ = walk(top, lambda _: None, bound=7, cap=10000)
    moves = forks = below = names = 0
    for t in pool:
        links = tree(t)
        assert all(v == "z" for _, v in links)
        assert len(links) == len(paths(t, "z"))
        labels = []
        u = paint(t, labels)
        assert [v for _, v in tree(u)] == labels
        names += len(labels)
        # Inspect all immediate reducts with separately marked operands.
        for v in steps(u):
            moved = [x for _, x in tree(v)]
            assert set(moved) == set(labels) and moved[-1] == labels[-1]
            moves += 1
            forks += int(len(moved) > len(labels))
        # Every leaf admits an expansion doubling that very label or more.
        for w, x in tree(u):
            link = follow(u, w[:-1])
            if link[0] == J:
                link = head(link)
            else:
                below += 1
            got = replace(u, w[:-1], head(link))
            tips = [y for _, y in tree(got)]
            assert tips.count(x) >= 2 and set(tips) == set(labels)
            assert tips[-1] == labels[-1]
    return dict(through_seven=len(pool), edges_out=moves, growing_edges=forks,
                selected=names, starts_with_binder=below)


def graft(c, children):
    out = c
    for (p, _), v in zip(tree(c), children, strict=True):
        out = replace(out, p, v)
    return out


def product_test():
    # A1 reduces to J A1. A further J expansion works with A1 untouched.
    # Keep shortest traces to replay those comparisons on literal terms.
    tours = {top: [top]}
    todo = [top]
    for t in todo:
        if len(tours[t]) < 5:
            for u in steps(t):
                if u not in tours:
                    tours[u] = tours[t]+[u]
                    todo.append(u)
    for t, road in tours.items():
        v = A1
        for r in road:
            w = insert(r, {"z": A1})
            assert w in steps(v)
            v = w
    exteriors = [v for v in todo if len(tours[v]) < 4]
    terms = subsets = selections = partial = 0
    # Each exterior has one or two current leaves. Use independent child reducts.
    for c in exteriors:
        slots = tree(c)
        for a in todo:
            for b in (todo if len(slots) == 2 else [None]):
                kids = [a] + ([] if b is None else [b])
                t = graft(c, kids)
                labels = []
                named = paint(t, labels)
                sites = [p+q for (p, _), v in zip(slots, kids, strict=True)
                         for q, _ in tree(v)]
                assert len(sites) == len(labels)
                terms += 1
                # Verify the individual factorization and its joining path.
                for i, ((p, _), v) in enumerate(zip(slots, kids, strict=True)):
                    for q, _ in tree(v):
                        x = follow(named, p+q)
                        single = insert(named, {y: A1 for y in labels if y != x})
                        left = replace(insert(c, {"z": A1}), p, "input")
                        right = replace(insert(v, {"z": A1}), q, x)
                        product = insert(left, {"input": right})
                        for j, ((w, _), sibling) in enumerate(zip(slots, kids, strict=True)):
                            if i != j:
                                assert follow(product, w) == A1
                                for r in tours[sibling]:
                                    new = insert(r, {"z": A1})
                                    assert new in steps(follow(product, w))
                                    product = replace(product, w, new)
                        assert product == single
                        selections += 1
                # Any subgroup on the diagonal. Localizing any one of its
                # members gives that same individual opening, not a new value.
                for mask in range(1, 2**len(labels)):
                    used = {x for i, x in enumerate(labels) if mask & (1 << i)}
                    g = insert(named, {y: A1 for y in labels if y not in used})
                    for x in used:
                        h = insert(g, {y: A1 for y in used if y != x})
                        assert h == insert(named, {y: A1 for y in labels if y != x})
                        partial += 1
                    subsets += 1
    return dict(outer_terms=len(exteriors), child_terms=len(todo), products=terms,
                openings=selections, nonempty_subsets=subsets, tests=partial)

@lru_cache(maxsize=4096)
def zero(t):
    if free(t):
        return False
    seen = set()
    for _ in range(64):
        if islam(t):
            return False
        if t in seen:
            return True
        seen.add(t)
        prefix = t
        while isapp(prefix):
            if prefix in (A0, A1) or prefix[0] in (Q, J):
                return True
            prefix = prefix[0]
        t = head(t)
        assert t is not None
    raise AssertionError("zero undecided")


@lru_cache(maxsize=4096)
def holes(t):
    def visit(u, w):
        if zero(u):
            yield w
        elif isinstance(u, tuple):
            for j, c in enumerate(u):
                yield from visit(c, w+(j,))
    return tuple(p for j, v in enumerate(t) for p in visit(v, (j,)))


def locate(t, n, b):
    if n == 0 and t == b:
        yield ()
        return
    h = holes(t)
    if len(h) == 2 and zero(t[0]):
        assert h == ((0,), (1,))
        h = ((1,),)
    if len(h) == 1 or (len(h) == 2 and n):
        for p in h:
            for w in locate(follow(t, p), n-(len(h) == 2), b):
                yield p+w


def power(t, n):
    u = "z"
    for _ in range(n):
        u = insert(t, {"z": u})
    return u


def redexes(t, address=()):
    if isinstance(t, tuple):
        for j, v in enumerate(t):
            yield from redexes(v, address+(j,))
        if isapp(t) and islam(t[0]):
            yield address


def sample(t, rng):
    # Do not materialize a term of this size at every possible successor.
    addr = rng.choice(tuple(redexes(t)))
    u = follow(t, addr)
    result = inst(u[0][0], u[1])
    return replace(t, addr, result)


def decoder():
    seed = 170425
    rng = Random(seed)
    states, _ = walk(swap("X", "Y"), lambda _: None, cap=80)
    js, _ = walk(top, lambda _: None, bound=5, cap=1000)
    qs, _ = walk(ap(Q, "arg"), lambda _: None, bound=4, cap=200)
    jlist = sorted(js, key=repr)
    qlist = sorted(qs, key=repr)
    fillers = (OMEGA, A0, A1)
    trials = full = duplicates = moves = 0
    most = peak = 0
    for i, r in enumerate(sorted(states, key=repr)):
        assert not zero(insert(r, {"X": A0, "Y": A1})[0])
        shape = rng.choice(qlist)
        jt = rng.choice(jlist)
        j = i % 3
        a = fillers[j]
        chosen = tree(jt)[-1][0]
        selected = replace(insert(jt, {"z": a}), chosen, "z")
        opened = insert(r, {"X": selected, "Y": ap(J, A0)})
        layer = insert(shape, {"arg": opened})
        assert len(paths(layer, "z")) == 1
        for n in ((1, 2, 3) if i % 9 == 0 else (1, 2)):
            p = power(layer, n)
            b = fillers[(i+j+n) % len(fillers)]
            for stage in range(3):
                if stage == 0:
                    p = complete(p)
                else:
                    for _ in range(3):
                        p = sample(p, rng)
                        moves += 1
                t = insert(p, {"z": b})
                address = set(locate(t, n, b))
                assert len(address) <= 2**n
                assert any(follow(p, w) == "z" for w in address
                           if all_ok(p, w))
                assert all(follow(t, w) == b for w in address)
                size = len(paths(p, "z"))
                peak = max(peak, size)
                most = max(most, len(address))
                duplicates += int(size > 1)
                full += int(len(address) == 2**n)
                trials += 1
    return dict(seed=seed, states=len(states), trials=trials,
                individual_steps=moves, powers=[1, 2, 3], with_duplicates=duplicates,
                max_inputs=peak, max_answers=most, at_bound=full)


def all_ok(t, word):
    for a in word:
        if not isinstance(t, tuple) or a >= len(t):
            return False
        t = t[a]
    return True



def exact():
    # Exposed F^n with no J steps. The two holes at each R really are choices.
    values = [A0]
    left, right = ((1,)+path(swap("u", "v"), w)+(1,) for w in ("u", "v"))
    levels = []
    for n in range(6):
        p = "z"
        for _ in range(n):
            p = L(p, A0)
        hits = set()
        for word in product((0, 1), repeat=n):
            issued = p
            addr = ()
            for i, side in enumerate(word):
                at = follow(issued, addr)
                body = at[1]
                if side:
                    for _ in range(11):
                        body = head(body)
                issued = replace(issued, addr+(1,), body)
                take, leave = (right, left) if side else (left, right)
                assert follow(issued, addr+leave) == A0
                # values[l] unfolds the same single A0 to a full tree of height l.
                issued = replace(issued, addr+leave, values[n-1-i])
                addr += take
            assert follow(issued, addr) == "z"
            assert insert(issued, {"z": A0}) == values[n]
            hits.add(addr)
        assert len(hits) == 2**n
        assert set(locate(values[n], n, A0)) == hits
        levels.append(len(hits))
        values.append(L(values[-1], values[-1]))
    return levels


if __name__ == "__main__":
    print(json.dumps(dict(grammar=check_j(), products=product_test(), decoding=decoder(),
                          all_choices=exact()),
                     sort_keys=True, indent=2))
