"""Controls for the two binder histories and the cut in padded-minimum.md.

Use de Bruijn terms. Words are tuples of preorder numbers and brackets
('A', word) or ('R', word). No controller is executed here.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from payments import (
    B, D, I, KEY, M, P, Y, app, at, bind, candidate, delay, field, head, path, round_at,
)
from walk_words import binder, contract, kind, positions, redexes


def decorate(x):
    labels = iter(range(sum(1 for _ in positions(x))))

    def go(t):
        word = (next(labels),)
        return word, tuple(map(go, t)) if isinstance(t, tuple) else t

    return go(x)


def bare(t):
    _, u = t
    return tuple(map(bare, u)) if isinstance(u, tuple) else u


def charge(word):
    return sum(1 + charge(a[1]) for a in word if isinstance(a, tuple))


def maximum(t):
    word, u = t
    costs = [charge(word)]
    if isinstance(u, tuple):
        costs.extend(map(maximum, u))
    return max(costs)


def raise_indices(t, n, depth=0):
    word, u = t
    if isinstance(u, tuple):
        return word, tuple(raise_indices(v, n, depth + (len(u) == 1)) for v in u)
    return word, u+n if isinstance(u, int) and u >= depth else u


def insert(t, value, binder, depth=0):
    word, u = t
    if isinstance(u, tuple):
        return word, tuple(insert(v, value, binder, depth + (len(u) == 1)) for v in u)
    if u == depth:
        arg, tree = raise_indices(value, depth)
        return word + (("A", binder),) + arg, tree
    return word, u-1 if isinstance(u, int) and u > depth else u


def advance(t, chosen):
    """Inside first. Compare unlabelled results with the payments interpreter."""
    original = bare(t)
    old = maximum(t)
    paid = {}

    def go(node, p):
        word, u = node
        if not isinstance(u, tuple):
            return node
        children = tuple(go(v, p+str(i)) for i, v in enumerate(u))
        if p not in chosen:
            return word, children
        (binder, (body,)), value = children
        paid[p] = binder
        value_word, tree = insert(body, value, binder)
        return word + (("R", binder),) + value_word, tree

    out = go(t, "")
    assert chosen == set(paid)
    assert bare(out) == round_at(original, chosen)
    assert all(charge(w) <= old for w in paid.values())
    assert maximum(out) <= old + len(chosen)*(4*old+2)
    return out, paid


def operand(n):
    # The left binder survives. The right binder must come from outside.
    supply = B
    for _ in range(n):
        supply = (I, supply)
    t = decorate((bind("v", (B, "v")), supply))
    while bare(t) != P:
        p = head(bare(t))
        if p == "" and bare(t)[0] == B:
            p = "1" + head(bare(t)[1])
        t, _ = advance(t, {p})
    ((left, _), (right, _)) = t[1]
    assert charge(left) == 0 and charge(right) == 1 + 2*n
    after, paid = advance(t, {""})
    assert paid[""] == left
    k = head(bare(after))
    assert at(bare(after), k) == (B, M)
    _, second = advance(after, {k})
    assert second[k][1:] == (("A", left),) + right
    assert charge(second[k]) == 1 + charge(left) + charge(right)
    return charge(second[k])


def trial(n):
    x = candidate(n)
    t = decorate(x)
    cost = 0
    product = 1
    counts = []
    for chosen in path(x, B, D, P):
        t, paid = advance(t, chosen)
        counts.append(len(paid))
        cost = max(cost, *(charge(w) for w in paid.values()))
        product *= 4*len(chosen) + 1
    assert len(counts) == 8 and bare(t) == field(n, Y)
    for r in redexes(bare(t)):
        node = t
        for bit in r+"0":
            node = node[1][int(bit)]
        cost = max(cost, charge(node[0]))
    assert cost > 0
    assert 2*max(cost, maximum(t))+1 <= product
    return counts, cost


def pending(n, old):
    # All actual fillings are closed. The free name is only for the path.
    return (((field(n, old)[0],), I), P)


def ninth_round():
    x = app(B, M, B, D, I, P)
    y = pending(18, x)
    u = pending(0, x)
    expected = field(18, u)
    [slot] = [p for p, v in positions(pending(18, "child")) if v == "child"]
    t = decorate(y)
    charges = []
    for step in range(1, 9):
        inner = at(bare(t), slot)
        pos = slot + head(inner)
        marked = {pos}
        if step == 6:
            # At the r supply also remove exactly the inserted guards.
            code = at(bare(t), pos+"0")
            marked.update(pos+"0"+p for p, v in positions(code)
                          if kind(v) == "a" and v[0] == I)
        if step == 8:
            # Supply the outer u. At the inner t supply take the fresh
            # old P, leaving the independent last argument untouched.
            [old] = [pos+"0"+p for p, v in positions(at(bare(t), pos+"0")) if v == P]
            marked.update({old, "0"})
        t, paid = advance(t, marked)
        charges.append(max(map(charge, paid.values())))
    assert bare(t) == expected
    assert charges == [0, 1, 2, 3, 8, 9, 11, 12]

    # The meet really is a reduct of F_c(y) with q = 18.
    other = field(36, y)
    for remaining in reversed(range(1, 19)):
        two_keys = (delay(remaining+18, KEY), delay(remaining, KEY))
        steps = {p+head(v) for p, v in positions(other) if v in two_keys}
        assert len(steps) == 4
        other = round_at(other, steps)
    assert other == expected

    # Charge the next B M only in the old child of the outer field.
    [place] = [p for p, v in positions(expected) if v == x]
    _, first = advance(t, {place+head(x)})
    assert at(x, head(x)) == (B, M)
    bill = charge(next(iter(first.values())))
    assert bill == 25 and bill > max(charges)
    return charges, bill


def reverse_step(pos, body, target, weights):
    """Project a path from the result back across one ordinary step."""
    if not target.startswith(pos):
        return target, weights
    cut = pos.count("1")
    suffix = target[len(pos):]
    t = body
    depth = 0
    for j in range(len(suffix)+1):
        if t == depth:
            end = cut + suffix[:j].count("1")
            return (pos + "1" + suffix[j:],
                    weights[:cut] + [sum(weights[cut:end])] + weights[end:])
        if j != len(suffix):
            depth += kind(t) == "l"
            t = t[int(suffix[j])]
    return pos + "00" + suffix, weights


def compressed(n):
    # Doubling the field operator n times hides 2^n fields above B v.
    # The outside substitution must be made before choosing the cut.
    dbl = bind("f x", ("f", ("f", "x")))
    op = bind("w", field(0, "w"))
    [slot] = [p for p, u in positions(field(0, "hole")) if u == "hole"]
    for _ in range(n):
        op = dbl, op
    src = bind("v", (op, (B, "v"))), B
    top = max(p.count("1") for p, _ in positions(src))
    trace = []
    term = src

    def fire(p):
        nonlocal term
        trace.append((p, at(term, p)[0][0]))
        term = contract(term, p)

    def expose(p, level):
        if level == 0:
            fire(p)
            return p+slot
        fire(p+"0")
        fire(p)
        return expose(expose(p, level-1), level-1)

    fire("")
    fixed = term
    stop = expose("", n)
    height = 2**n
    assert stop == slot*height and at(term, stop) == P
    for extra in (0, 1):
        target = stop+"1"
        widths = ([0]*(slot.count("1")-1)+[1])*height + [extra]
        for p, body in reversed(trace[1:]):
            target, widths = reverse_step(p, body, target, widths)
        assert at(fixed, target) == B and target == "11"
        assert widths == [height, extra]
        target, widths = reverse_step(*trace[0], target, widths)
        assert target == "1" and widths == [height+extra]
    return height, top


def order_test():
    # Both supplies can be made first. Working inside the lambda
    # before consuming it can extend the path to its own variable.
    def nest(k, value):
        for _ in range(k):
            value = (I, value)
        return value

    def depth(t):
        return max(p.count("1") for p, _ in positions(t))

    outer = bind("x", (bind("y", field(0, (B, "y"))), nest(22, "x")))
    src = outer, nest(30, B)
    nodes = dict(positions(src))
    lengths = [p[len(binder(nodes, p)):].count("1") for p, v in nodes.items()
               if isinstance(v, int)]
    cap = max(lengths) - 1
    assert cap == 22
    start = decorate(src)
    left, _ = advance(start, {""})
    right, _ = advance(start, {"00"})
    a, _ = advance(left, {""})
    b, _ = advance(right, {""})
    assert a == b and bare(a) == field(0, (B, nest(52, B)))
    before, after = depth(src), depth(bare(a))
    chosen, other = depth(bare(left)), depth(bare(right))
    assert max(chosen-before, after-chosen) <= cap < after-other
    return cap, (before, chosen, after), (before, other, after)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("per-step cap, outer first, inner first", order_test())
    print("B M charges", [operand(n) for n in range(5)])
    for n in (0, 1, 18):
        print("trial", n, "selections and charge", trial(n))
    print("written rounds and next B M", ninth_round())
    controls = [compressed(n) for n in (0, 2, 4, 5)]
    assert controls[-1][0] > controls[-1][1]
    print("fields and source right depths", controls)


if __name__ == "__main__":
    main()
