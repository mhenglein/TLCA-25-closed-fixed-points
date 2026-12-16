"""§86. Check possible sources of the first protected call.

One process, small padded lists. No enumeration of arbitrary reductions.
Each erased tagged contraction is checked against direct substitution.
"""
from itertools import count, combinations

from box_words import number, plain, stats
from check import ap, counts, i, k, k2, lam, step
from late_width import build, probe, top, whsteps
from origin_cycles import at
from swap_streams import tagged


def chain(g, depth):
    a = g
    for _ in range(depth-1):
        a = (ap(a, 0),)
    return ap(a, i)


def position(n):
    # Application origins along the chain are at these paths.
    return (0, 0)*n


def letter(term, loc=()):
    return top(at(term, loc)[0])[-1]


def apply_subset(t, js):
    for j in sorted(js, reverse=True):
        t = tagged(t, position(j))
    return t


def subsets(gate):
    g = gate[0]
    for n in range(1, 6):
        orig = number(chain(g, n), count())
        for size in range(n+1):
            for js in combinations(range(n), size):
                v = apply_subset(orig, js)
                left = [letter(orig, position(j)) for j in range(n) if j not in js]
                if not left:
                    assert plain(v) == step(gate)
                    stats["full openings"] += 1
                else:
                    assert plain(v) == chain(g, len(left))
                    for a, original in enumerate(left):
                        w = apply_subset(v, set(range(len(left)))-{a})
                        assert plain(w) == gate and letter(w) == original
                        stats["surviving origins"] += 1
                stats["parallel subsets"] += 1


def duplicate(gate, early):
    g = gate[0]
    # Y = λf y b.(λq.b J(q) (f q K)) y. The control swaps b and y.
    order = (0, k) if early else (k, 0)
    body = ap(1+int(not early), g[0], ap(3, *order))
    r = ap((body,), int(early))
    y = (((r,),),)
    args = (i, k2) if early else (k2, i)
    outer = (ap(0, ap(0, i), *args),)
    v = number(ap(outer, y), count())
    src = (1, 0, 0, 0)
    old = letter(v, src)
    w = whsteps(v, 4)
    # Leave the first root alone. Simplify under it. Expose the second
    # awaiting application and simplify just that operator.
    w = whsteps(w, 5, (0, 0))
    w = whsteps(w, 2, (0, 0, 0, 0))
    assert plain(w) == chain(g, 2)
    assert letter(w) == letter(w, (0, 0)) == old
    for p in ((), (0, 0)):
        assert plain(tagged(w, p)) == gate
        stats["two choices from one source"] += 1
    assert plain(apply_subset(w, (0, 1))) == step(gate)

    z = tagged(v, src)
    z = whsteps(z, 3)
    if early:
        # (λb.b ...) K2, then (λv.v) ..., then (λb.b ...) K,
        # then a constant abstraction with unused binder.
        assert plain(z)[1] == k2
        z = whsteps(z, 2)
        assert plain(z)[0] == i
        z = whsteps(z, 3)
        assert plain(z)[1] == k
        z = whsteps(z, 2)
        assert lam(plain(z)[0]) and plain(z)[0] == (step(gate),)
        z = whsteps(z, 1)
        assert plain(z) == step(gate)
        stats["initial steps forcing a pair"] += 1
    else:
        # In the swapped order a further root can still be retained.
        z = whsteps(z, 5)
        assert plain(z)[1] == i
        z = whsteps(z, 2, (0, 0))
        assert plain(z) == gate and letter(z) != old
        stats["swapped-order gates"] += 1


if __name__ == "__main__":
    for m in (1, 2):
        probe(m)
        _, v0 = build(m)
        subsets(v0)
        duplicate(v0, True)
        duplicate(v0, False)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
