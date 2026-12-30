"""Finite relaxed residual-grid control.

The source u_j has two short partial routes. One route projects a selector
through a generated pair and returns u_(j+1). The other route develops only
the first component and leaves a duplicate u_(j+1) in a growing exterior.
This is deliberately a relaxed field context. It tests the duplication
mechanism before imposing the literal Omega/c/V/P field boundary.
"""

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from heights import I, app, bind
from walk_words import contract, kind, positions, redexes


PAIR = bind('a b p', app('p', 'a', 'b'))
K2 = bind('a b', 'b')
FST = bind('p', app('p', K2))


def at(term, path):
    for bit in path:
        term = term[int(bit)]
    return term


def grow(term):
    # One beta step exposes a new inert pair around term.
    return app(bind('x', app(PAIR, I, 'x')), term)


def gen(term):
    # One beta step exposes Pair (grow term) term.
    return app(bind('x', app(PAIR, grow('x'), 'x')), term)


def make_family(depth):
    terms = [I]
    for _ in range(depth):
        terms.append(app(FST, gen(terms[-1])))
    # The recursive construction is backwards. Expose u_0 first.
    return list(reversed(terms))


def pick(term, predicate):
    matches = [p for p, u in positions(term) if p in redexes(term) and predicate(p, u)]
    assert len(matches) == 1, (matches, sorted(redexes(term)))
    return matches[0]


def beta(term, path):
    assert path in redexes(term), (path, redexes(term))
    return contract(term, path)


def b_step(term):
    # First expose the generated pair, then run FST through Pair/K2.
    term = beta(term, '1')
    # Shortest redex first follows the exposed selector spine. Inner redexes
    # in the carried u_(j+1) are strictly deeper and remain untouched.
    target = make_family_target(term)
    while term != target:
        term = beta(term, min(redexes(term), key=lambda path: (len(path), path)))
    return term


def make_family_target(term):
    # The post-Gen term is FST applied to Pair(grow u) u. Its selected result
    # is the second payload, which is the right argument of the outer Pair.
    return at(term, '11')


def a_step(term):
    # Expose Pair (grow z) z, then fire only the grow redex in its left slot.
    term = beta(term, '1')
    p = pick(term, lambda path, node: path == '10')
    term = beta(term, p)
    return term


def count_nodes(term):
    return sum(1 for _ in positions(term))


def second_component(term):
    # After A, the FST argument is Pair(grown, old). Locate the application
    # of Pair and return its second argument by its final syntactic shape.
    # The outer term is FST applied to Pair. Pair's body has three binders,
    # hence the two user arguments are the second and third application arms.
    return at(term, '11')


def relaxed_grid(depth):
    family = make_family(depth)
    for j in range(depth):
        source = family[j]
        nxt = family[j + 1]
        right = b_step(source)
        assert right == nxt, (j, sorted(redexes(source)), sorted(redexes(right)))
        left = a_step(source)
        assert second_component(left) == nxt
        print(j, 'u', count_nodes(source), 'next', count_nodes(nxt),
              'A-end', count_nodes(left), 'exterior-minus-old',
              count_nodes(left) - count_nodes(nxt))


if __name__ == '__main__':
    relaxed_grid(10)
