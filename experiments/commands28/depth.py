"""Independent bounded observer for the one-sort systems control.

This does not reuse ``verify``'s partition refinement as the equality test.
It imports the solver and option generator, builds finite-depth observations of the
returned rational graph, and checks every equation at depths 0..10.  It also
adds cyclic constructor/projection systems absent from the supplied pool.
The result is bounded evidence, not a proof of the infinite-tree claim.
"""

from importlib.util import module_from_spec, spec_from_file_location
from functools import lru_cache
from pathlib import Path
import random

SRC = Path(__file__).with_name('systems.py')
spec = spec_from_file_location('candidate_systems', SRC)
mod = module_from_spec(spec)
spec.loader.exec_module(mod)


def finite_observer(graph, tag):
    """Finite observer independent of ``classes`` in systems.py."""
    @lru_cache(maxsize=None)
    def observe(node, depth):
        row = graph[node]
        if depth <= 0:
            return (row[0], tag[node])
        return (row[0], tag[node], tuple(observe(child, depth - 1)
                                        for child in row[1:]))
    return observe


def same_bare(graph, x, y):
    """Coinductive equality of the returned constructor graph, ignoring tags."""
    todo, seen = [(x, y)], set()
    while todo:
        i, j = todo.pop()
        if (i, j) in seen:
            continue
        seen.add((i, j))
        left, right = graph[i], graph[j]
        if left[0] != right[0] or len(left) != len(right):
            return False
        todo.extend(zip(left[1:], right[1:]))
    return True


def run_case(name, system):
    roots, graph, tag, rounds = mod.solve(system)
    # Use an independent coinductive graph walk to choose V branches; equality
    # of every returned equation is then checked independently by observations.
    b = len(system) + 2
    a = len(system)
    d = len(system) + 1

    def expected_root(row):
        op, *args = row
        ys = [roots[j] for j in args]
        if op == '=':
            return ys[0]
        if op in ('L', 'R'):
            value = graph[ys[0]]
            if value[0] == 'P':
                return value[1 if op == 'L' else 2]
            return b
        if op == 'V':
            w, z = ys
            if same_bare(graph, z, b):
                return b
            if not same_bare(graph, w, b) and same_bare(graph, z, a):
                return d
            return a
        # Constructor equations have no expected node with identical identity;
        # compare the constructor and children as observed terms below.
        return None

    # The cache is local to this run and only memoizes the independent finite
    # observer; it does not share the candidate's partition refinement.
    cached_obs = finite_observer(graph, tag)
    for depth in range(11):
        for i, row in enumerate(system):
            x = roots[i]
            op, *args = row
            if op in ('=', 'L', 'R', 'V'):
                y = expected_root(row)
                assert cached_obs(x, depth) == cached_obs(y, depth), (name, i, depth, row)
            elif op in ('a', 'd'):
                assert graph[x] == (op,) and tag[x] == 0
            elif op in ('P', 'J'):
                ys = [roots[j] for j in args]
                rowx = graph[x]
                assert rowx[0] == op, (name, i, depth, row, rowx)
                assert len(rowx[1:]) == len(ys)
                # Decorations in the proposed algebra are copied from the
                # right child for P and the only child for J.
                assert tag[x] == tag[rowx[-1]]
                for actual, wanted in zip(rowx[1:], ys, strict=True):
                    assert cached_obs(actual, depth - 1) == cached_obs(wanted, depth - 1), (name, i, depth, row)
            else:
                raise AssertionError((name, i, row))
    return rounds


def cases():
    # Constructor and projection cycles, including cycles whose projected
    # value is unconstrained and cycles with a V dependency.
    hand = [
        ('alias', [('=', 0)]),
        ('proj-cycle', [('L', 1), ('P', 0, 0)]),
        ('nested-proj', [('L', 1), ('R', 2), ('P', 0, 1)]),
        ('constructor-cycle', [('J', 0)]),
        ('two-constructor-cycle', [('P', 1, 0), ('J', 0)]),
        ('v-cycle-a', [('V', 0, 1), ('=', 4)]),
        ('v-cycle-b', [('V', 0, 0)]),
        ('mixed', [('V', 0, 1), ('P', 0, 2), ('L', 1), ('J', 3)]),
        ('deep', [('P', 1, 2), ('V', 0, 3), ('J', 1), ('R', 0)]),
    ]
    yield from hand
    rng = random.Random(20261228)
    # Single-op flattened systems with arbitrary aliases to constants and
    # arbitrary cyclic dependencies.  This expands the supplied tests without
    # changing the candidate code.
    for n in (4, 7, 12, 24):
        pool = mod.options(n, range(n + 6))
        for j in range(1000):
            yield f'random-{n}-{j}', [rng.choice(pool) for _ in range(n)]


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run_case('atom-smoke', [('a',), ('d',)])
    counts = {}
    for name, system in cases():
        rounds = run_case(name, system)
        counts[rounds] = counts.get(rounds, 0) + 1
    print({'cases': sum(counts.values()), 'rounds': counts, 'depth': 10})


if __name__ == '__main__':
    main()
