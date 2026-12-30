"""Reset collision for the ordered-history labels.

This is a finite label control, not the installed v2 self-enumerator.
Run with Python 3.12 from the TLCA project root or this directory.
"""
from pathlib import Path
import sys

PROJECT = Path(__file__).resolve().parents[4].parent
sys.path.insert(0, str(PROJECT / 'experiments' / 'resolution'))

from padded_minimum import decorate, advance, bare, charge  # noqa: E402
from payments import bind, app, I  # noqa: E402
from walk_words import redexes  # noqa: E402


def at_decorated(tree, path):
    for bit in path:
        tree = tree[1][int(bit)]
    return tree


def wrapper_chain(count):
    """A real beta prefix which puts count R entries on an inner lambda."""
    if count == 0:
        return bind('x', 'x')
    return app(bind('a', wrapper_chain(count - 1)), I)


def input_term(count):
    # The target redex is under q. The wrapper chain is reduced first,
    # leaving ((lambda x.x) I) with a large ordered-history word.
    copied = bind('q', app(wrapper_chain(count), I))
    return app(bind('z', app('z', 'z')), copied)


for m in (0, 1, 5, 20):
    source = decorate(input_term(m))

    # Reduce the real administrative wrapper redexes inside the right copy,
    # deepest first. The remaining redex at path 10 is the target and is held.
    while True:
        wrapper_redexes = [p for p in redexes(bare(source))
                           if p.startswith('1') and p != '10']
        if not wrapper_redexes:
            break
        source, _ = advance(source, {max(wrapper_redexes, key=len)})

    after_duplication, _ = advance(source, {''})
    before_left = at_decorated(after_duplication, '000')[0]
    before_right = at_decorated(after_duplication, '100')[0]
    assert before_left == before_right
    assert sum(1 for entry in before_left if isinstance(entry, tuple)) == m

    before_open, before_paid = advance(after_duplication, {'00', '10'})
    assert before_paid['00'] == before_paid['10'] == before_left

    reset = decorate(bare(after_duplication))
    reset_left = at_decorated(reset, '000')[0]
    reset_right = at_decorated(reset, '100')[0]
    assert reset_left != reset_right

    after_reset, after_paid = advance(reset, {'00', '10'})
    assert after_paid['00'] == reset_left
    assert after_paid['10'] == reset_right
    print(f'm={m}: before={before_left!r},{before_right!r}; '
          f'before_charge={charge(before_left)}; '
          f'after={after_paid["00"]!r},{after_paid["10"]!r}; '
          f'after_charge={charge(after_paid["00"]), charge(after_paid["10"])}')
