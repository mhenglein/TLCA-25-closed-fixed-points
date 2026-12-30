"""Literal-field check for the relaxed selector control.

The first component is an actual finite `payments.field` term. A single
selector can retain the old component or expose that field, but it cannot
make both the B path's endpoint and the A path's endpoint literal field
states. This records the boundary between the useful relaxed control and the
installed field target.
"""

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from heights import I, app, bind
from payments import field, KEY, P
from walk_words import contract, kind, positions, redexes
from control import PAIR, K2, FST, at, beta, make_family


def gen_field(term):
    body = app(PAIR, field(0, 'x'), 'x')
    return app(bind('x', body), term)


def source(term):
    return app(FST, gen_field(term))


def count_nodes(term):
    return sum(1 for _ in positions(term))


def show(depth=3):
    family = make_family(depth)
    for j in range(depth):
        nxt = family[j + 1]
        src = source(nxt)
        exposed = beta(src, '1')
        old = at(exposed, '11')
        first = at(exposed, '10')
        actual = field(0, nxt)
        print('j', j, 'source nodes', count_nodes(src),
              'old equality', old == nxt,
              'first component is literal field', first == actual,
              'outer redexes', sorted(redexes(exposed))[:6])
        # K2 route returns the old input and erases the field component.
        selected = exposed
        for _ in range(5):
            rs = redexes(selected)
            if not rs:
                break
            p = min(rs, key=lambda x: (len(x), x))
            selected = contract(selected, p)
            if selected == nxt:
                break
        print('  selector result is old', selected == nxt,
              'field retained after selector', actual in [u for _, u in positions(selected)])
        # If the selector is switched to K1, the route exposes the field but
        # has no old-input endpoint. This is the exact one-selector obstacle.


if __name__ == '__main__':
    show()
