"""Same control with the finite resolution list wrapper from payments.py."""

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from heights import I, OMEGA, app, bind
from payments import attach, P
from walk_words import contract, positions, redexes

G = app(I, I)
Z = bind('z', app(G, app('z', 'z')))
D = app(Z, Z)
A = I


def c(term):
    return app(bind('w', A), term)


def R_term():
    old = app(app('r', 'r'), app(G, 't'))
    return bind('r t', attach(c('t'), old, P))


R = R_term()


def at(term, path):
    for bit in path:
        term = term[int(bit)]
    return term


def wrap(term):
    return app(G, term)


def state(j):
    t = D
    for _ in range(j):
        t = wrap(t)
    return app(app(R, R), t)


def node_count(term):
    return sum(1 for _ in positions(term))


def assert_closed(term):
    # `bind` compiles all names to de Bruijn indices. This rejects any
    # accidental free-name placeholder in the proposed closed control.
    assert all(not isinstance(u, str) for _, u in positions(term))


def only_d_path(term):
    hits = [p for p, u in positions(term) if u == D]
    assert len(hits) == 1, (len(hits), hits)
    return hits[0]


def b_step(term):
    path = only_d_path(term)
    assert path in redexes(term), (path, redexes(term)[:12])
    return contract(term, path), path


def a_step(term):
    assert '0' in redexes(term), sorted(redexes(term))[:12]
    first = contract(term, '0')
    assert '' in redexes(first), sorted(redexes(first))[:12]
    return contract(first, ''), ('0', '')


def check(depth=8):
    rows = []
    for j in range(depth):
        source = state(j)
        nxt = state(j + 1)
        assert_closed(source)
        assert_closed(nxt)
        right, dpath = b_step(source)
        assert right == nxt
        left, apath = a_step(source)
        tj = D
        for _ in range(j):
            tj = wrap(tj)
        expected = attach(c(tj), nxt, P)
        assert_closed(expected)
        assert left == expected, (j, apath)
        rows.append((j, node_count(source), node_count(nxt), node_count(left) - node_count(nxt)))
        print(j, 'u_j', rows[-1][1], 'u_next', rows[-1][2],
              'literal-list exterior', rows[-1][3], 'd-path', dpath)
    assert all(rows[i][2] < rows[i+1][2] for i in range(len(rows)-1))
    assert all(rows[i][3] < rows[i+1][3] for i in range(len(rows)-1))
    return rows


if __name__ == '__main__':
    check()
