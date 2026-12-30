"""Literal-field residual-grid control.

For a finite family, d = Z Z and d -> g[d] under one selected beta
contraction. The closed recursive term R R t has two independent routes.

* B_j contracts only the d occurrence inside t = g^j[d], producing
  u_(j+1) = R R g^(j+1)[d] in one round.
* A_j first contracts R R and then its exposed t redex, yielding the literal
  field Omega c(t) V(c(t),u_(j+1)) P while preserving the same u_(j+1)
  as the old child.

The field here is the finite pair V from the resolution controls. The
argument is a concrete boundary test for simultaneous growth, not a proof of
the installed self-enumerating list.
"""

import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from heights import I, OMEGA, app, bind, pair
from walk_words import contract, kind, positions, redexes


# G is a closed application-headed wrapper. It has an internal redex, but
# g[t] itself is not a root redex, so the selected d redex can be delayed.
G = app(I, I)
Z = bind('z', app(G, app('z', 'z')))
D = app(Z, Z)

# c(t) is intentionally left as a redex. Its syntax retains t in the key.
A = I
def c(term):
    return app(bind('w', A), term)


P = I


def R_term():
    # R = lambda r t. Omega c(t) pair(c(t), r r g[t]) P
    body = app(OMEGA,
               c('t'),
               pair(c('t'), app(app('r', 'r'), app(G, 't'))),
               P)
    return bind('r t', body)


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


def only_d_path(term):
    hits = [p for p, u in positions(term) if u == D]
    assert len(hits) == 1, (len(hits), hits)
    return hits[0]


def b_step(term):
    path = only_d_path(term)
    assert path in redexes(term), (path, redexes(term)[:12])
    return contract(term, path), path


def a_step(term):
    # R R is the application at path 0. Its reduction exposes a lambda at
    # the outer root. Contract that root in the second round.
    assert '0' in redexes(term), sorted(redexes(term))[:12]
    first = contract(term, '0')
    assert '' in redexes(first), sorted(redexes(first))[:12]
    second = contract(first, '')
    return second, ('0', '')


def expected_field(j):
    t = wrap(D) if j == 0 else None
    tj = D
    for _ in range(j):
        tj = wrap(tj)
    nxt_t = wrap(tj)
    nxt = app(app(R, R), nxt_t)
    return app(OMEGA, c(tj), pair(c(tj), nxt), P), nxt


def check(depth=12):
    rows = []
    for j in range(depth):
        source = state(j)
        nxt = state(j + 1)
        right, dpath = b_step(source)
        assert right == nxt, (j, dpath)
        left, apath = a_step(source)
        expected, old = expected_field(j)
        assert old == nxt
        assert left == expected, (j, apath)
        # The old child is the second pair payload. The remaining syntax is
        # the list/exterior region, including both key occurrences.
        total = node_count(left)
        old_size = node_count(nxt)
        exterior = total - old_size
        rows.append((j, node_count(source), node_count(nxt), exterior,
                     node_count(c(wraps(j)) if False else c(D))))
        print(j, 'u_j', node_count(source), 'u_next', node_count(nxt),
              'field exterior', exterior, 'd-path', dpath)
    # Both quantities are strictly increasing in the forward grid index.
    assert all(rows[i][2] < rows[i+1][2] for i in range(len(rows)-1))
    assert all(rows[i][3] < rows[i+1][3] for i in range(len(rows)-1))
    return rows


if __name__ == '__main__':
    check()
