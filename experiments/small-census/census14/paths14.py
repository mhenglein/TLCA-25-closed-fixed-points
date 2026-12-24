"""Bounded NEED search on a graph with at most one successor per derivation.

The proof rules, base cases, step derivations and limits are need.py's.
We merge paths of the same length at a claim, retaining a path for EACH
possible earlier claim. Only one earlier claim can be needed at closure.
"""


def search(n, operator):
    if n.MUTATION is not None:
        raise ValueError('mutated NEED')
    step = ('a', operator, ('v', n.G_))
    start = (n.canon(step, 0), 'N')
    options = {}

    def expand(claim):
        pat, goal = claim
        term = n.C.subst(pat, n.G_, ('v', n.W_))
        if not any(d == () for d in n.derive(term, 0, goal)):
            return ()
        term = n.C.subst(pat, n.G_, step)
        seen = {}
        for leaves in n.derive(term, 0, goal):
            if len(leaves) > 1:
                raise ValueError('non-unary derivation')
            seen[leaves] = None
            if len(seen) == n.MAX_OPTIONS:
                break
        return tuple(seen)

    front = {start: {start: (start,)}}
    for _ in range(n.MAX_CLAIMS):
        nxt = {}
        for claim, via in front.items():
            if claim not in options:
                options[claim] = expand(claim)
            for leaves in options[claim]:
                path = None
                if not leaves:
                    path = via[claim]
                else:
                    leaf, = leaves
                    path = via.get(leaf)
                    if path is None and leaf[1] == 'N':
                        path = via.get((leaf[0], 'H'))
                if path is not None:
                    proof = {a: (b,) for a, b in zip(path, path[1:])}
                    proof[claim] = leaves
                    return proof
                links = nxt.setdefault(leaf, {})
                for old, prev in via.items():
                    if old not in links:
                        links[old] = prev + (leaf,)
                if leaf not in links:
                    links[leaf] = links[claim]
        if not nxt:
            break
        front = nxt
    return None


def replay(n, op, cert):
    """Check the produced proof as a set of claims without path merging."""
    step = ('a', op, ('v', n.G_))
    if (n.canon(step, 0), 'N') not in cert or len(cert) > n.MAX_CLAIMS:
        return False
    for (pat, goal), leaves in cert.items():
        base = n.C.subst(pat, n.G_, ('v', n.W_))
        if () not in n.derive(base, 0, goal):
            return False
        if leaves not in n.derive(n.C.subst(pat, n.G_, step), 0, goal):
            return False
        for q, kind in leaves:
            if (q, kind) not in cert and not (kind == 'N' and (q, 'H') in cert):
                return False
    return True


def describe(tag, op):
    hits, _, _ = tag.flow_check(tag.ddp(op))
    if hits:
        return '-', 'flow: Ω may stand as an operator'
    cert = search(tag.N, op)
    if cert is None:
        return '-', 'need not shown'
    if not replay(tag.N, op, cert):
        raise ValueError('NEED proof replay failed')
    return 'TAG-N', 'need and (ii+)'
