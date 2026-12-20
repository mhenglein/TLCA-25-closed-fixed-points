"""Check the finite replay test in notes/universal-dec20.md.

Indices are zero-based de Bruijn variables, -1 is the free parameter.
A path is a tuple of child numbers.  The brute check never uses origins.
"""
import argparse
from collections import defaultdict, deque
from itertools import product


def lam(body):
    return (body,)


def app(fun, arg):
    return (fun, arg)


def children(term):
    return () if isinstance(term, int) else term


def nodes(term, p=()):
    yield p
    for i, child in enumerate(children(term)):
        yield from nodes(child, p+(i,))


def at(term, p):
    for i in p:
        term = term[i]
    return term


def graft(term, p, subterm):
    if not p:
        return subterm
    pieces = list(term)
    pieces[p[0]] = graft(pieces[p[0]], p[1:], subterm)
    return tuple(pieces)


def shift(term, increment, depth=0):
    if isinstance(term, int):
        return term + increment if term >= depth else term
    return tuple(shift(child, increment, depth+(len(term) == 1)) for child in term)


def substitute(body, arg, depth=0):
    if isinstance(body, int):
        if body == depth:
            return shift(arg, depth)
        return body - (body > depth)
    return tuple(substitute(child, arg, depth+(len(body) == 1)) for child in body)


def step(term, p):
    binder, arg = at(term, p)
    (body,) = binder
    return graft(term, p, substitute(body, arg))


def trace(term, script):
    out = [term]
    for p in script:
        out.append(step(out[-1], p))
    return out


def origins(source, redex, target):
    # Only inspect the source body until a replaced variable is encountered.
    # Shift changes indices, never the positions in a copy of the argument.
    for q in nodes(target):
        if q[:len(redex)] != redex:
            yield q, (q,)
            continue
        u = redex+(0, 0)
        v = at(source, u)
        remaining = q[len(redex):]
        depth = 0
        while remaining and not isinstance(v, int):
            i, remaining = remaining[0], remaining[1:]
            depth += len(v) == 1
            v = v[i]
            u += (i,)
        if v == depth:
            yield q, (u, redex+(1,)+remaining)
        else:
            assert not remaining
            yield q, (u,)


def horn(F, X, left, right, keep_small=False):
    """Least set of retained nodes.  Return its positions in X only."""
    arms = trace(X, left), trace(app(F, X), right)
    assert arms[0][-1] == arms[1][-1]
    rules = set()

    def imply(goal, *args):
        rules.add((goal, frozenset(args)))

    def same(a, b):
        imply(b, a)
        imply(a, b)

    for i, arm in enumerate(arms):
        for j, term in enumerate(arm):
            for p in nodes(term):
                if p:
                    imply((i, j, p[:-1]), (i, j, p))
        for j, p in enumerate((left, right)[i]):
            imply((i, j, p+(0,)), (i, j, p))
            for q, sources in origins(arm[j], p, arm[j+1]):
                after = (i, j+1, q)
                before = [(i, j, s) for s in sources]
                imply(after, *before)
                for b in before:
                    imply(b, after)
    imply((1, 0, ()))
    for p in nodes(F):
        imply((1, 0, (0,)+p))
    for p in nodes(X):
        same((0, 0, p), (1, 0, (1,)+p))
        if keep_small and len(list(nodes(at(X, p)))) <= 2:
            imply((0, 0, p), *([(0, 0, p[:-1])] if p else []))
    for p in nodes(arms[0][-1]):
        same((0, len(left), p), (1, len(right), p))

    unmet = {}
    watch = defaultdict(list)
    todo = deque()
    for i, (goal, premises) in enumerate(rules):
        unmet[i] = len(premises)
        if not premises:
            todo.append(goal)
        for node in premises:
            watch[node].append((i, goal))
    retained = set()
    while todo:
        node = todo.popleft()
        if node in retained:
            continue
        retained.add(node)
        for i, goal in watch[node]:
            unmet[i] -= 1
            if not unmet[i]:
                todo.append(goal)
    return {p for i, j, p in retained if i == j == 0}


def cuts(term, keep_small, p=()):
    if not keep_small or len(list(nodes(term))) > 2:
        yield frozenset()
    subs = [list(cuts(child, keep_small, p+(i,))) for i, child in enumerate(children(term))]
    for keep in product(*subs):
        yield frozenset({p}).union(*keep)


def replace(term, keep, p=()):
    if p not in keep:
        return -1
    if isinstance(term, int):
        return term
    return tuple(replace(child, keep, p+(i,)) for i, child in enumerate(term))


def direct(term, script):
    """Replay only outside the free variable, without any labels."""
    for p in script:
        subterm = term
        for i in p:
            if subterm == -1:
                break
            subterm = subterm[i]
        if subterm == -1:
            continue
        if subterm[0] == -1:
            return None
        term = step(term, p)
    return term


def compare(F, X, left, right, keep_small):
    predicted = horn(F, X, left, right, keep_small)
    tried = valid = 0
    hit = False
    for keep in cuts(X, keep_small):
        tried += 1
        template = replace(X, keep)
        a = direct(template, left)
        b = direct(app(F, template), right)
        if a is not None and a == b:
            valid += 1
            assert predicted <= keep
            hit |= predicted == keep
    assert hit
    return tried, valid, len(predicted)


def controls():
    I = lam(0)
    delta = lam(app(0, 0))
    omega = app(delta, delta)
    half = lam(app(omega, app(0, 0)))
    tag_half = lam(lam(app(omega, app(app(1, 1), 0))))
    tag = app(tag_half, tag_half)
    J = lam(lam(app(1, 0)))
    K = lam(I)
    yield "identity", I, lam(lam(1)), [], [()]
    yield "erased", K, app(K, app(I, I)), [()], [()]
    yield "constant", K, I, [], [()]
    yield "copy", K, app(delta, I), [(), ()], [()]
    yield "under-binder", J, lam(app(0, I)), [], [(), (0,)]
    yield "shift", J, lam(app(lam(lam(1)), 0)), [(0,)], [(), (0,), (0,)]
    def pair(x, y):
        return lam(app(app(0, x), y))

    swap = lam(pair(app(1, lam(lam(0))), app(1, lam(lam(1)))))
    yield "swap", swap, pair(app(I, I), I), [(0, 0, 1)], [
        (), (0, 0, 1), (0, 0, 1, 0), (0, 0, 1), (0, 1), (0, 1, 0), (0, 1), (0, 1)]
    yield "bare", omega, app(half, half), [()], []
    yield "tagged", omega, app(tag, I), [(0,), ()], []
    yield "tagged-redex", omega, app(tag, app(I, I)), [(0,), (), (1, 1)], [(1, 1)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true",
                        help="skip unrestricted cuts on the three large inputs")
    quick = parser.parse_args().quick
    print("example          all cuts  valid  kept     cuts >2  valid  kept")
    count = 0
    for name, F, X, left, right in controls():
        large = compare(F, X, left, right, True)
        if quick and (name == "bare" or name.startswith("tagged")):
            count += large[0]
            print(f"{name:15}", "      skipped         ", *(f"{n:6}" for n in large))
            continue
        all_cases = compare(F, X, left, right, False)
        count += all_cases[0]+large[0]
        print(f"{name:15}", *(f"{n:6}" for n in all_cases), "  ", *(f"{n:6}" for n in large))
        if name == "identity":
            assert all_cases[2] == 0
        if name in ("bare", "constant"):
            assert all_cases[1] == 1
        if name.startswith("tagged"):
            assert (1,) not in horn(F, X, left, right)
    print("Checked", count, "initial masks")
