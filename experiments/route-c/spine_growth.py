"""Open base / closed tests. Finite print projections, no installed printer."""
from functools import cache
from beta import app, lam, parse, steps, subst
import reference

I = '(λx.x)'
K = '(λx y.x)'
J = '(λx y.y)'
O = '((λu.u u) (λu.u u))'


def num(n):
    return '(λh.h' + (' ' + I)*(n+1) + ')'


def head(t):
    """One weak head step, checked with the independent named reducer."""
    u, p = t, ()
    while app(u) and not lam(u[0]):
        u, p = u[0], p+(0,)
    if not app(u):
        return None
    v = next(s for q, s in steps(t) if p == q)
    assert v == next(s for q, s in reference.steps(t) if p == q)
    return v


def expose(t):
    for _ in range(400):
        u = head(t)
        if u is None or u == t:
            return t
        t = u
    raise AssertionError("weak head limit")


def advance(t, n):
    for _ in range(n):
        t = head(t)
        assert t is not None
    return t


def reducts(t):
    seen, todo = {t}, [t]
    while todo:
        u = todo.pop()
        s = dict(steps(u))
        assert s == dict(reference.steps(u))
        for v in s.values():
            if v not in seen:
                seen.add(v)
                todo.append(v)
        assert len(seen) <= 20000
    return seen


def neutral_tail(t, j):
    # Keep dummy code K, the index and the final sentinel K.
    return f'({t} {I}' + (' ' + I)*j + f' {K} {t} {K})'


@cache
def reaches(u, target):
    if u == target:
        return True
    # The test cases here are strongly normalizing.
    for p, s in steps(u):
        if reaches(s, target):
            assert s == next(v for q, v in reference.steps(u) if p == q)
            return True
    return False


def boxed():
    count = 0
    for m in range(2):
        # The changing base duplicates its argument in the open spelling.
        base = '(λh.z (h' + (' ' + I)*(m+1) + ') h)'
        for j in range(4):
            t = neutral_tail('t', j)
            # Include duplication before selection and an erased branch.
            for b in [t, f'({K} {t} (t t))',
                      f'((λp.p {K}) (λf.f {t} (t {I})))',
                      f'(z {t} ((λx.x x) t))']:
                src = parse(f'λz.(λt.{b}) {base}')
                target = parse(neutral_tail(num(m), j))
                expected = parse(f'{I}' + (' ' + I)*j + f' {K} {num(m)} {K}')
                assert advance(target, m+2) == expected
                # Already specialized. Keep every remaining I and the final K.
                for w in reducts(src):
                    u = subst(w[0], parse(K))
                    assert reaches(u, expected)
                    count += 1
    print(count, "open endpoints retain the whole outer stack at a join")


def selector():
    # On the first I switch to testing the next argument. On later I's
    # use a self-application loop. The sentinel K ends both paths.
    r = f'(λs v.v {K} {K} {I} (s s) {J})'
    start = f'(λu v.v {K} {K} {I} ({r} {r}) {K})'
    a, b = parse('λa.a'), parse('λa.a a')
    for i in range(16):
        c = parse(f'{num(i)} {start} {K}')
        assert expose(((c, a), b)) == (a if i == 0 else b)
    for bit in [K, J]:
        t = parse(f'({O} {bit}) {start} {K}')
        assert expose(((t, a), b)) == ((t, a), b)
    # A dormant branch can pay an arbitrarily long left-associated guard.
    test = parse(f'(λz.(λh.z (h {I})) {start} {K}) {I}')
    for n in range(1, 17):
        raw = parse(f'{num(n-1)} {I} {K} {num(n-1)} {K}')
        paid = advance(raw, n+1)
        assert paid == parse(f'{I} {K} {num(n-1)} {K}')
        branch = ((paid,),)
        assert expose(((test, branch), b)) == branch
    print("16 numeral choices, two blocked probes, 16 selected prepaid branches")


if __name__ == '__main__':
    boxed()
    selector()
