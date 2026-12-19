"""Check the computations behind the hand proofs for the sixteen size-12
operators of #156 and the two with only the dichotomy (notes/passive-shapes.md
§6).

Usage: python3 experiments/small-census/forms12.py [--max-n N] [--cap C]

For fifteen operators F and a free variable p, the script computes the normal
form of Fⁿ p for n = 1, 2, ... until n = N or the size passes C. It checks the
form stated in the note and the recurrence that its induction step derives,
both against the normal form of the next iterate. A normal-order normalizer
written here computes the iterates. The normalizer of census.py must agree
wherever it finishes within its own bounds. For λx y.y (x x) (x (λz.y)) it
checks that F⁴ p diverges and replays the T-EVAL derivation. For the two
operators with a normal fixed point it checks that fixed point and the head
reduction of Θ F (Θ F) back to itself. Exit status 1 on any failed check.
"""
import argparse
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('census', HERE / 'census.py')
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)

FAILURES = []


def check(cond, what):
    if not cond:
        FAILURES.append(what)
        print('FAIL', what)
    return cond


# ------------------------------------------------------------------ parsing

def parse(s, free=(), defs=None):
    """Parse the notation of census.show(). Names in `free` are free variables,
    index i at the top level. Names in `defs` stand for given terms, written in
    the top-level context."""
    defs = defs or {}
    toks = s.replace('(', ' ( ').replace(')', ' ) ').replace('.', ' . ').replace('λ', ' λ ').split()
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def take():
        nonlocal pos
        pos += 1
        return toks[pos - 1]

    def term(env):
        if peek() == 'λ':
            take()
            names = []
            while peek() != '.':
                names.append(take())
            take()
            body = term(env + names)
            for _ in names:
                body = ('l', body)
            return body
        t = atom(env)
        while peek() not in (None, ')'):
            t = ('a', t, atom(env))
        return t

    def atom(env):
        tok = take()
        if tok == '(':
            t = term(env)
            assert take() == ')'
            return t
        if tok == 'λ':
            raise ValueError('unparenthesized abstraction in argument position')
        if tok in env:
            return ('v', env[::-1].index(tok))
        if tok in defs:
            return C.shift(defs[tok], len(env), 0)
        return ('v', len(env) + list(free).index(tok))

    t = term([])
    assert pos == len(toks), s
    return t


# ------------------------------------------------------------- normalizing

class Budget(Exception):
    pass


def nf(t, cap):
    """Normal-order normal form, or raise Budget when a reduct passes `cap`
    nodes or 10⁶ β-steps are spent."""
    steps = [0]

    def go(t):
        while True:
            if t[0] == 'l':
                return ('l', go(t[1]))
            h, args = C.spine_of(t)
            if h[0] == 'l' and args:
                steps[0] += 1
                if steps[0] > 1_000_000:
                    raise Budget
                t = C.rebuild(C.beta(h[1], args[0]), args[1:])
                if C.size(t) > cap:
                    raise Budget
                continue
            return C.rebuild(h, [go(a) for a in args])
    return go(t)


def app(*ts):
    t = ts[0]
    for a in ts[1:]:
        t = ('a', t, a)
    return t


def lam(t):
    """λz.t with z fresh, t given in the surrounding context."""
    return ('l', C.shift(t, 1, 0))


def neutral_head(t, j):
    h, _ = C.spine_of(t)
    return t[0] != 'l' and h == ('v', j)


# Inside the binder y of Fⁿ p = λy.B the variable y is index 0 and p index 1.
Y = ('v', 0)
K_Y = ('l', ('v', 1))  # λz.y


def up(t):
    """A term of the top-level context (only p free) under the binder y."""
    return C.shift(t, 1, 0)


# --------------------------------------------------------------- the forms

def form_checks(name, its, cs):
    """its[n] = normal form of Fⁿ p, cs[n] = normal form of Fⁿ⁻¹ p (Fⁿ⁻¹ p)
    where computed. Returns the number of iterates checked."""
    tag = FORMS[name]
    checked = 0
    for n in range(1, len(its)):
        t = its[n]
        if not check(t[0] == 'l', f'{name}: F^{n} p is not an abstraction'):
            break
        h, args = C.spine_of(t[1])
        G = up(its[n - 1])
        ok = check(h == Y, f'{name}: F^{n} p does not have y at the head')
        ok = ok and check(C.free_in(t, 0), f'{name}: F^{n} p does not contain p')
        nxt = its[n + 1] if n + 1 < len(its) else None
        nb = C.spine_of(nxt[1])[1] if nxt is not None and nxt[0] == 'l' else None
        if tag == 'yM':  # λy.y Mₙ
            ok = ok and check(len(args) == 1 and C.free_in(args[0], 1), f'{name}: form at n={n}')
            if ok and nb is not None:
                M = args[0]
                pred = {'2': lambda: app(Y, M, C.subst(M, 0, app(Y, M))),
                        '4': lambda: app(Y, up(t), C.subst(M, 0, app(Y, up(t)))),
                        '5': lambda: app(Y, M, up(t))}[name.split()[0][1:]]()
                check(nb == [pred], f'{name}: recurrence from n={n}')
        elif tag == 'yyM':  # λy.y y Mₙ
            ok = ok and check(len(args) == 2 and args[0] == Y and C.free_in(args[1], 1),
                              f'{name}: form at n={n}')
            if ok and nb is not None:
                M = args[1]
                T = app(Y, nf(C.subst(M, 0, K_Y), 10**7))
                check(nb == [Y, app(T, T, C.subst(M, 0, T))], f'{name}: recurrence from n={n}')
        elif tag == 'yMG':  # λy.y Mₙ Fⁿ⁻¹p
            ok = ok and check(len(args) == 2 and args[1] == G, f'{name}: form at n={n}')
            if ok and nb is not None:
                M = args[0]
                yG = app(Y, G)
                check(nb == [app(yG, C.subst(M, 0, yG), G), up(t)], f'{name}: recurrence from n={n}')
        elif tag in ('yGM-vac2', 'yGM-vac1'):  # λy.y Fⁿ⁻¹p Mₙ
            ok = ok and check(len(args) == 2 and args[0] == G, f'{name}: form at n={n}')
            if ok and nb is not None:
                M = args[1]
                if tag == 'yGM-vac2':  # #3: Mₙ₊₁ = y y Mₙ[y := λz.y y]
                    pred = app(Y, Y, nf(C.subst(M, 0, ('l', app(('v', 1), ('v', 1)))), 10**7))
                else:  # #13: T = y Mₙ[y := λz.y], Mₙ₊₁ = T Fⁿ⁻¹p Mₙ[y := T]
                    T = app(Y, nf(C.subst(M, 0, K_Y), 10**7))
                    pred = app(T, G, C.subst(M, 0, T))
                check(nb == [up(t), pred], f'{name}: recurrence from n={n}')
        elif tag == 'yDG':  # #7: λy.y Dₙ Fⁿ⁻¹p, Dₙ neutral at p, y never applied in Dₙ
            ok = ok and check(len(args) == 2 and args[1] == G and neutral_head(args[0], 1)
                              and not C.applied_occ(args[0], 0), f'{name}: form at n={n}')
            if ok and nb is not None:
                D = args[0]
                D1 = C.subst(D, 0, up(t))
                D2 = C.subst(D, 0, D1)
                check(nb == [app(D1, D2, G, G, K_Y), up(t)], f'{name}: recurrence from n={n}')
        else:  # self-applications: the slots of the form, with Cₙ = nf(Fⁿ⁻¹p Fⁿ⁻¹p)
            Cn = cs[n]
            ok = ok and check(Cn is not None and neutral_head(Cn, 0),
                              f'{name}: F^{n-1} p (F^{n-1} p) is not neutral at p')
            if ok:
                slots = {'C': up(Cn), 'G': G, 'K': K_Y, 'CK': app(up(Cn), K_Y)}
                check(args == [slots[c] for c in tag.split()], f'{name}: form at n={n}')
        if not ok:
            break
        checked = n
    return checked


def self_application_checks(name, its, cs):
    """Check the derived normal form of Fⁿ p (Fⁿ p) against cs[n + 1]."""
    tag = FORMS[name]
    if tag not in SELF_RULES:
        return
    rule = SELF_RULES[tag]
    R = {0: app(('v', 0), lam(('v', 0)))}  # R₀ = p (λz.p), used by #12
    for n in range(1, len(its)):
        if n + 1 >= len(cs) or cs[n + 1] is None or cs[n] is None:
            break
        if tag == 'K G C':
            Rn = nf(app(its[n], lam(its[n])), 10**7)
            check(Rn == app(R[n - 1], its[n - 1], cs[n], cs[n]), f'{name}: R_{n}')
            R[n] = Rn
        pred = rule(cs[n], its[n - 1], its[n], R.get(n - 1))
        check(cs[n + 1] == pred, f'{name}: F^{n} p (F^{n} p) from n={n}')


# Normal forms of Fⁿ p (Fⁿ p) in the top-level context, from Cₙ, G = Fⁿ⁻¹ p, Fⁿ p
# and, for #12, Rₙ₋₁ = nf(G (λz.G)).
SELF_RULES = {
    'C K G': lambda c, g, f, r: app(c, c, lam(c), g, lam(f), g),
    'C G K': lambda c, g, f, r: app(c, c, g, lam(c), g, lam(f)),
    'K C G': lambda c, g, f, r: app(c, lam(c), c, g, g, c, g),
    'K G C': lambda c, g, f, r: app(r, g, c, c, g, c),
    'G CK': lambda c, g, f, r: app(c, app(c, lam(g)), app(c, lam(f))),
    'G C K': lambda c, g, f, r: app(c, c, lam(g), c, lam(f)),
    'G K C': lambda c, g, f, r: app(c, lam(g), c, lam(f), c),
}

FORMS = {
    '#1 λx y.y y (x (x (λz.y)))': 'yyM',
    '#2 λx y.y (x (x (x (λz.y))))': 'yM',
    '#3 λx y.y x (x (λz.y y))': 'yGM-vac2',
    '#4 λx y.y (x (x (λz.y) x))': 'yM',
    '#5 λx y.y (x (x (λz.y)) x)': 'yM',
    '#6 λx y.y (x (x (λz.y))) x': 'yMG',
    '#7 λx y.y (x x (λz.y)) x': 'yDG',
    '#9 λx y.y (x x) (λz.y) x': 'C K G',
    '#10 λx y.y (x x) x (λz.y)': 'C G K',
    '#11 λx y.y (λz.y) (x x) x': 'K C G',
    '#12 λx y.y (λz.y) x (x x)': 'K G C',
    '#13 λx y.y x (x (x (λz.y)))': 'yGM-vac1',
    '#14 λx y.y x (x x (λz.y))': 'G CK',
    '#15 λx y.y x (x x) (λz.y)': 'G C K',
    '#16 λx y.y x (λz.y) (x x)': 'G K C',
}
EIGHT = '#8 λx y.y (x x) (x (λz.y))'


def iterates(F, max_n, cap, selfapp):
    its, cs = [('v', 0)], [None, ('a', ('v', 0), ('v', 0))]
    for n in range(1, max_n + 1):
        try:
            its.append(nf(('a', F, its[-1]), cap))
        except Budget:
            break
        if not selfapp:
            continue
        try:
            cs.append(nf(('a', its[-1], its[-1]), cap))
        except Budget:
            cs.append(None)
    return its, cs


def check_eight(cap):
    """λx y.y (x x) (x (λz.y)): F⁴ p has no normal form, and T-EVAL gives the
    fixed points of λx y.y (x x) (y y)."""
    name = EIGHT
    F = parse(name.split(' ', 1)[1])
    its = [('v', 0)]
    for _ in range(3):
        its.append(nf(('a', F, its[-1]), cap))
    t3 = its[3]
    h, args = C.spine_of(t3[1])
    Cc = nf(app(its[2], its[2]), cap)
    check(t3[0] == 'l' and h == Y and args == [up(Cc), app(Y, Y)] and neutral_head(Cc, 0),
          f'{name}: F^3 p = λy.y C (y y) with C neutral at p')
    # Two normal-order steps take F³p (F³p) to C C (C C) (F³p (F³p)).
    S = app(t3, t3)
    s1 = C.step_normal(S)
    s2 = C.step_normal(s1)
    check(s2 == app(Cc, Cc, app(Cc, Cc), S), f'{name}: F^3 p (F^3 p) recurs')
    # T-EVAL with U the body: replace x in x (λz.y) by U, then the new call again.
    U = parse('λy.y (x x) (x (λz.y))', free=['x'])
    V = parse('λy.y (x x) (y y)', free=['x'])
    a1 = nf(parse('λy.y (x x) (U (λz.y))', free=['x'], defs={'U': U}), cap)
    check(a1 == parse('λy.y (x x) (y (x (λz u.y)))', free=['x']), f'{name}: T-EVAL first unfolding')
    a2 = nf(parse('λy.y (x x) (y (U (λz u.y)))', free=['x'], defs={'U': U}), cap)
    check(a2 == V, f'{name}: T-EVAL second unfolding reaches V')
    b = nf(parse('λy.y (x x) (V (λz.y))', free=['x'], defs={'V': V}), cap)
    check(b == V, f'{name}: T-EVAL with V in place of U returns V')
    G = parse('λx y.y (x x) (y y)')
    check(C.free_in(G[1], 0) and C.guard_safe(G[1], 0), f'{name}: GUARD applies to λx y.y (x x) (y y)')
    print(f'{"PASS" if not FAILURES else "----"} {name}: F^4 p has no normal form; '
          'T-EVAL gives the fixed points of λx y.y (x x) (y y), size 11, GUARD')


DICHOTOMY = {
    'λx y.y (x x (λz.y y))': 'λx.x (λy z.y)',
    'λx y.y (x x (λz.y) x)': 'λx.x (λy z u.y)',
}


def check_dichotomy(cap):
    """The two size-12 operators with a normal fixed point N. For X = Θ F with
    Turing's Θ = A A, the term X X head-reduces to X X applied to further
    arguments, so X has Böhm tree λy.y ⊥ and is not β-equal to N."""
    A = parse('λa b.b (a a b)')
    for s, ns in DICHOTOMY.items():
        F, N = parse(s), parse(ns)
        ok = check(nf(app(F, N), cap) == N and C.step_normal(N) is None, f'{s}: {ns} is a fixed point')
        X = app(A, A, F)
        ok = check(C.head_step(C.head_step(X)) == app(F, X), f'{s}: Θ F does not reduce to F (Θ F)') and ok
        S = app(X, X)
        prefix = C.spine_of(S)[1]
        t, k = S, 0
        while k < 50:
            t = C.head_step(t)
            k += 1
            if t is None:
                break
            h, args = C.spine_of(t)
            if h == A and args[:len(prefix)] == prefix and len(args) > len(prefix):
                break
        ok = check(t is not None and k < 50, f'{s}: Θ F (Θ F) does not return to itself') and ok
        top = C.head_normalize(X, 50, cap)
        ok = check(top is not None and top[0] == 'l' and C.spine_of(top[1])[0] == ('v', 0)
                   and C.spine_of(C.spine_of(top[1])[1][0])[1][:len(prefix)] == prefix,
                   f'{s}: Θ F does not head-reduce to λy.y (Θ F (Θ F) ...)') and ok
        if ok:
            extra = len(C.spine_of(t)[1]) - len(prefix)
            print(f'PASS {s}: {ns} is a normal fixed point; Θ F (Θ F) head-reduces in {k} steps '
                  f'to itself applied to {extra} more arguments, so Θ F has Böhm tree λy.y ⊥')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-n', type=int, default=5)
    ap.add_argument('--cap', type=int, default=60000)
    args = ap.parse_args()
    unsettled = set((HERE / 'unsettled-12.txt').read_text().split('\n'))
    for name in list(FORMS) + [EIGHT]:
        s = name.split(' ', 1)[1]
        F = parse(s)
        check(C.show(F) == s and C.size(F) == 12 and C.step_normal(F) is None
              and s in unsettled, f'{name}: not a listed normal operator of size 12')
    for name in FORMS:
        F = parse(name.split(' ', 1)[1])
        its, cs = iterates(F, args.max_n, args.cap, FORMS[name] in SELF_RULES)
        for n in range(1, min(len(its), 4)):  # the census normalizer agrees on small n
            ref = C.normalize(('a', F, its[n - 1]), 200000, 200000)
            if ref is not None:
                check(ref == its[n], f'{name}: normalizers differ at n={n}')
        before = len(FAILURES)
        k = form_checks(name, its, cs)
        self_application_checks(name, its, cs)
        biggest = max(C.size(t) for t in its)
        check(k >= 4, f'{name}: only {k} iterates checked')
        status = 'PASS' if len(FAILURES) == before else 'FAIL'
        print(f'{status} {name}: form through F^{k} p, recurrence through F^{len(its) - 1} p, '
              f'largest {biggest} nodes')
    check_eight(args.cap)
    check_dichotomy(args.cap)
    print('PASS' if not FAILURES else f'FAIL ({len(FAILURES)} checks)')
    sys.exit(1 if FAILURES else 0)


if __name__ == '__main__':
    main()
