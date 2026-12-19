"""All closed terms of size twelve. See reviews/operator-twelve.md.

Run directly for the census. Add --stdin for the Lean checks.
Use the independent size-ten and eleven audits for generation and transfers.
The 18 names below must be exactly the set left for ordinary hand proofs.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
import sys

import check as L
import eleven as E

HAND = {
    "λx y.y y (λz.y) (x x)",
    "λx y.y y (x x) (λz.y)",
    "λx y.y y (x x (λz.y))",
    "λx y.y (λz.y) y (x x)",
    "λx y.y (λz.y) (y (x x))",
    "λx y.y (x x) (y (λz.y))",
    "λx y.y (x x) (λz.y y)",
    "λx y.y (λz.y y) (x x)",
    "λx y.y y (x (λz.y y))",
    "λx y.y (x (λz.y (λu v.z)))",
    "λx y.y (x (λz u.y (λv.z)))",
    "λx y.y (x (λz u v.y z))",
    "λx y.y (λz.x (λu.y (λv.u)))",
    "λx y.y (λz.x (λu v.y u))",
    "λx y z.y (x (λu.y (λv.u)))",
    "λx y z.y (x (λu v.y u))",
    "λx y.y (x (λz.y)) (x y)",
    "λx y.y (x (x (λz.y))) y",
}


def protected(t, d=0):
    """Look for a path to x through abstractions and local heads."""
    if isinstance(t, int):
        return ('[]', '.here') if t == d else None
    if len(t) == 1:
        p = protected(t[0], d + 1)
        return (f'(.body :: {p[0]})', f'(.body {p[1]})') if p else None
    u, args = t[0], 0
    while isinstance(u, tuple) and len(u) == 2:
        u, args = u[0], args + 1
    if not isinstance(u, int) or u >= d:
        return None
    inert = '(Address.inertVar _)'
    for _ in range(args):
        inert = f'(Address.inertApp {inert} _)'
    for child, name in zip(reversed(t), ('right', 'left')):
        p = protected(child, d)
        if p:
            return f'(.{name} :: {p[0]})', f'(.{name} {inert} {p[1]})'
    return None


@cache
def solve(f, depth=2):
    test = E.basic(f)
    if test in ('head', 'safe'):
        return (test,)
    path = protected(f[0])
    if path:
        return 'path', path
    if depth:
        for fn in E.split, E.inject, E.mix:
            for change in fn(f):
                ans = solve(change[1], depth - 1)
                if ans:
                    return change + (ans,)
    return None


def rotation(f):
    """Three rotations pass an intermediate size of 82."""
    def replace(u):
        if u == (1, 1):
            return 1
        if isinstance(u, tuple):
            return tuple(map(replace, u))
        return u

    a = (replace(f[0][0]),)
    b = L.lam(2, L.shift(a, 1))
    g = (list(L.path((a, a)))[-1],)
    L.need(not E.frees(g) and E.normal(g) and E.basic(g) == 'head')
    return 'split', g, ((0, 0),), b, ('head',)


def proof(f, s):
    if s[0] in ('safe', 'head'):
        return E.proof(f, s)
    if s[0] == 'path':
        p, h = s[1]
        return f'(Address.infinite (p := {p}) (by intro A x; exact {h}) .refl)'
    key, g, *args, nxt = s
    a, w = L.app, L.witness
    if key == 'split':
        r, b = args
        p = w(a(f, 0), a(b, a(r, 0), 0))
        q = w(a(r, a(b, 1, 0)), a(g, 1))
    elif key == 'mixed':
        b, = args
        p = w(a(f, 0), a(b, 0, 0))
        q = w(a(g, 0), a(b, 0, a(g, 0)))
    elif key == 'inject':
        h, = args
        r = L.lam(1, a(0, *([(0,)] * (L.node(h) - 2))))
        args = [h, r]
        p = w(a(f, a(h, 0)), a(h, a(g, 0)))
        q = w(a(r, a(h, 0)), 0)
    else:
        raise ValueError(key)
    ops = ' '.join(map(L.lean, [f, *args, g]))
    return f'({key} {ops}\n  {p}\n  {q}\n  {proof(g, nxt)})'


def front(t, f):
    v, w = 0, (0,)
    for _ in range(4):
        v, w = (f, v), (f, w)
    if L.meet(v, w):
        return 'erase4', f'SizeAudit.erase _ 4 {L.witness(v, w)}'
    s = solve(f)
    if s is not None:
        return s[0], proof(f, s)
    if L.show(t) in HAND:
        return 'hand', None
    return 'rotate', proof(f, rotation(f))


def divergent(f):
    """Require a positive join with an operator proved inert below."""
    d = ((0, 0),)
    a = ((0, ((1, 1),)),)
    b = ((0, (0, (1,))),)
    c = (((0, 0), (1,)),)
    u = (((0, (1,)), 0),)
    v = (((0, 0), 0),)
    for g, name, reason in (
        ((d, d), 'omega', '(Address.zeroFunction Address.omegaInert)'),
        (((d, d), (d,)), 'spine', '(Address.zeroFunction (Address.inertApp Address.omegaInert _))'),
        ((a, a), 'cycle1', 'repeat1'),
        ((b, b), 'cycle2', 'repeat2'),
        ((c, c), 'cycle3', 'repeat3'),
        (((u, (u,)), u), 'cycle4', 'repeat4'),
        ((v, (v,)), 'cycle5', 'repeat5'),
    ):
        if L.meet(f, g):
            return name, f'headed _ {L.lean(g)} {L.witness(f, g)} {reason}'
    raise ValueError(f'unknown operator {f}')


def nonnormal(f):
    if E.relevant(f) or L.meet((f, 0), (f, (0,))):
        return E.exceptional(f)
    g = E.reduce(f)
    if g is None:
        return divergent(f)
    test = E.basic(g)
    L.need(test in ('head', 'safe'))
    return test, f'headed _ {L.lean(g)} {L.witness(f, g)} {proof(g, (test,))}'


def audit():
    normal, origins, named = {}, {}, set()
    certificates = []
    tags, totals = Counter(), Counter()
    for n in range(1, 13):
        for t in L.normal(n, 0):
            f = L.as_indices(t)
            L.need(f not in normal and E.normal(f) and not E.frees(f))
            tag = E.tag(t)
            if n == 12:
                if tag == '?':
                    tag, witness = front(t, f)
                    if witness is None:
                        L.need(tag == 'hand')
                        named.add(L.show(t))
                    else:
                        certificates.append((tag, f, witness))
                tags[tag] += 1
            # For n <= 11 every '?' is infinite by the previous audits.
            outcome = 'one' if tag == 'constant' or tag.startswith('erase') else 'infinite'
            normal[f], origins[f] = outcome, n
            totals[n, outcome] += 1
    L.need(named == HAND and len(named) == 18)
    L.need(len(certificates) == 365)
    L.need((totals[11, 'one'], totals[11, 'infinite']) == (2665, 6589))
    L.need(sum(totals[n, 'one'] for n in range(1, 11)) == 1095)
    L.need((totals[12, 'one'], totals[12, 'infinite']) == (9747, 25421))
    terms = L.raw(12, 0)
    L.need(len(terms) == len(set(terms)) == 132170)
    L.need({t for t in terms if E.normal(t)} == {t for t in normal if origins[t] == 12})
    hist, other, result = Counter(), Counter(), Counter()
    signature = sha256()
    for f in terms:
        L.need(L.node(f) == 12 and not E.frees(f))
        for i, u in enumerate(L.path(f)):
            if u in normal:
                outcome = normal[u]
                hist[i] += 1
                break
        else:
            tag, witness = nonnormal(f)
            certificates.append((tag, f, witness))
            other[tag] += 1
            outcome = 'one' if tag == 'erase' else 'infinite'
        result[outcome] += 1
        signature.update(f'{f!r} {outcome}\n'.encode())
    L.need(len(certificates) == 510)
    return certificates, (tags, hist, other, result, signature.hexdigest())


ZEROS = r"""
open Address WeakHead

def Runs : Nat → Closed → Prop
  | 0, _ => True
  | n+1, t => ∃ u, WeakHead.Head t u ∧ Runs n u

variable {i : Nat} {m n p : Closed}

theorem weaken (r : Runs (i+1) m) : Runs i m := by
  induction i generalizing m with
  | zero => exact trivial
  | succ i ih =>
    obtain ⟨u,h,d⟩ := r
    exact ⟨u,h,ih d⟩

theorem liftPath (d : WeakHead.Path m n) (p : Closed) :
    WeakHead.Path (m •ₗ p) (n •ₗ p) := by
  induction d with
  | refl => exact .refl
  | step h _ ih => exact .step (.left h) ih

theorem pull (d : WeakHead.Path m n) (r : Runs i n) : Runs i m := by
  induction d with
  | refl => exact r
  | step h _ ih => exact weaken ⟨_,h,ih r⟩

theorem runsApp (r : Runs i m) (n : Closed) : Runs i (m •ₗ n) := by
  induction i generalizing m with
  | zero => exact trivial
  | succ k ih =>
    obtain ⟨u,h,d⟩ := r
    exact ⟨_,.left h,ih d⟩

theorem continueRuns (r : ∀ i, Runs i m) (d : WeakHead.Path m n) : ∀ i, Runs i n := by
  induction d with
  | refl => exact r
  | step h _ ih =>
    apply ih
    intro k
    obtain ⟨u,g,l⟩ := r (k+1)
    cases h.det g
    exact l

theorem blocked (r : ∀ i, Runs i m) : Address.Inert m := by
  intro b e
  obtain ⟨v,d,q⟩ := WeakHead.factor e
  cases q
  obtain ⟨u,h,_⟩ := continueRuns r d 1
  cases h

theorem spin (h : WeakHead.Head m n) (d : WeakHead.Path n m) : Infinite m := by
  apply zeroFunction
  apply blocked
  intro k
  induction k with
  | zero => exact trivial
  | succ i ih => exact ⟨n,h,pull d ih⟩

def K (u : Closed) := lam (ren some u)
def A1 : Closed := lam (var none •ₗ lam (var (some none) •ₗ var (some none)))
def A2 : Closed := lam (var none •ₗ (var none •ₗ lam (var (some none))))
def A3 : Closed := lam (var none •ₗ var none •ₗ lam (var (some none)))
def A4 : Closed := lam (var none •ₗ lam (var (some none)) •ₗ var none)
def A5 : Closed := lam (var none •ₗ var none •ₗ var none)

theorem repeat1 : Infinite (A1 •ₗ A1) :=
  spin .root (.step .root (.step .root .refl))

theorem repeat3 : Infinite (A3 •ₗ A3) := by
  apply zeroFunction
  apply blocked
  intro k
  induction k with
  | zero => exact trivial
  | succ k ih => exact ⟨_,.root,runsApp ih (K A3)⟩

theorem repeat4 : Infinite (A4 •ₗ K A4 •ₗ A4) :=
  spin (.left .root) (.step (.left (.left .root)) .refl)

theorem repeat5 : Infinite (A5 •ₗ K A5) :=
  spin .root (.step (.left .root) .refl)

theorem again (h : WeakHead.Path m A2) :
    WeakHead.Path (m •ₗ K m) A2 := by
  apply (liftPath h _).trans
  refine .step .root ?_
  change WeakHead.Path (K m •ₗ (K m •ₗ K (K m))) _
  have q : WeakHead.Path (K m •ₗ (K m •ₗ K (K m))) m := by
    refine .step .root ?_
    rw [cancel]
    exact .refl
  exact q.trans h

theorem repeat2 : Infinite (A2 •ₗ A2) := by
  apply zeroFunction
  apply blocked
  have claim : ∀ i t, WeakHead.Path t A2 → Runs i (A2 •ₗ t) := by
    intro i
    induction i with
    | zero => exact fun _ _ => trivial
    | succ k ih =>
      intro t h
      refine ⟨_,.root,?_⟩
      change Runs k (t •ₗ (t •ₗ K t))
      exact pull (liftPath h _) (ih _ (again h))
  exact fun k => claim k _ .refl
"""


def emit(certs):
    # Put all imports first and keep the helper namespaces separate.
    print('import FrontierResearch.Address\nimport FrontierResearch.WeakHead')
    print(E.LEAN.split('namespace Eleven')[0])
    print(L.HEADER, 'end SizeAudit', sep='\n')
    print('namespace Eleven', E.LEAN.split('namespace Eleven')[1], sep='\n')
    print(ZEROS)
    for j, (tag, f, p) in enumerate(certs):
        target = 'FrontierResearch.Unique' if tag.startswith('erase') else 'Infinite'
        print(f'-- {tag}\ntheorem at12_{j} : {target} {L.lean(f)} :=\n  {p}')
        print(f'#print axioms at12_{j}')
    print('end Eleven')


if __name__ == '__main__':
    proofs, stats = audit()
    if sys.argv[1:] == ['--stdin']:
        emit(proofs)
    else:
        L.need(len(sys.argv) == 1)
        for name, item in zip(('normal', 'hits', 'other', 'all', 'row digest'), stats):
            print(name, item)
