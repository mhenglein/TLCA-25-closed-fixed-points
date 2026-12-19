"""All closed unary operators of size eleven, including divergent syntax.

Run directly for the enumeration or with --stdin for 89 Lean certificates.
The search uses the earlier independent syntax generator and its development
operation. No search code or certificates are imported from small-census.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import runpy
import sys

import check as L


def positions(t, path=(), d=0):
    yield path, t, d
    if isinstance(t, tuple):
        for i, u in enumerate(t):
            yield from positions(u, path + (i,), d + (len(t) == 1))


def frees(t):
    return {u - d for _, u, d in positions(t) if isinstance(u, int) and u >= d}


def replace(t, path, term):
    if not path:
        return term
    i, *rest = path
    return t[:i] + (replace(t[i], rest, term),) + t[i + 1:]


def unpack(t, d, env):
    if isinstance(t, int):
        return t if t < d else d + env[t - d]
    return tuple(unpack(x, d + (len(t) == 1), env) for x in t)


def normal(t):
    return not any(
        isinstance(s, tuple) and len(s) == 2
        and isinstance(s[0], tuple) and len(s[0]) == 1
        for _, s, _ in positions(t)
    )


def reduce(t):
    for v in L.path(t):
        if L.node(v) > 82:
            return None
        if normal(v):
            return v
    return None


def basic(t):
    # Candidate leaves of the new proof search. Each is checked in Lean.
    u, d = t[0], 0
    while isinstance(u, tuple):
        d += len(u) == 1
        u = u[0]
    if u == d:
        return 'head'
    if 0 not in frees(t[0]):
        return None
    nodes = list(positions(t[0]))
    if all(frees(s[0]) & {0, d + 1} for _, s, d in nodes
           if isinstance(s, tuple) and len(s) == 1):
        return 'safe'
    if not any(isinstance(s, tuple) and len(s) == 2 and s[0] == d
               for _, s, d in nodes):
        return 'bare'
    return None


def subsets(items):
    for n in range(1, len(items) + 1):
        yield from combinations(items, n)


def split(f):
    # Abstract a subterm over x and the local variables that it uses.
    # Equal closed abstractions at different local arities are separate keys.
    choices = {}
    for p, t, d in positions(f[0]):
        free = frees(t)
        if d not in free or not p or t == d:
            continue
        loc = sorted(free - {d}, reverse=True)
        env = {a: i for i, a in enumerate(reversed([d] + loc))}
        r = L.lam(1 + len(loc), unpack(t, 0, env))
        choices.setdefault((r, len(loc)), []).append((p, L.app(d + 1, *loc)))
    for (r, _), options in choices.items():
        for subset in subsets(options):
            if any(q[:len(p)] == p for (p, _), (q, _) in combinations(subset, 2)):
                continue
            body = f[0]
            for p, b in subset:
                body = replace(body, p, b)
            # u v x reconstructs f x at v = r x. Test independence from x.
            u = L.lam(2, body)
            part = reduce((r, L.app(u, 1, 0)))
            if part is not None and frees(part) == {1}:
                g = L.lam(1, L.shift(part, -1))
                if g != f:
                    yield 'split', g, r, u


def mix(f):
    # t z w is the old body with selected occurrences z and the rest w.
    atoms = [(p, d) for p, t, d in positions(f[0]) if t == d]
    for sub in subsets(atoms):
        body = f[0]
        for pos, d in sub:
            body = replace(body, pos, d + 1)
        t = L.lam(2, body)
        root = f, 0
        for _ in range(3):
            v = reduce(L.app(t, 0, root))
            if v is None:
                break
            root = v
            if v == f[0] or frees(v) != {0}:
                continue
            g = (v,)
            if L.meet(L.app(t, 0, (g, 0)), v):
                yield 'mixed', g, t
            elif L.meet(L.app(t, (g, 0), 0), v):
                yield 'mixed', g, L.lam(2, L.app(t, 0, 1))


def inject(f):
    for r in (1, 2, 3):
        h = L.lam(r + 1, r)
        view = reduce((f, (h, 0)))
        for _ in range(r):
            if not isinstance(view, tuple) or len(view) != 1:
                break
            view = view[0]
        else:
            if frees(view) == {r}:
                yield 'inject', (L.shift(view, -r),), h


@cache
def solve(f, depth=2):
    if test := basic(f):
        return (test,)
    if depth:
        for fn in split, inject, mix:
            for change in fn(f):
                if ans := solve(change[1], depth - 1):
                    return change + (ans,)
    return None


def tag(t):
    kind = L.simple(t)
    if kind != '?':
        return kind
    f = L.as_indices(t)
    a, b = 0, (0,)
    for n in range(1, 4):
        a, b = (f, a), (f, b)
        if L.meet(a, b):
            return 'erase' + str(n)
    return '?'


def cases():
    for t in L.normal(11, 0):
        if tag(t) == '?':
            yield t, L.as_indices(t)


LEAN = r"""import FrontierResearch.AffineIterates
import FrontierResearch.Head
import FrontierResearch.Guard
import FrontierResearch.FastestPoint.Development

namespace Eleven
open FrontierResearch T FastestPoint.Development
local infixl:70 " •ₗ " => T.app
set_option autoImplicit false
abbrev O := T (Option Empty)
abbrev Pair := T (Option (Option Empty))
def z : O := var none
def U (f : Closed) : O := ren some f
def V (f : Closed) : Pair := ren some (U f)
def x : Pair := var (some none)
def y : Pair := var none
variable {f g h r b p s : Closed} {A : Type}

theorem tick (v : T A) {m n : T A} (e : dev m = v) (q : Beta v n) : Beta m n := by
  rw [←e] at q
  exact (FastestPoint.Development.all _).sound.trans q

theorem join (v : T A) {m n : T A} (p : Beta m v) (q : Beta n v) : Beta m n :=
  p.trans q.symm

theorem fill {m n : O} (e : Beta m n) (x : Closed) :
    Beta (sub (plug x) m) (sub (plug x) n) := by
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  exact churchRosser.mpr ⟨_,a.map (fun h => h.subst (fun _ => Par.refl _)),
    b.map (fun h => h.subst (fun _ => Par.refl _))⟩

theorem fill2 {m n : Pair} (e : Beta m n) (u v : Closed) :
    Beta (sub (plug u) (sub (plug (U v)) m)) (sub (plug u) (sub (plug (U v)) n)) := by
  apply fill _ u
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  exact churchRosser.mpr ⟨_,a.map (fun h => h.subst (fun _ => Par.refl _)),
    b.map (fun h => h.subst (fun _ => Par.refl _))⟩

theorem split (f r b g : Closed)
    (a : Beta (U f •ₗ z) (U b •ₗ (U r •ₗ z) •ₗ z))
    (d : Beta (V r •ₗ (V b •ₗ x •ₗ y)) (V g •ₗ x))
    (inf : Infinite g) : Infinite f := by
  obtain ⟨u,good,apart⟩ := inf
  let w i := point (b •ₗ u i)
  have k (i : Nat) : Beta (b •ₗ u i •ₗ w i) (w i) := pointFixed _
  have l (i : Nat) : Beta (r •ₗ w i) (u i) := by
    have j := fill2 d (u i) (w i)
    simp only [V,x,y,sub,cancel,U,plug] at j
    exact (Beta.app .refl (k i).symm).trans (j.trans (good i))
  refine ⟨w,?_,?_⟩
  · intro i
    have j := fill a (w i)
    simp only [U,sub,cancel] at j
    exact j.trans ((Beta.app (.app .refl (l i)) .refl).trans (k i))
  · intro i j t
    exact apart i j ((l i).symm.trans ((Beta.app .refl t).trans (l j)))

theorem inject (f h r g : Closed)
    (a : Beta (U f •ₗ (U h •ₗ z)) (U h •ₗ (U g •ₗ z)))
    (d : Beta (U r •ₗ (U h •ₗ z)) z)
    (inf : Infinite g) : Infinite f := by
  obtain ⟨u,good,apart⟩ := inf
  have k (v : Closed) : Beta (r •ₗ (h •ₗ v)) v := by
    have j := fill d v
    simp only [U,sub,cancel] at j
    exact j
  refine ⟨fun i => h •ₗ u i,?_,?_⟩
  · intro i
    have j := fill a (u i)
    simp only [U,sub,cancel] at j
    exact j.trans (.app .refl (good i))
  · intro i j t
    exact apart i j ((k _).symm.trans ((Beta.app .refl t).trans (k _)))

theorem mixed (f b g : Closed)
    (a : Beta (U f •ₗ z) (U b •ₗ z •ₗ z))
    (d : Beta (U g •ₗ z) (U b •ₗ z •ₗ (U g •ₗ z)))
    (inf : Infinite g) : Infinite f := by
  obtain ⟨u,good,apart⟩ := inf
  refine ⟨u,?_,apart⟩
  intro i
  have j := fill a (u i)
  have k := fill d (u i)
  simp only [U,sub,cancel] at j k
  have e : Beta (g •ₗ u i) (u i) := good i
  exact j.trans ((Beta.app .refl e.symm).trans (k.symm.trans e))

open AffineIterates
open Injective (it)
def Cancels (r : Closed) := ∀ u v : Closed, Beta (r •ₗ u) (r •ₗ v) → Beta u v

theorem injI : Cancels ident := fun u v t =>
  (Beta.symm (identFixed u)).trans (t.trans (identFixed v))

theorem varying (w : Within f) (d : ∀ n (a b : Closed),
    Beta (it f n (const a)) (it f n (const b)) → Beta a b) : Infinite f := by
  apply survivalInfinite w
  rintro ⟨n,v,r,m⟩
  have k (a b : Closed) : Beta a b := by
    apply d n
    rw [← specialize,← specialize]
    have agree : sub (fun _ : Unit => const a) v = sub (fun _ : Unit => const b) v :=
      Order.subAgree (fun _ l => (m l).elim)
    exact (Probes.subRed _ r).sound.trans (by rw [agree]; exact (Probes.subRed _ r).sound.symm)
  exact exclusive (u := ⟨ident,identFixed _,fun _ _ => k _ _⟩) identityInfinite

theorem projection (f r : Closed) (w : Within f)
    (d : Beta (U r •ₗ (U f •ₗ z)) z) : Infinite f := by
  have i : Cancels f := by
    have k (v : Closed) : Beta (r •ₗ (f •ₗ v)) v := by
      have j := fill d v
      simp only [U,sub,cancel] at j
      exact j
    intro u v e
    exact (k u).symm.trans ((Beta.app .refl e).trans (k v))
  apply varying w
  intro n a b
  induction n with
  | zero =>
    intro h
    exact (constApply a ident).symm.trans ((Beta.app h .refl).trans (constApply b ident))
  | succ _ ih => exact fun h => ih (i _ _ h)

theorem propagate (f s : Closed) (w : Within f)
    (d : Beta (V f •ₗ x •ₗ y) (y •ₗ (x •ₗ (V s •ₗ y))))
    (k : ∀ u, Cancels u → Cancels (s •ₗ u)) : Infinite f := by
  have step (a b : Closed) : Beta (f •ₗ a •ₗ b) (b •ₗ (a •ₗ (s •ₗ b))) := by
    have t := fill2 d a b
    simp only [V,x,y,sub,cancel,U,plug] at t
    exact t
  apply varying w
  intro n a b h
  suffices ∀ u, Cancels u →
      Beta (it f n (const a) •ₗ u) (it f n (const b) •ₗ u) → Beta a b from
    this ident injI (.app h .refl)
  clear h
  induction n with
  | zero =>
    intro u _ m
    exact (constApply a u).symm.trans (m.trans (constApply b u))
  | succ n ih =>
    intro u i m
    exact ih _ (k _ i) (i _ _ ((step _ _).symm.trans (m.trans (step _ _))))

theorem after (s : Closed)
    (d : Beta (V s •ₗ x •ₗ y •ₗ V ident) (x •ₗ y)) :
    ∀ u, Cancels u → Cancels (s •ₗ u) := by
  intro u h a b e
  have k (m : Closed) : Beta (s •ₗ u •ₗ m •ₗ ident) (u •ₗ m) := by
    have t := fill2 d u m
    simp only [V,x,y,sub,cancel,U,plug] at t
    exact t
  exact h a b ((k a).symm.trans ((Beta.app e .refl).trans (k b)))

theorem before (s : Closed)
    (d : Beta (V s •ₗ x •ₗ y) (x •ₗ const y)) :
    ∀ u, Cancels u → Cancels (s •ₗ u) := by
  intro u h a b e
  have k (m : Closed) : Beta (s •ₗ u •ₗ m) (u •ₗ const m) := by
    have t := fill2 d u m
    simp only [V,x,y,const,Head.shift,sub,cancel,U,plug] at t
    exact t
  have q := h _ _ ((k a).symm.trans (e.trans (k b)))
  exact (constApply a ident).symm.trans ((Beta.app q .refl).trans (constApply b ident))

#print axioms split
#print axioms inject
#print axioms mixed
#print axioms projection
#print axioms propagate

theorem erase (f : Closed) (d : Beta (U f •ₗ z) (U f •ₗ U ident)) :
    FrontierResearch.Unique f := by
  have eq (v : Closed) (h : Fixed f v) : Beta v (f •ₗ ident) := by
    have t := fill d v
    simp only [U,sub,cancel] at t
    exact (Beta.symm h).trans t
  exact ⟨_,pointFixed f,fun v h => (eq v h).trans (eq _ (pointFixed f)).symm⟩

theorem headed (f g : Closed) (d : Beta f g) (k : Infinite g) : Infinite f := by
  obtain ⟨t,good,apart⟩ := k
  exact ⟨t,fun i => (Beta.app d .refl).trans (good i),apart⟩

#print axioms erase
#print axioms headed
"""


def relevant(t):
    return all(0 in frees(s[0]) for _, s, _ in positions(t)
               if isinstance(s, tuple) and len(s) == 1)


def exceptional(f):
    if relevant(f):
        return 'lambdaI', ('Relevant.infiniteOfLambdaI .refl '
                           '(by simp [Relevant.LambdaI, Relevant.Uses])')
    if L.meet((f, 0), (f, (0,))):
        return 'erase', f"erase _ {L.witness((f, 0), (f, (0,)))}"
    g = reduce(f)
    L.need(g is not None and basic(g) == 'head')
    return 'head', (f"headed {L.lean(f)} {L.lean(g)} {L.witness(f, g)} "
                    f"(Head.firstArgument .refl {L.wrap(g[0])})")


def left():
    table = {L.as_indices(t) for n in range(1, 12) for t in L.normal(n, 0)}
    for t in L.raw(11, 0):
        if all(v not in table for v in L.path(t)):
            yield t


def within(f):
    # Check for an affine inner body after any prefix of leading binders.
    body = f[0]
    prefix = ''
    while isinstance(body, tuple) and len(body) == 1:
        prefix += 'apply AffineIterates.Outer.more; '
        body = body[0]
    return ('(by constructor; exact Nat.le_refl _; ' + prefix +
            'apply AffineIterates.Outer.body; simp [Affine.Body,Affine.count,Affine.top,Affine.extend])')


def projection(f):
    for n in range(1, 4):
        for s in range(n):
            for m in range(3):
                r = L.lam(1, L.app(0, L.lam(n, s), *([(0,)] * m)))
                if L.meet((r, (f, 0)), 0):
                    return r
    raise ValueError('no left inverse')


def proof(f, s):
    a, t, w = L.app, L.lean, L.witness
    if s is None:
        # The hand cases have body y (x (phi y)). Check both open laws.
        phi = L.lam(1, f[0][0][1][1])
        L.need(not frees(phi))
        claim = w(a(f, 1, 0), a(0, a(1, a(phi, 0))))
        if L.meet(a(phi, 1, 0, (0,)), a(1, 0)):
            k = f"(after _ {w(a(phi, 1, 0, (0,)), a(1, 0))})"
        else:
            k = f"(before _ {w(a(phi, 1, 0), a(1, (1,)))})"
        return f"(propagate {t(f)} {t(phi)} {within(f)} {claim} {k})"
    if s[0] == 'bare':
        r = projection(f)
        return f"(projection {t(f)} {t(r)} {within(f)} {w(a(r, a(f, 0)), 0)})"
    if s[0] == 'head':
        return f"(Head.firstArgument .refl {L.wrap(f[0])})"
    if s[0] == 'safe':
        return "(Guard.infinite (by simp [Guard.Safe, Relevant.Uses]) (by simp [Relevant.Uses]))"
    key, g, *args, nxt = s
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
    operands = " ".join(map(t, [f, *args, g]))
    return f"({key} {operands}\n  {p}\n  {q}\n  {proof(g, nxt)})"


def emit():
    print(LEAN)
    for i, (t, f) in enumerate(cases()):
        print(f"-- {L.show(t)}")
        print(f"theorem check{i} : Infinite {L.lean(f)} :=\n  {proof(f, solve(f))}")
        print(f"#print axioms check{i}")
    for j, f in enumerate(left()):
        key, p = exceptional(f)
        title = 'FrontierResearch.Unique' if key == 'erase' else 'Infinite'
        print(f"theorem extra{j} : {title} {L.lean(f)} :=\n  {p}")
        print(f"#print axioms extra{j}")
    print("end Eleven")


def arity_control():
    """Check the three independent counts at free A,B,C by open reductions."""
    check = runpy.run_path(str(Path(__file__).resolve().parents[1]
                               / 'fixed-descent' / 'control.py'))
    steps, named_step = check['steps'], check['named_step']
    totals = Counter()

    def nf(t):
        for _ in range(160):
            redex = next(steps(t), None)
            if not redex:
                return t
            p, v = redex
            L.need(v == named_step(t, p))
            totals['steps'] += 1
            t = v
        raise ValueError('no completed arity check')

    def lam(x, t):
        return x, t, None

    def indices(t, env=('A', 'B', 'C', 'x', 'v', 'w')):
        if isinstance(t, str):
            return env.index(t)
        if len(t) == 3:
            return indices(t[1], (t[0],) + env),
        return tuple(indices(s, env) for s in t)

    def law(u, v):
        L.need(nf(indices(u)) == nf(indices(v)))
        totals['laws'] += 1

    a = L.app
    ident = lam('i', 'i')
    k, j = (lam('i', lam('j', v)) for v in ('i', 'j'))

    def pair(u, v):
        return lam('p', a('p', u, v))

    d = a(k, pair(j, ident))

    def q(u):
        return pair(k, a('C', a(u, ident, j)))

    def p(u, v):
        return pair(d, a(v, ident, k, a('A', a(u, j)), a('B', a(u, j))))

    def build(u, v):
        return lam('y', a('y', p(u, a('y', q(v))), q(u)))

    r = a('x', k)
    f = lam('x', lam('y', a('y', p(r, a('x', a(k, 'y'))), q(r))))
    mix = lam('v', lam('y', a('y', p('v', a('v', 'y')), q('v'))))
    g0 = lam('v', a(mix, 'v', k))
    g1 = lam('v', lam('c', a(mix, 'v', a(k, 'c'))))
    e0 = pair(d, 'w')
    e1 = lam('c', a('c', pair(k, 'w')))
    lift = build('v', 'v')
    law(a(f, a(f, 'x')), build(a(f, 'x', k), r))
    law(a(f, lift), build(a(lift, k), 'v'))
    law(a(lift, k), pair(d, a('A', a('v', j))))
    law(a(e0, j), 'w')
    law(a(g0, 'v'), p('v', a('v', k)))
    law(a(g0, 'v', k), d)
    law(a(g0, e0), pair(d, a('B', 'w')))
    law(a(g1, 'v'), lam('c', a('c', q('v'))))
    law(a(g1, e1), lam('c', a('c', pair(k, a('C', 'w')))))
    law(a(e1, ident, j), 'w')

    # Perform the erroneous common-template replacement on the normal
    # body itself, counting maximal subcalls with a first argument.
    def wrong(t, depth=0):
        if isinstance(t, int):
            return t
        if len(t) == 2 and t[0] == depth - 1:
            if t[1] == indices(k):
                totals['arity_zero'] += 1
                return depth - 1
            L.need(t[1] == (depth - 1,))
            totals['arity_one'] += 1
            return depth - 1, depth - 2
        return tuple(wrong(c, depth + (len(t) == 1)) for c in t)

    L.need(wrong(nf(indices(f))) == nf(indices(mix)))
    L.need(totals['arity_zero'] == 3 and totals['arity_one'] == 1)
    print("arity", dict(sorted(totals.items())))


def audit():
    table = {}
    found = {}
    normal_counts, certs = Counter(), Counter()
    for n in range(1, 12):
        for t in L.normal(n, 0):
            f = L.as_indices(t)
            L.need(normal(f) and not frees(f) and L.node(f) == n and f not in table)
            verdict = tag(t)
            if n < 11:
                if verdict == '?':
                    verdict = L.certificate(t)[1]
            else:
                if verdict == '?':
                    s = solve(f)
                    proof(f, s)
                    kinds = [] if s else ['propagate']
                    while s is not None:
                        kinds.append(s[0])
                        s = s[-1] if len(s) > 1 else None
                    certs[tuple(kinds)] += 1
                    verdict = kinds[0]
                    found[L.show(t)] = 'INF'
                normal_counts[verdict] += 1
            table[f] = verdict in ('constant', 'erase1', 'erase2', 'erase3')
    print("normal", dict(sorted(normal_counts.items())))
    print("paths", dict(sorted(certs.items())))
    terms = L.raw(11, 0)
    L.need(len(set(terms)) == len(terms))
    plain = set()
    counts, extra, rounds = Counter(), Counter(), Counter()
    for t in terms:
        L.need(L.node(t) == 11 and not frees(t))
        if normal(t):
            plain.add(t)
        for j, u in enumerate(L.path(t)):
            if u in table:
                counts[table[u]] += 1
                rounds[j] += 1
                break
        else:
            rule, _ = exceptional(t)
            counts[rule == 'erase'] += 1
            extra[rule] += 1
    L.need(plain == {v for v in table if L.node(v) == 11})
    L.need(set(left()).isdisjoint(plain) and sum(extra.values()) == 17)
    print("size 11", len(terms), "unique", counts[True], "infinite", counts[False])
    print("rounds", dict(sorted(rounds.items())), "extra", dict(sorted(extra.items())))
    # Compare the pinned frontier only after every verdict is computed.
    if len(sys.argv) == 2:
        lines = [s.split('\t')[:2] for s in sys.stdin if s.startswith('λ')]
        L.need(found == dict(lines) and len(lines) == len(found) == 72)
        print("frontier", len(lines), "agree")


if __name__ == '__main__':
    if sys.argv[1:] == ['--stdin']:
        emit()
    elif sys.argv[1:] in ([], ['--frontier']):
        audit()
        arity_control()
    else:
        raise SystemExit('usage: eleven.py [--stdin|--frontier]')
