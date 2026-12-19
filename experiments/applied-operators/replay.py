"""Check the sharp bound against finite closure and project a repeated step.
The control uses the actual D, Q' with small generators and a pair in
place of the field skeleton. --stdin emits two Lean projection checks.
"""
from itertools import count, product
from math import inf
from pathlib import Path
import json
import runpy
import sys

base = Path(__file__).resolve().parents[1]
old = runpy.run_path(str(base / "instruction-order/replay.py"))
label, plain, over, replay, below, walk, app, lam, need, D, qp, I, omega, at = (
    old[k] for k in "label plain over replay below walk app lam need D qp I omega at".split())
trace = runpy.run_path(str(base / "meeting-prefix/trace.py"))
one, J, C, K = (trace[k] for k in ("one", "J", "C", "K"))


def psi(p):
    # p is either closed or the index already shifted under q.
    return lam(1, app(0, J, I, I, I, app(0, J, C, K, I, D, app(p, 0))))


def trial(limit):
    delta = app(D, D)
    need(one(delta, ()) == psi(delta), "waiting binder")
    y = lam(4, app(0, app(2, qp), app(3, 3, psi(3), 1)))
    source = label(app(y, y, delta, omega), count())
    left = [{(0, 0)}, {(0,)}, {()}]
    endpoint = replay(source, left)
    register = (0, 1)
    cell, old_slot = (0, 0, 1), (0, 1)
    b = [{register}]
    need(plain(endpoint) == lam(1, app(0, app(delta, qp),
                                      app(y, y, psi(delta), omega))), "first field")
    e, t, origins = [], delta, []
    for i in range(limit + 1):
        x = replay(source, e)
        need(plain(x) == app(y, y, t, omega), "wrong register")
        r, = (p for p, s in walk(plain(x)) if s == delta)
        origins.append(at(x, r)[0][-1])
        projected = over(source, e, left)
        check = replay(endpoint, projected)
        need(check == replay(x, over(source, left, e)), "labelled join")
        need(plain(check) == lam(1, app(0, app(t, qp),
                                       app(y, y, psi(t), omega))), "next field")
        need(all(len(v) == 2 and len(below(cell, v)) == 1 for v in projected),
             "missing copy in the auxiliary")
        e = b + [below(old_slot, v) for v in projected]
        need(e[-1] == {r}, "step at wrong place")
        need(one(plain(x), r) == plain(replay(source, e)), "named replay")
        t = psi(t)
    need(len(set(origins[:3])) == 3 and len(set(origins[2:])) == 1, "colour")
    return dict(last=limit, colours=len(set(origins)), auxiliary=len(projected))


def bound(h, pairs, limit):
    b = [0]
    for d in range(1, limit+1):
        candidates = [min(h, b[-1]+1)]
        for (c, *u), (v, *w) in pairs:
            if c <= d:
                candidates.append(v)
            for p, q in zip(u, w, strict=True):
                if p <= d:
                    candidates.append(min(v, q+b[d-p]))
        b.append(max(candidates))
    return b


def close(h, pairs):
    # Independently close under the full Cartesian powers of each operation.
    def at_tuple(row, args, col):
        x = row[0]
        for i, point in enumerate(args, start=1):
            x = min(x, row[i]+point[col])
        return x

    pts = {(0, 0), (inf, inf)}
    while True:
        more = {(min(h, a+1), min(h, b+1)) for a, b in pts}
        for u, v in pairs:
            for args in product(pts, repeat=len(u)-1):
                more.add((at_tuple(u, args, 0), at_tuple(v, args, 1)))
        if more <= pts:
            return pts
        pts |= more


def profiles():
    cases = checks = 0
    for h in range(1, 5):
        for r in range(3):
            rows = [(c, *p) for c in range(1, h+1)
                    for p in product(range(1, c+1), repeat=r)]
            extra = [((h, 1), (h, h)), ((1,), (h,))]
            for a, b in product(rows, repeat=2):
                for pairs in ([(a, b)], [(a, b), *extra]):
                    pts = close(h, pairs)
                    for d, score in enumerate(bound(h, pairs, h+2)):
                        need(score == max(y for x, y in pts if x <= d), "bound")
                        checks += 1
                    cases += 1
    need(bound(inf, [((inf, 1), (inf, 2))], 20) == list(range(0, 41, 2)),
         "different leaf depths")
    need(bound(inf, [((2, 1), (inf, 1))], 3) == [0, 1, inf, inf], "lost cap")
    return dict(profiles=cases, comparisons=checks)


# Extension of the weak head calculation from substituted-displays.
CHECK = r"""
import FrontierResearch.WeakHead
namespace FrontierResearch.HeadUnder
open T WeakHead
variable {A B : Type} {m n p q : T A}

inductive Full : {A : Type} → T A → T A → Prop where
  | weak {A : Type} {m n : T A} : Head m n → Full m n
  | lam {A : Type} {m n : T (Option A)} : Full m n → Full (lam m) (lam n)

theorem Full.par (h : Full m n) : Par m n := by
  induction h with
  | weak k => exact k.par
  | lam _ ih => exact .lam ih

inductive Wave : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Wave (var x) (var x)
  | lam {A : Type} {m n : T (Option A)} : Wave m n → Wave (lam m) (lam n)
  | app {A : Type} {m n p q : T A} : Wave m p → Wave n q → Wave (app m n) (app p q)
  | head {A : Type} {m n p : T A} : Wave m n → Full n p → Wave m p

theorem renameHead (h : Head m n) (f : A → B) : Head (ren f m) (ren f n) := by
  induction h with
  | root => rw [contractRen]; exact .root
  | left _ ih => exact .left ih

theorem subHead (h : Head m n) (s : A → T B) : Head (sub s m) (sub s n) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ ih => exact .left ih

theorem Full.rename (h : Full m n) (f : A → B) : Full (ren f m) (ren f n) := by
  induction h generalizing B with
  | weak k => exact .weak (renameHead k f)
  | lam _ ih => exact .lam (ih _)

theorem Full.subst (h : Full m n) (s : A → T B) : Full (sub s m) (sub s n) := by
  induction h generalizing B with
  | weak k => exact .weak (subHead k s)
  | lam _ ih => exact .lam (ih _)

theorem Wave.rename (h : Wave m n) (f : A → B) : Wave (ren f m) (ren f n) := by
  induction h generalizing B with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l r => exact .app (l _) (r _)
  | head _ step ih => exact .head (ih _) (step.rename f)

theorem Wave.subst (h : Wave m n) {s t : A → T B} (k : ∀ x, Wave (s x) (t x)) :
    Wave (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact k _
  | lam _ ih =>
    apply Wave.lam
    apply ih
    intro x
    cases x with
    | none => exact .var _
    | some x => exact (k x).rename some
  | app _ _ l r => exact .app (l k) (r k)
  | head _ step ih => exact .head (ih k) (step.subst t)

theorem Wave.contract {a b : T (Option A)} (h : Wave a b) (k : Wave m n) :
    Wave (sub (plug m) a) (sub (plug n) b) := by
  apply h.subst
  intro x
  cases x with
  | none => exact k
  | some => exact .var _

theorem Wave.red (h : Wave m n) : Red m n := by
  induction h with
  | var => exact .refl
  | lam _ b => exact .lam b
  | app _ _ l r => exact .app l r
  | head _ s b => exact b.trans (.step s.par .refl)

theorem lamShape {a : T (Option A)} (h : Wave (lam a) n) :
    ∃ b, n = lam b ∧ Wave a b := by
  generalize e : lam a = m at h
  induction h with
  | var | app => cases e
  | lam h => cases e; exact ⟨_, rfl, h⟩
  | head _ step ih =>
    obtain ⟨_, rfl, b⟩ := ih e
    cases step with
    | weak j => cases j
    | lam j => exact ⟨_, rfl, b.head j⟩

theorem projectHead (s : Head m n) (h : Par m p) :
    ∃ q, Par n q ∧ (p = q ∨ Head p q) := by
  induction s generalizing p with
  | root =>
    cases h with
    | root l r => exact ⟨_, l.contract r, .inl rfl⟩
    | app l r =>
      cases l with
      | lam b => exact ⟨_, b.contract r, .inr .root⟩
  | left f ih =>
    cases h with
    | root => cases f
    | app l r =>
      obtain ⟨q, j, e⟩ := ih l
      cases e with
      | inl eq => cases eq; exact ⟨_, .app j r, .inl rfl⟩
      | inr g => exact ⟨_, .app j r, .inr (.left g)⟩

theorem Full.project (s : Full m n) (h : Par m p) :
    ∃ q, Par n q ∧ (p = q ∨ Full p q) := by
  induction s with
  | weak k =>
    obtain ⟨_, j, e⟩ := projectHead k h
    exact ⟨_, j, e.imp_right Full.weak⟩
  | lam _ ih =>
    cases h with
    | lam u =>
      obtain ⟨_, j, e⟩ := ih u
      cases e with
      | inl e => cases e; exact ⟨_, .lam j, .inl rfl⟩
      | inr g => exact ⟨_, .lam j, .inr (.lam g)⟩

theorem Wave.project (h : Wave m n) (k : Par m p) :
    ∃ q, Par n q ∧ Wave p q := by
  induction h with
  | var => cases k; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases k with
    | lam u =>
      obtain ⟨_, j, v⟩ := ih u
      exact ⟨_, .lam j, .lam v⟩
  | app l _ il ir =>
    cases k with
    | app u v =>
      obtain ⟨_, a, b⟩ := il u
      obtain ⟨_, c, d⟩ := ir v
      exact ⟨_, .app a c, .app b d⟩
    | root u v =>
      obtain ⟨_, rfl, _⟩ := lamShape l
      obtain ⟨_, j, b⟩ := il (.lam u)
      obtain ⟨_, c, d⟩ := ir v
      cases j with
      | lam a =>
        obtain ⟨_, e, y⟩ := lamShape b
        cases e
        exact ⟨_, .root a c, y.contract d⟩
  | head _ s ih =>
    obtain ⟨_, a, b⟩ := ih k
    obtain ⟨_, j, e⟩ := s.project a
    cases e with
    | inl e => cases e; exact ⟨_, j, b⟩
    | inr x => exact ⟨_, j, b.head x⟩

theorem transport (k : Red m p) (h : Wave m n) :
    ∃ q, Red n q ∧ Wave p q := by
  induction k generalizing n with
  | refl => exact ⟨_, .refl, h⟩
  | step a _ ih =>
    obtain ⟨_, e, f⟩ := h.project a
    obtain ⟨_, c, d⟩ := ih f
    exact ⟨_, .step e c, d⟩

#print axioms transport
end FrontierResearch.HeadUnder


namespace FrontierResearch.Origin
open T
variable {A B : Type} {m n p q : T A} {z : A}

/-- A blue application of l to r is encoded as z l r. Red applications
    are ordinary applications. Only Mixed is allowed to fire a blue one. -/
inductive Mixed : {A : Type} → A → T A → T A → Prop where
  | var {A : Type} {z : A} (x : A) : Mixed z (var x) (var x)
  | lam {A : Type} {z : A} {m n : T (Option A)} :
      Mixed (some z) m n → Mixed z (lam m) (lam n)
  | app {A : Type} {z : A} {m n p q : T A} :
      Mixed z m p → Mixed z n q → Mixed z (app m n) (app p q)
  | red {A : Type} {z : A} {a b : T (Option A)} {m n : T A} :
      Mixed (some z) a b → Mixed z m n →
        Mixed z (app (lam a) m) (sub (plug n) b)
  | blue {A : Type} {z : A} {a b : T (Option A)} {m n : T A} :
      Mixed (some z) a b → Mixed z m n →
        Mixed z (app (app (var z) (lam a)) m) (sub (plug n) b)

theorem Mixed.rename (h : Mixed z m n) (f : A → B) :
    Mixed (f z) (ren f m) (ren f n) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ b => exact .lam (b (Option.map f))
  | red _ _ l r => rw [contractRen]; exact .red (l (Option.map f)) (r _)
  | blue _ _ l r => rw [contractRen]; exact .blue (l (Option.map f)) (r _)

theorem lift {s t : A → T B} {w : B} (h : ∀ x, Mixed w (s x) (t x)) :
    ∀ x, Mixed (some w) (up s x) (up t x)
  | none => .var _
  | some x => (h x).rename some

theorem Mixed.subst (h : Mixed z m n) {s t : A → T B} {w : B}
    (e : s z = T.var w) (k : ∀ x, Mixed w (s x) (t x)) :
    Mixed w (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact k _
  | app _ _ l r => exact .app (l e k) (r e k)
  | lam _ b => exact .lam (b (by rw [up,e]; rfl) (lift k))
  | red _ _ l r =>
    rw [contractSub]
    exact .red (l (by rw [up,e]; rfl) (lift k)) (r e k)
  | blue _ _ l r =>
    rw [contractSub]
    simp only [sub, e]
    exact .blue (l (by rw [up,e]; rfl) (lift k)) (r e k)

theorem Mixed.contract {a b : T (Option A)}
    (h : Mixed (some z) a b) (k : Mixed z m n) :
    Mixed z (sub (plug m) a) (sub (plug n) b) := by
  apply h.subst (s := plug m) (w := z) rfl
  intro x
  cases x with
  | none => exact k
  | some => exact .var _

theorem Mixed.square (h : Mixed z m n) (k : Par m p) :
    ∃ q, Par n q ∧ Mixed z p q := by
  induction h with
  | var => cases k; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases k with
    | lam u =>
      obtain ⟨_, a, b⟩ := ih u
      exact ⟨_, .lam a, .lam b⟩
  | app f _ l r =>
    cases k with
    | app u v =>
      obtain ⟨_, a, b⟩ := l u
      obtain ⟨_, c, d⟩ := r v
      exact ⟨_, .app a c, .app b d⟩
    | root u v =>
      cases f
      obtain ⟨_, a, b⟩ := l (.lam u)
      obtain ⟨_, c, d⟩ := r v
      cases a with
      | lam j =>
        cases b with
        | lam t => exact ⟨_, .root j c, t.contract d⟩
  | red _ _ l r =>
    cases k with
    | app u v =>
      cases u with
      | lam j =>
        obtain ⟨_, a, b⟩ := l j
        obtain ⟨_, c, d⟩ := r v
        exact ⟨_, a.contract c, .red b d⟩
    | root u v =>
      obtain ⟨_, a, b⟩ := l u
      obtain ⟨_, c, d⟩ := r v
      exact ⟨_, a.contract c, b.contract d⟩
  | blue _ _ l r =>
    cases k with
    | app u v =>
      cases u with
      | app g w =>
        cases g
        cases w with
        | lam j =>
          obtain ⟨_, a, b⟩ := l j
          obtain ⟨_, c, d⟩ := r v
          exact ⟨_, a.contract c, .blue b d⟩

inductive Path (z : A) : T A → T A → Prop where
  | done {m : T A} : Path z m m
  | more {m n p : T A} : Mixed z m n → Path z n p → Path z m p

theorem strip (h : Path z m n) (k : Par m p) :
    ∃ q, Par n q ∧ Path z p q := by
  induction h generalizing p with
  | done => exact ⟨_, k, .done⟩
  | more a _ ih =>
    obtain ⟨_, b, c⟩ := a.square k
    obtain ⟨_, d, e⟩ := ih b
    exact ⟨_, d, .more c e⟩

theorem rectangle (h : Path z m n) (k : Red m p) :
    ∃ q, Red n q ∧ Path z p q := by
  induction k generalizing n with
  | refl => exact ⟨_, .refl, h⟩
  | step a _ ih =>
    obtain ⟨_, b, c⟩ := strip h a
    obtain ⟨_, d, e⟩ := ih c
    exact ⟨_, .step b d, e⟩

theorem preserve (h : Path z m n) (k : Red m p)
    (inert : ∀ {r}, Par n r → n = r) : Path z p n := by
  obtain ⟨_, a, b⟩ := rectangle h k
  suffices ∀ {s}, Red n s → n = s by rwa [this a]
  clear a b h
  intro s t
  induction t with
  | refl => rfl
  | step u _ ih =>
    cases inert u
    exact ih inert

#print axioms rectangle
#print axioms preserve
end FrontierResearch.Origin
"""

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(CHECK)
    elif sys.argv[1:]:
        raise SystemExit("use --stdin or no arguments")
    else:
        print(json.dumps({"trial": trial(14), **profiles()}, sort_keys=True))
