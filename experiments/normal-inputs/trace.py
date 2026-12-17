"""An ordinary lambda witness for three missed openings, using no new constants."""
from itertools import product
from collections import Counter
from pathlib import Path
from runpy import run_path
import json
import sys

e = run_path(str(Path(__file__).resolve().parents[1] / "earlier-releases/trace.py"))
(app, I, Q, zero, succ, lam, normal, head, generator, gate, field, need, slot) = (
    e[key] for key in "app I Q zero succ lam normal head generator gate field need slot".split()
)
p = e["env"]["prev"]["old"]
walk, redex = p["walk"], p["redex"]
step = e["env"]["prev"]["step"]


def clear(t):
    # The list of applications to clear is read before substituting I.
    def sites(v, d=0, path=()):
        if isinstance(v, int):
            return
        if len(v) == 2 and v[0] == d:
            yield path
        for i, sub in enumerate(v):
            yield from sites(sub, d+(len(v) == 1), path+(i,))
    places = sorted(sites(t), key=len, reverse=True)
    t = head(app((t,), I), (), 1)
    for path in places:
        t = step(t, path)
    return t


def sharp():
    f, g = generator(-1, 5, False)
    t = succ(zero)
    # Extra free name behind three binders and behind the binder of Q.
    q = lam(1, app(0, I, app(4, 0)))
    d = lam(3, app(2, app(3, f), f, g, 0, t, app(0, app(2, q, 1)),
                   app(2, app(3, g), f, g, 0, t)))
    source = app(Q, d)
    z = gate(f, g)
    need(clear(source) == app(Q, z), "literal terminal")

    r = source
    steps = 0
    for steps in range(32):
        addr = next((q for q, w in walk(r) if redex(w)), None)
        if addr is None:
            break
        r = step(r, addr)
    need(normal((r,)), "open normalization")
    pending = app(z, I, z)
    expected = field(f, g, field(f, g, pending))
    need(clear(r) == expected, "two fields and pending gate")
    last = head(pending, (), 2)
    for site in ((0,), (0,)+slot, (0, 1)):
        last = head(last, site, 1)
    need(last == field(f, g, app(Q, z)), "third field")
    return steps


def classify(q0, q1, d):
    # Each Q records whether the first e, the first application,
    # the I and its body, and the second e are unblocked.
    # D records lambda r, i on the old path, its application to Q,
    # the internal Q itself and r on the old path.
    layer = 0
    outer = True
    q = q0
    while layer < 4:
        if not (outer and q[0]):
            return str(layer+1)
        layer += 1
        can_open_next = q[2] and d[1] and d[2] and d[3]
        if not can_open_next:
            return str(layer)
        if not (q[1] and d[0]):
            return str(layer+1)
        outer = q[3] and d[4]
        q = q1
    return "repeat"


def cases():
    counts = Counter()
    for bits in product((False, True), repeat=13):
        answer = classify(bits[:4], bits[4:8], bits[8:])
        need(answer in {"1", "2", "3", "repeat"}, "late finite stop")
        counts[answer] += 1
    return dict(sorted(counts.items()))


LEAN = r"""import FrontierResearch.FastestPoint.Development

namespace NormalInputs
open FrontierResearch T
variable {A B : Type} {k : A} {m n p q : T A}

def wall (k : A) : Nat → T A → T A
  | 0, t => t
  | i+1, t => app (var k) (wall k i t)

theorem renWall (f : A → B) (i : Nat) (t : T A) :
    ren f (wall k i t) = wall (f k) i (ren f t) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [wall,ren,ih]

theorem subWall (f : A → T B) {l : B} (h : f k = T.var l) (i : Nat) (t : T A) :
    sub f (wall k i t) = wall l i (sub f t) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [wall,sub,h,ih]

inductive Cross : {A : Type} → A → T A → T A → Prop where
  | var {A : Type} {k : A} (x : A) : Cross k (var x) (var x)
  | app {A : Type} {k : A} {a b c d : T A} :
    Cross k a c → Cross k b d → Cross k (app a b) (app c d)
  | lam {A : Type} {k : A} {u v : T (Option A)} :
    Cross (some k) u v → Cross k (lam u) (lam v)
  | fire {A : Type} {k : A} {u v : T (Option A)} {b d : T A} (i : Nat) :
    Cross (some k) u v → Cross k b d →
    Cross k (T.app (wall k (i+1) (T.lam u)) b)
      (T.app (T.var k) (sub (plug (T.app (T.var k) d)) v))

theorem Cross.rename (h : Cross k m n) (r : A → B) :
    Cross (r k) (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ a b => exact .app (a r) (b r)
  | lam _ a => exact .lam (a (Option.map r))
  | fire i _ _ a b =>
    simp only [ren, renWall, contractRen]
    exact .fire i (a (Option.map r)) (b r)

theorem Cross.useSub (h : Cross k m n) {r s : A → T B} {l : B}
    (f : r k = T.var l) (g : s k = T.var l) (a : ∀ x, Cross l (r x) (s x)) :
    Cross l (sub r m) (sub s n) := by
  have lifts {X Y : Type} {k : X} {l : Y} {t : X → T Y}
      (e : t k = T.var l) : up t (some k) = T.var (some l) := by rw [up,e,ren]
  have both {X Y : Type} {l : Y} {s t : X → T Y} (a : ∀ x, Cross l (s x) (t x)) :
      ∀ x, Cross (some l) (up s x) (up t x) := by
    intro x
    cases x with
    | none => exact .var _
    | some x => exact (a x).rename some
  induction h generalizing B with
  | var x => exact a x
  | app _ _ u v => exact .app (u f g a) (v f g a)
  | lam _ u => exact .lam (u (lifts f) (lifts g) (both a))
  | fire i _ _ u v =>
    simp only [sub, subWall _ f, g, contractSub]
    exact .fire i (u (lifts f) (lifts g) (both a)) (v f g a)

theorem Cross.insert {u v : T (Option A)} (h : Cross (some k) u v)
    (a : Cross k m n) : Cross k (sub (plug m) u) (sub (plug n) v) := by
  apply h.useSub (r := plug m) (s := plug n) (l := k) rfl rfl
  intro x
  cases x with
  | none => exact a
  | some => exact .var _

theorem wallStep {u : T (Option A)} (i : Nat) (h : Par (wall k i (lam u)) n) :
    ∃ v, n = wall k i (lam v) ∧ Par u v := by
  induction i generalizing n with
  | zero =>
    rw [wall] at h
    cases h with
    | lam p => exact ⟨_,rfl,p⟩
  | succ i ih =>
    rw [wall] at h
    cases h with
    | app a b =>
      cases a
      obtain ⟨v,rfl,p⟩ := ih b
      exact ⟨v,rfl,p⟩

theorem Cross.slide (h : Cross k m n) (p : Par m q) :
    ∃ w, Par n w ∧ Cross k q w := by
  induction h with
  | var => cases p; exact ⟨_,.var _,.var _⟩
  | lam _ ih =>
    cases p with
    | lam b =>
      obtain ⟨_,a,d⟩ := ih b
      exact ⟨_,.lam a,.lam d⟩
  | app l _ ih jh =>
    cases p with
    | app a b =>
      obtain ⟨_,u,v⟩ := ih a
      obtain ⟨_,w,z⟩ := jh b
      exact ⟨_,.app u w,.app v z⟩
    | root a b =>
      obtain ⟨_,u,v⟩ := ih (.lam a)
      obtain ⟨_,w,z⟩ := jh b
      cases l
      cases u with
      | lam d =>
        cases v with
        | lam e => exact ⟨_,.root d w,e.insert z⟩
  | fire i _ _ ih jh =>
    rw [wall] at p
    cases p with
    | app a b =>
      obtain ⟨_,rfl,f⟩ := wallStep (k := _) (i+1) a
      obtain ⟨_,u,v⟩ := ih f
      obtain ⟨_,w,z⟩ := jh b
      exact ⟨_,.app (.var _) (u.contract (.app (.var _) w)),.fire i v z⟩

def Bare : T A → Prop
  | lam _ => False
  | _ => True

def NF {A : Type} : T A → Prop
  | var _ => True
  | app a b => Bare a ∧ NF a ∧ NF b
  | lam u => NF u

theorem bareRen (f : A → B) (e : Bare m) : Bare (ren f m) := by
  cases m <;> exact e

theorem nfRen (f : A → B) (e : NF m) : NF (ren f m) := by
  induction m generalizing B with
  | var => exact True.intro
  | lam _ ih => exact ih (Option.map f) e
  | app _ _ ih jh =>
    rw [NF] at e
    exact ⟨bareRen _ e.1,ih _ e.2.1,jh _ e.2.2⟩

theorem nfSub (s : A → T B) (good : ∀ x, Bare (s x) ∧ NF (s x)) (e : NF m) :
    NF (sub s m) := by
  induction m generalizing B with
  | var x => exact (good x).2
  | lam a ih =>
    rw [sub,NF]
    apply ih _ _ e
    rintro (_|x)
    · exact ⟨True.intro,True.intro⟩
    · exact ⟨bareRen _ (good x).1,nfRen _ (good x).2⟩
  | app a _ ih jh =>
    rw [NF] at e
    rw [sub,NF]
    refine ⟨?_,ih _ good e.2.1,jh _ good e.2.2⟩
    cases a with
    | var x => exact (good x).1
    | lam => exact e.1
    | app => exact True.intro

theorem wallNF {i : Nat} (e : NF (wall k i m)) : NF m := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [wall,NF] at e
    exact ih e.2.2

theorem Cross.preserve (h : Cross k m n) (e : NF m) : NF n := by
  induction h with
  | var => exact e
  | lam _ ih => exact ih e
  | app a _ ih jh =>
    rw [NF] at e ⊢
    refine ⟨?_,ih e.2.1,jh e.2.2⟩
    cases a <;> first | exact True.intro | exact e.1
  | @fire A k u v b d i _ _ ih jh =>
    rw [NF] at e ⊢
    refine ⟨True.intro,True.intro,nfSub _ ?_ (ih (wallNF (m := T.lam u) e.2.1))⟩
    rintro (_|x)
    · exact ⟨True.intro,True.intro,True.intro,jh e.2.2⟩
    · exact ⟨True.intro,True.intro⟩

theorem across (h : Cross k m n) (d : Red m q) (e : NF q) :
    ∃ w, Red n w ∧ Cross k q w ∧ NF w := by
  induction d generalizing n with
  | refl => exact ⟨_,.refl,h,h.preserve e⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.slide a
    obtain ⟨_,t,y,z⟩ := ih v e
    exact ⟨_,.step u t,y,z⟩

open FrontierResearch.FastestPoint.Development

theorem devSub (s : A → T B) (e : ∀ x, Bare (s x)) (t : T A) :
    dev (sub s t) = sub (fun x => dev (s x)) (dev t) := by
  have shift {X Y : Type} {σ : X → T Y} (a : ∀ x, Bare (σ x)) :
      ∀ i, Bare (up σ i) := by
    rintro (_|x)
    · exact True.intro
    · exact bareRen _ (a x)
  induction t generalizing B with
  | var => rfl
  | lam u ih =>
    rw [sub,dev,dev,sub,ih _ (shift e)]
    congr 2
    funext x
    cases x with
    | none => rfl
    | some x => exact devRen _ _
  | app a b ih jh =>
    cases a with
    | var x =>
      have t := e x
      simp only [sub,dev]
      cases eq : s x with
      | lam => rw [eq] at t; exact False.elim t
      | app => exact congrArg (T.app _) (jh _ e)
      | var => exact congrArg (T.app _) (jh _ e)
    | app =>
      simp only [sub,dev] at ih ⊢
      rw [ih _ e,jh _ e]
    | lam =>
      have h := ih _ e
      simp only [sub,dev] at h ⊢
      rw [T.lam.inj h,jh _ e,contractSub]

theorem devWall (k : A) (i : Nat) (t : T A) :
    dev (wall k i t) = wall k i (dev t) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [wall,dev,ih]

theorem devPlug (u : T (Option A)) (k : A) (n : T A) :
    dev (sub (plug (app (var k) n)) u) = sub (plug (app (var k) (dev n))) (dev u) := by
  have e : ∀ x, Bare (plug (app (var k) n) x) := by rintro (_|x) <;> exact True.intro
  rw [devSub _ e]
  congr 1
  funext x
  cases x <;> rfl

theorem Cross.full (h : Cross k m n) : Cross k (dev m) (dev n) := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app a _ ih jh =>
    cases a with
    | var => exact .app ih jh
    | app => exact .app ih jh
    | fire => exact .app ih jh
    | lam =>
      cases ih with
      | lam f => exact f.insert jh
  | @fire A k u v b d i _ _ ih jh =>
    have eq : dev (T.app (wall k (i+1) (T.lam u)) b) =
        T.app (wall k (i+1) (T.lam (dev u))) (dev b) := by
      have e := devWall k (i+1) (T.lam u)
      rw [dev] at e
      rw [← e]
      rfl
    simp only [eq,dev,devPlug]
    exact .fire i ih jh

theorem slidePath (h : Cross k m n) (d : Red m q) :
    ∃ w, Red n w ∧ Cross k q w := by
  induction d generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.slide a
    obtain ⟨_,t,y⟩ := ih v
    exact ⟨_,.step u t,y⟩

inductive Many (k : A) : T A → T A → Prop where
  | refl {x} : Many k x x
  | more {x y z} : Many k x y → Cross k y z → Many k x z

theorem Many.full (h : Many k m n) : Many k (dev m) (dev n) := by
  induction h with
  | refl => exact .refl
  | more _ a ih => exact .more ih a.full

theorem Many.complete (h : Many k m n) (d : Red m q) :
    ∃ w, Red n w ∧ Many k q w := by
  induction h with
  | refl => exact ⟨_,d,.refl⟩
  | more _ a ih =>
    obtain ⟨_,u,v⟩ := ih
    obtain ⟨_,t,y⟩ := slidePath a u
    exact ⟨_,t,.more v y⟩

inductive Trace (k : A) : T A → T A → Prop where
  | refl {x} : Trace k x x
  | inside {x y z} : Trace k x y → Par y z → Trace k x z
  | over {x y z} : Trace k x y → Cross k y z → Trace k x z

theorem postpone (h : Trace k m n) (d : Red m p) :
    ∃ x y, Red p x ∧ Red n y ∧ Many k x y := by
  induction h with
  | refl => exact ⟨_,_,.refl,d,.refl⟩
  | inside _ a ih =>
    obtain ⟨x,y,u,v,e⟩ := ih
    obtain ⟨_,j,l⟩ := v.strip a
    exact ⟨_,_,u.trans (.step (all x) .refl),l.trans (.step (finish j) .refl),e.full⟩
  | over _ a ih =>
    obtain ⟨x,y,u,v,e⟩ := ih
    obtain ⟨_,j,l⟩ := slidePath a v
    exact ⟨_,_,u,j,.more e l⟩

#print axioms across
#print axioms postpone
#print axioms Many.complete
end NormalInputs
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        print(json.dumps(dict(normalize=sharp(), contractions=e["counts"]["beta"],
                              circuit=cases()), indent=2))
