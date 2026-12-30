# Head.lean

Historical Lean input for hourly/20261227-0017/joint. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.WeakHead

-- Does reaching the literal omega field by weak-head steps suffice
-- to absorb every other field reading? No normalization of operands.
namespace Guard27
open FrontierResearch T WeakHead
variable {A : Type}
local infixl:70 " ⬝ " => T.app
def delta : T A := lam (var none ⬝ var none)
def loop : T A := delta ⬝ delta

theorem deltaRigid : Rigid (delta (A:=A)) := rigidLam (rigidSpine none 1)

theorem loopRigid : Rigid (loop (A:=A)) := by
  intro n h
  unfold loop at *
  cases h with
  | app a b => rw [deltaRigid a, deltaRigid b]
  | root a b =>
    rw [rigidSpine none 1 a,deltaRigid b]
    rfl

theorem neverLam {x : T (Option A)} (h : Red (lam x) loop) : False := by
  obtain ⟨_,p,b⟩ := factor h
  cases p with
  | refl => cases b
  | step a _ => cases a

theorem comparable {x y z : T A} (p : Path x y) (q : Path x z) :
    Path y z ∨ Path z y := by
  induction p with
  | refl => exact .inl q
  | step a _ ih =>
    cases q with
    | refl => exact .inr (.step a (by assumption))
    | step b path =>
      cases Head.det a b
      exact ih path

theorem still {x y : T A} (h : Head x x) (q : Path x y) : y = x := by
  induction q with
  | refl => rfl
  | step a _ ih =>
    cases Head.det h a
    exact ih h

theorem keep {x t : T A} (p : Path x t) {u c v r : T A}
    (e : x = u ⬝ c ⬝ v ⬝ r) (h : Red u loop) :
    ∃ z, t = z ⬝ c ⬝ v ⬝ r ∧ Red z loop := by
  induction p generalizing u with
  | refl => exact ⟨u,e,h⟩
  | step a _ ih =>
    subst e
    cases a with
    | left b =>
      cases b with
      | left d =>
        cases d with
        | root => exact (neverLam h).elim
        | left m =>
          obtain ⟨_,g,f⟩ := Red.confluent (Red.step m.par .refl) h
          rw [loopRigid.eq f] at g
          exact ih rfl g

theorem sameField {x c v r c' v' r' : T A}
    (h : Path x (loop ⬝ c ⬝ v ⬝ r))
    (g : Red x (loop ⬝ c' ⬝ v' ⬝ r')) :
    Red (loop ⬝ c ⬝ v ⬝ r) (loop ⬝ c' ⬝ v' ⬝ r') := by
  obtain ⟨_,p,f⟩ := factor g
  rcases comparable h p with a | b
  · have eq := still (.left (.left (.left .root))) a
    rw [eq] at f
    exact f.red
  · cases f with
    | app f fr =>
      cases f with
      | app f fv =>
        cases f with
        | app f fc =>
          obtain ⟨_,e,_⟩ := keep b rfl f.red
          cases e
          exact .app (.app (.app .refl fc) fv) fr

#print axioms sameField
end Guard27

namespace Guard27
open FrontierResearch T WeakHead
variable {A : Type}
local infixl:70 " ⬝ " => T.app

-- The leading expression need only have a reduct to the loop.
theorem absorb {x u c v r c' v' r' : T A}
    (h : Path x (u ⬝ c ⬝ v ⬝ r)) (hu : Red u loop)
    (g : Red x (loop ⬝ c' ⬝ v' ⬝ r')) :
    Red (loop ⬝ c ⬝ v ⬝ r) (loop ⬝ c' ⬝ v' ⬝ r') := by
  obtain ⟨_,p,f⟩ := factor g
  rcases comparable h p with a | b
  · obtain ⟨_,e,_⟩ := keep a rfl hu
    subst e
    cases f with
    | app f fr =>
      cases f with
      | app f fv =>
        cases f with
        | app _ fc => exact .app (.app (.app .refl fc) fv) fr
  · cases f with
    | app f fr =>
      cases f with
      | app f fv =>
        cases f with
        | app f fc =>
          obtain ⟨_,e,_⟩ := keep b rfl f.red
          cases e
          exact .app (.app (.app .refl fc) fv) fr

theorem commonField {x c v r : T A}
    (g : Red x (loop ⬝ c ⬝ v ⬝ r)) :
    ∃ c₀ v₀ r₀, Red x (loop ⬝ c₀ ⬝ v₀ ⬝ r₀) ∧
       ∀ a b d, Red x (loop ⬝ a ⬝ b ⬝ d) →
         Red (loop ⬝ c₀ ⬝ v₀ ⬝ r₀) (loop ⬝ a ⬝ b ⬝ d) := by
  obtain ⟨_,p,f⟩ := factor g
  cases f with
  | app f _ =>
    cases f with
    | app f _ =>
      cases f with
      | app f _ =>
        exact ⟨_,_,_,p.red.trans (.app (.app (.app f.red .refl) .refl) .refl),
          fun _ _ _ a => absorb p f.red a⟩

#print axioms absorb
#print axioms commonField
end Guard27

namespace Guard27
open FrontierResearch T WeakHead
variable {A : Type}
local infixl:70 " ⬝ " => T.app

theorem fields {a b d a' b' d' : T A}
    (h : Red (loop ⬝ a ⬝ b ⬝ d) (loop ⬝ a' ⬝ b' ⬝ d')) :
    Red a a' ∧ Red b b' ∧ Red d d' := by
  obtain ⟨_,p,f⟩ := factor h
  have eq := still (.left (.left (.left .root))) p
  rw [eq] at f
  cases f with
  | app f r =>
    cases f with
    | app f s =>
      cases f with
      | app _ t => exact ⟨t,s,r⟩

-- Reducing just the key and terminal preserves each reachable middle operand.
theorem preserve {c v r a b d k t : T A}
    (h : Red (loop ⬝ c ⬝ v ⬝ r) (loop ⬝ a ⬝ b ⬝ d))
    (l : Red c k) (s : Red r t) :
    ∃ a' d', Red a a' ∧ Red d d' ∧
        Red (loop ⬝ k ⬝ v ⬝ t) (loop ⬝ a' ⬝ b ⬝ d') := by
  obtain ⟨ha,hb,hd⟩ := fields h
  obtain ⟨i,u,w⟩ := Red.confluent ha l
  obtain ⟨j,g,o⟩ := Red.confluent hd s
  exact ⟨i,j,u,g,.app (.app (.app .refl w) hb) o⟩

theorem middle {x a b d k y t : T A}
    (h : Red x (loop ⬝ a ⬝ b ⬝ d)) (g : Red x (loop ⬝ k ⬝ y ⬝ t)) :
    ∃ c v r, Red x (loop ⬝ c ⬝ v ⬝ r) ∧ Red v y ∧
      ∃ a' d', Red a a' ∧ Red d d' ∧
        Red (loop ⬝ k ⬝ v ⬝ t) (loop ⬝ a' ⬝ b ⬝ d') := by
  obtain ⟨c,v,r,p,q⟩ := commonField h
  obtain ⟨e,f,z⟩ := fields (q _ _ _ g)
  exact ⟨c,v,r,p,f,preserve (q _ _ _ h) e z⟩

#print axioms fields
#print axioms preserve
#print axioms middle
end Guard27

```
