import FrontierResearch.SlotDepth.Collision

/-! A protected occurrence lies inside the argument of a literal copy of C.
    The function part must still be checked. No linearity condition on terms. -/
namespace FrontierResearch.GuardedOccurrences.Basic
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

structure Guard (C : Closed) : Prop where
  rigid : Rigid C
  app : ∃ l r, C = l ·ₗ r

theorem zero : Guard loopZero :=
  ⟨inertRigid (s := fun _ : Unit => loopZero) (fun _ => .inr rfl) (),_,_,rfl⟩

theorem Guard.lift (h : Guard C) : Rigid (closedIn C : T A) := by
  intro _ p
  obtain ⟨_,d,rfl⟩ := unrenameStep C p
  rw [h.rigid d]
  rfl

theorem Guard.notLam (h : Guard C) {t : T (Option A)} : lam t ≠ closedIn C := by
  obtain ⟨_,_,rfl⟩ := h.app
  intro b
  cases b

theorem closedRen (C : Closed) (f : A → B) : ren f (closedIn C) = closedIn C := by
  rw [renAsSub,closedSub]

def allow (P : A → Prop) : Option A → Prop
  | none => True
  | some x => P x

def Safe (C : Closed) {A : Type} (P : A → Prop) : T A → Prop
  | var x => P x
  | lam t => Safe C (allow P) t
  | app l r => Safe C P l ∧ (l = closedIn C ∨ Safe C P r)

theorem Safe.rename (h : Safe C P m) {f : A → B} {Q : B → Prop}
    (s : ∀ x, P x → Q (f x)) : Safe C Q (ren f m) := by
  induction m generalizing B with
  | var x => exact s x h
  | lam _ ih =>
    apply ih h (f := Option.map f) (Q := allow Q)
    intro x a
    cases x with
    | none => trivial
    | some x => exact s x a
  | app _ _ l r =>
    refine ⟨l h.1 s,?_⟩
    rcases h.2 with e | t
    · left
      rw [e,closedRen]
    · exact .inr (r t s)

theorem Safe.substitute (h : Safe C P m) {s : A → T B} {Q : B → Prop}
    (d : ∀ x, P x → Safe C Q (s x)) : Safe C Q (sub s m) := by
  induction m generalizing B with
  | var x => exact d x h
  | lam _ ih =>
    apply ih h (s := up s) (Q := allow Q)
    intro x a
    cases x with
    | none => exact True.intro
    | some x => exact (d x a).rename (f := some) (fun _ u => u)
  | app _ _ l r =>
    refine ⟨l h.1 d,?_⟩
    rcases h.2 with e | t
    · left
      rw [e,closedSub]
    · exact .inr (r t d)

theorem Safe.step (h : Safe C P m) (g : Guard C) (d : Par m n) : Safe C P n := by
  induction d with
  | var => exact h
  | lam _ ih => exact ih (P := allow P) h
  | app u _ l r =>
    refine ⟨l h.1,?_⟩
    rcases h.2 with e | t
    · rw [e] at u
      exact .inl (g.lift u)
    · exact .inr (r t)
  | @root A _ _ _ q _ _ l r =>
    apply (l (P := allow P) h.1).substitute (s := plug q)
    intro x a
    cases x with
    | none => exact r (h.2.resolve_left g.notLam)
    | some x => exact a

theorem Safe.red (h : Safe C P m) (g : Guard C) (d : Red m n) : Safe C P n := by
  induction d with
  | refl => exact h
  | step p _ ih => exact ih (h.step g p)

def Hidden (C : Closed) (m : T A) := ∃ n, Red m n ∧ Safe C (fun _ => False) n

theorem Hidden.move (h : Hidden C m) (g : Guard C) (b : Beta n m) : Hidden C n := by
  obtain ⟨_,u,t⟩ := h
  obtain ⟨_,p,q⟩ := churchRosser.mp (b.trans u.sound)
  exact ⟨_,p,t.red g q⟩

theorem Hidden.subst (h : Hidden C m) (s : A → T B) : Hidden C (sub s m) := by
  obtain ⟨_,u,t⟩ := h
  exact ⟨_,subRed s u,t.substitute (fun _ a => a.elim)⟩

end FrontierResearch.GuardedOccurrences.Basic
