import FrontierResearch.GuardedOccurrences.Basic

/-! Agreement of syntax except inside arguments of C. A term as small as C
    has no such argument. This handles overlaps in transitivity. -/
namespace FrontierResearch.GuardedOccurrences.Exterior
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

inductive Same (C : Closed) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Same C (T.var x) (T.var x)
  | lam {A : Type} {u v : T (Option A)} : Same C u v → Same C (T.lam u) (T.lam v)
  | app {A : Type} {a b c d : T A} :
      Same C a c → Same C b d → Same C (a ·ₗ b) (c ·ₗ d)
  | skip {A : Type} {p q : T A} : Same C (closedIn C ·ₗ p) (closedIn C ·ₗ q)

theorem Same.refl (m : T A) : Same C m m := by
  induction m with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ ih => exact .lam ih

theorem Same.symm (h : Same C m n) : Same C n m := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ ih => exact .lam ih
  | skip => exact .skip

theorem Same.small (h : Same C m n) (s : nodes m ≤ nodes C) : m = n := by
  induction h with
  | var => rfl
  | lam _ ih =>
    rw [nodes] at s
    exact congrArg T.lam (ih (by omega))
  | app _ _ l r =>
    rw [nodes] at s
    rw [l (by omega),r (by omega)]
  | skip =>
    rw [nodes,closedIn,nodesRen] at s
    omega

theorem unique (h : Same C (closedIn C) n) : n = closedIn C :=
  (h.small (by rw [closedIn,nodesRen]; exact Nat.le_refl _)).symm

theorem Same.trans (h : Same C m n) (u : Same C n p) : Same C m p := by
  induction h with
  | var => exact u
  | lam _ ih =>
    cases u with
    | lam v => exact .lam (ih v)
  | app a _ l r =>
    cases u with
    | app c d => exact .app (l c) (r d)
    | skip =>
      rw [unique a.symm]
      exact .skip
  | skip =>
    cases u with
    | app a _ =>
      rw [unique a]
      exact .skip
    | skip => exact .skip

theorem Same.rename (h : Same C m n) (f : A → B) : Same C (ren f m) (ren f n) := by
  induction h generalizing B with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l r => exact .app (l f) (r f)
  | skip =>
    rw [ren,ren,closedRen]
    exact .skip

variable {s t : A → T B}

theorem Same.subst (h : Same C m n) (a : ∀ x, Same C (s x) (t x)) :
    Same C (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact a _
  | app _ _ l r => exact .app (l a) (r a)
  | lam _ ih =>
    apply Same.lam
    apply ih
    intro x
    cases x with
    | none => exact .var _
    | some x => exact (a x).rename some
  | skip =>
    rw [sub,sub,closedSub,closedSub]
    exact .skip

theorem fillSafe (h : Safe C P m) (d : ∀ x, P x → Same C (s x) (t x)) :
    Same C (sub s m) (sub t m) := by
  induction m generalizing B with
  | var x => exact d x h
  | lam _ ih =>
    apply Same.lam
    apply ih (P := allow P) h
    intro x a
    cases x with
    | none => exact .var _
    | some x => exact (d x a).rename some
  | app _ _ l r =>
    rcases h.2 with e | a
    · rw [e,sub,sub,closedSub,closedSub]
      exact .skip
    · exact .app (l h.1 d) (r a d)

theorem applied {u : T (Option A)} (g : Guard C) (h : Same C (T.lam u ·ₗ m) n) :
    ∃ v w, n = T.lam v ·ₗ w ∧ Same C u v ∧ Same C m w := by
  generalize eq : T.lam u = z at h
  cases h with
  | skip => exact (g.notLam eq).elim
  | app l r =>
    cases eq
    cases l with
    | lam a => exact ⟨_,_,rfl,a,r⟩

theorem Same.step (h : Same C m n) (g : Guard C) (d : Par m p) :
    ∃ q, Par n q ∧ Same C p q := by
  induction d with
  | var => exact ⟨_,.refl _,h⟩
  | lam _ ih =>
    cases h with
    | lam e =>
      obtain ⟨_,a,b⟩ := ih e
      exact ⟨_,.lam a,.lam b⟩
  | app a _ l r =>
    cases h with
    | skip =>
      rw [g.lift a]
      exact ⟨_,.refl _,.skip⟩
    | app u v =>
      obtain ⟨_,i,j⟩ := l u
      obtain ⟨_,s,t⟩ := r v
      exact ⟨_,.app i s,.app j t⟩
  | root _ _ l r =>
    obtain ⟨_,_,rfl,u,v⟩ := applied g h
    obtain ⟨_,i,j⟩ := l u
    obtain ⟨_,s,t⟩ := r v
    refine ⟨_,.root i s,j.subst ?_⟩
    intro x
    cases x with
    | none => exact t
    | some => exact .var _

theorem Same.red (h : Same C m n) (g : Guard C) (d : Red m p) :
    ∃ q, Red n q ∧ Same C p q := by
  induction d generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.step g a
    obtain ⟨_,s,t⟩ := ih v
    exact ⟨_,.step u s,t⟩

end FrontierResearch.GuardedOccurrences.Exterior
