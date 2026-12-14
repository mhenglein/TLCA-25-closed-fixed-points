import FrontierResearch.GuardedOccurrences.Separation
import FrontierResearch.OpenLabels.Parts

/-! Agreement transports the avoidance condition. A seed has two normal
    halves and cannot itself hide a guarded argument. -/
namespace FrontierResearch.GuardedOccurrences.Change
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic Cut Exterior Separation
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

theorem normalEq (g : Guard C) (d : Same C m n) (q : normal m = true) : m = n := by
  induction d with
  | var => rfl
  | lam _ ih => exact congrArg lam (ih q)
  | app _ _ l r =>
    simp only [normal,Bool.and_eq_true] at q
    rw [l q.1.2,r q.2]
  | skip =>
    simp only [normal,closedIn,normalRen,Bool.and_eq_true] at q
    have a := OpenLabels.Parts.closedHead q.1.2
    obtain ⟨_,_,rfl⟩ := g.app
    cases a

theorem seedEq (g : Guard C) (d : Same C (seed e i) n) : n = seed e i := by
  generalize eq : seed e i = t at d
  cases d with
  | var | lam => cases eq
  | app l r =>
    cases eq
    rw [← normalEq g l (halfNormal _ _),← normalEq g r (halfNormal _ _)]
  | skip => exact (g.notLam (app.inj eq).1).elim

theorem carryClear (g : Guard C) (d : Same C m n) (a : Clear C e i m) : Clear C e i n := by
  induction d with
  | var => trivial
  | lam _ ih => exact ih a
  | app s t l r =>
    refine ⟨?_,l a.2.1,?_⟩
    · intro u
      have q := (Same.app s t).symm
      rw [u] at q
      exact a.1 (seedEq g q)
    · rcases a.2.2 with h | h
      · rw [h] at s
        exact .inl (unique s)
      · exact .inr (r h)
  | skip => exact ⟨fun h => g.notLam (app.inj h).1.symm,a.2.1,.inl rfl⟩

theorem avoidAgree (g : Guard C) (d : Agree C X Y) (a : Avoid C e i X) :
    Avoid C e i Y := by
  intro Z p
  obtain ⟨_,_,l,r,h⟩ := d
  obtain ⟨_,u,v⟩ := p.confluent r
  obtain ⟨_,s,t⟩ := h.symm.red g v
  obtain ⟨_,w,f⟩ := a _ (l.trans s)
  obtain ⟨_,j,k⟩ := t.symm.red g w
  exact ⟨_,u.trans j,carryClear g k f⟩

end FrontierResearch.GuardedOccurrences.Change
