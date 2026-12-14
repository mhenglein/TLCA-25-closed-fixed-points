import FrontierResearch.UniformViews.Spine

/-! If one filling reaches an abstraction and another cannot, a variable heads an open reduct. -/
namespace FrontierResearch.UniformViews.Expose
open T Factor BohmView BohmSeed Bohm Probes VisibleRecursion Dilation Spine
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m p q : T A} {x y : A} {k j n : Nat}
variable {F S H X Y Z : Closed}

def Exposes (m : T A) (x : A) (k : Nat) :=
  ∃ p, Red m p ∧ Stack (var x) k p

theorem pull {s : A → T B} {u : T B} (h : WeakHead.Head (sub s m) u) :
    (∃ x k, Stack (var x) k m) ∨ ∃ p, WeakHead.Head m p ∧ sub s p = u := by
  induction m generalizing u with
  | var x => exact .inl ⟨x,0,.nil⟩
  | lam => cases h
  | app l r ih _ =>
    rw [sub] at h
    generalize e : sub s l = v at h
    cases h with
    | root =>
      cases l with
      | var x => exact .inl ⟨x,1,.push .nil⟩
      | app => cases e
      | lam =>
        rw [sub] at e
        cases e
        exact .inr ⟨_,.root,contractSub _ _ _⟩
    | left a =>
      rw [← e] at a
      rcases ih a with ⟨x,k,d⟩ | ⟨p,g,rfl⟩
      · exact .inl ⟨x,k+1,.push d⟩
      · exact .inr ⟨_,.left g,rfl⟩

theorem projection {s : A → T B} {u : T B} (h : WeakHead.Path (sub s m) u)
    (d : ∃ b, u = lam b) : (∃ x k, Exposes m x k) ∨ ∃ b, Red m (lam b) := by
  generalize e : sub s m = v at h
  induction h generalizing m with
  | refl =>
    obtain ⟨_,rfl⟩ := d
    cases m with
    | var x => exact .inl ⟨x,0,_,.refl,.nil⟩
    | app => cases e
    | lam => exact .inr ⟨_,.refl⟩
  | step a _ ih =>
    rw [← e] at a
    rcases pull a with ⟨x,k,t⟩ | ⟨p,g,r⟩
    · exact .inl ⟨x,k,_,.refl,t⟩
    rcases ih d r with ⟨x,k,_,l,w⟩ | ⟨_,l⟩
    · exact .inl ⟨x,k,_,.step g.par l,w⟩
    exact .inr ⟨_,.step g.par l⟩

theorem varied {s t : A → Closed} (a : Shows (sub s m)) (b : ¬ Shows (sub t m)) :
    ∃ x k, Exposes m x k := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,e,d⟩ := WeakHead.factor h
  cases d
  rcases projection e ⟨_,rfl⟩ with g | ⟨_,g⟩
  · exact g
  exact (b ⟨_,subRed t g⟩).elim

theorem call (a : Exposes m x k) (s : A → Closed) (e : s x = pad X k) :
    Beta (sub s m) X := by
  obtain ⟨_,r,g⟩ := a
  have u := g.instantiate s
  rw [sub,e] at u
  exact (subRed _ r).sound.trans u.drop

theorem count (a : Exposes m x k) (s : A → Closed) (e : s x = pad omegaTerm j) :
    Shows (sub s m) ↔ k < j := by
  obtain ⟨_,r,g⟩ := a
  have u := g.instantiate s
  rw [sub,e] at u
  exact (Spine.beta (subRed _ r).sound).trans (meter u)


end FrontierResearch.UniformViews.Expose
