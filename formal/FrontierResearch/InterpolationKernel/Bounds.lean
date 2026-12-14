import FrontierResearch.InterpolationKernel.Compose

/-! Agreement infinitely often at an ordinary copied input gives a strictly
earlier name for that input than the proposed realizing program. -/
namespace FrontierResearch.InterpolationKernel.Bounds
open T Projection Slots Gate FiniteInterpolation Thin Trial Sequence Compose Read Print Matrix Diagonal
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open DeedBox.Missed (post applyPost)
open ZeroReturn.Sequence (prog)
open FiniteInterpolation.Main (Represents)
variable {m : Stages.Data}

def Limited (q : Nat → Closed) := ∀ i x,
    Often (fun j => Beta (after (q j) ·ₗ put x) (prog i ·ₗ put x)) →
    ∃ k < i, Beta (prog k) (put x)

theorem fixedAnswer (w : Prints m) (a : Runs C q) (p : Earliest (put x) k)
    {f : Nat → Nat} (h : ∀ i, i ≤ f i) :
    Late fun i => Beta (after (mix q (current m C) f i) ·ₗ put x)
      (result m (encode C) (put x) k) := by
  let u := tag m (put x) (grid (answer m (encode C)) k)
  obtain ⟨b,d⟩ := fixes a (onRange C u ident)
  obtain ⟨l,t⟩ := onCopy w C p
  refine ⟨b+l,fun i e => (afterApply _ _).trans ?_⟩
  have j : Beta (mix q (current m C) f i ·ₗ put x) (out C u ident) :=
    (applyPost _ _ _).trans ((Beta.app .refl (t i (by omega))).trans
      (d (f i) (by have := h i; omega)))
  exact exchange j

theorem limited (r : SwapLabels.Realizes n C) (w : Prints m) (a : Runs C q)
    {f : Nat → Nat} (h : ∀ i, i ≤ f i) : Limited (mix q (current m C) f) := by
  intro i x often
  obtain ⟨k,p⟩ := existsEarliest (put x)
  refine ⟨k,?_,p.1⟩
  obtain ⟨b,g⟩ := fixedAnswer w a p h
  obtain ⟨j,d,e⟩ := often b
  exact Nat.lt_of_not_ge fun v => rejects m (encode C) w (embeds r) p v (e.symm.trans (g j d))

theorem fresh (X : Closed) : Late (fun k => ¬ Beta X (put (witness k))) := by
  by_cases a : ∃ j, Beta X (put (witness j))
  · obtain ⟨j,h⟩ := a
    refine ⟨j+1,fun i b e => ?_⟩
    have := witnessDistinct _ _ (faithful (h.symm.trans e))
    omega
  exact ⟨0,fun j _ w => a ⟨j,w⟩⟩

theorem noSingle (s : Limited q) (H : Closed) : ¬ Represents q H := by
  intro h
  obtain ⟨i,a⟩ := listed H
  obtain ⟨j,b⟩ := finite (T := fun k j => ¬ Beta (prog k) (put (witness j)))
    (List.range i) (fun k _ => fresh _)
  have g : Often fun k => Beta (after (q k) ·ₗ put (witness j)) (prog i ·ₗ put (witness j)) := by
    intro n
    obtain ⟨k,c,d⟩ := h (put (witness j)) n
    exact ⟨_,c,d.trans (.app a.symm .refl)⟩
  obtain ⟨k,t,v⟩ := s i (witness j) g
  exact b j (Nat.le_refl _) k (List.mem_range.mpr t) v

end FrontierResearch.InterpolationKernel.Bounds
