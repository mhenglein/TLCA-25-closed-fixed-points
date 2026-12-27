# private-test.lean

Historical Lean input for swarm/R3. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Spectrum
namespace FrontierResearch.R3
open T Spectrum
open Injective (box subBox boxCongr project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

theorem audit (H K A b E : Closed)
    (test : ∀ a d c f g h : Closed,
      Beta (E ·ₗ a ·ₗ d ·ₗ c ·ₗ f ·ₗ g ·ₗ h) K ↔ Beta a d ∨ Beta c f ∨ Beta g h)
    (off : ∀ c z : Closed, ¬ Beta c K → Fixed (H ·ₗ c) z → Beta z (b ·ₗ c))
    (p : Fixed (H ·ₗ K) A) (y : Fixed (H ·ₗ K) (b ·ₗ K))
    (sep : ¬ Beta A (b ·ₗ K)) :
    ∃ Q : Closed, Rows Q A (b ·ₗ K) ∧
      ∀ n : Nat, Projection.Exactly (Fixed (chain Q n ·ₗ A)) (n+1) := by
  let B := b ·ₗ K
  let lift := fun x : Closed => ren some (ren some (ren some x))
  let G : Closed := lam (lam (lam
    (lift E ·ₗ box (var (some none)) (var none) ·ₗ lift (box A A)
      ·ₗ var none ·ₗ lift B ·ₗ var none ·ₗ (lift b ·ₗ (var (some (some none)) ·ₗ var (some none) ·ₗ var none)))))
  let q := point G
  let Q : Closed := lam (lam (ren some (ren some H) ·ₗ
    (ren some (ren some q) ·ₗ var (some none) ·ₗ var none) ·ₗ var none))
  have unfoldQ (u z : Closed) : Beta (Q ·ₗ u ·ₗ z) (H ·ₗ (q ·ₗ u ·ₗ z) ·ₗ z) := by
    apply Beta.trans (Beta.app Beta.root .refl)
    simp only [sub,up,plug,BohmSeed.shift,cancel]
    apply Beta.trans Beta.root
    simp only [sub,plug,cancel]
    exact .refl
  have unfoldq (u z : Closed) : Beta (q ·ₗ u ·ₗ z)
      (E ·ₗ box u z ·ₗ box A A ·ₗ z ·ₗ B ·ₗ z ·ₗ (b ·ₗ (q ·ₗ u ·ₗ z))) := by
    apply Beta.trans (Beta.app (.app (pointFixed G).symm .refl) .refl)
    apply Beta.trans (Beta.app (.app Beta.root .refl) .refl)
    simp only [lift,sub,subBox,up,plug,BohmSeed.shift,cancel]
    apply Beta.trans (Beta.app Beta.root .refl)
    simp only [sub,subBox,up,plug,BohmSeed.shift,cancel]
    apply Beta.trans Beta.root
    simp only [sub,subBox,plug,cancel]
    exact .refl
  have all (u z : Closed) : Fixed (Q ·ₗ u) z ↔ (Beta u A ∧ Beta z A) ∨ Beta z B := by
    let c := q ·ₗ u ·ₗ z
    have key : Beta c K ↔ Beta (box u z) (box A A) ∨ Beta z B ∨ Beta z (b ·ₗ c) :=
      ⟨fun h => (test _ _ _ _ _ _).mp ((unfoldq u z).symm.trans h),
       fun h => (unfoldq u z).trans ((test _ _ _ _ _ _).mpr h)⟩
    constructor
    · intro h
      have fix : Fixed (H ·ₗ c) z := (unfoldQ u z).symm.trans h
      have k : Beta c K := by
        by_cases k : Beta c K
        · exact k
        exact key.mpr (.inr (.inr (off c z k fix)))
      rcases key.mp k with e | e | e
      · exact .inl (project e)
      · exact .inr e
      exact .inr (e.trans (.app .refl k))
    · intro h
      have k : Beta c K := key.mpr (h.imp (fun e => boxCongr e.1 e.2) Or.inl)
      apply (unfoldQ u z).trans
      rcases h with e | e
      · exact (fixedCongr (.app .refl k) e.2).mpr p
      exact (fixedCongr (.app .refl k) e).mpr y
  have rows : Rows Q A B := by
    refine ⟨⟨sep,fun z => (all A z).trans ?_⟩,fun z => (all B z).trans ?_⟩
    · exact or_congr (and_iff_right (Beta.refl)) Iff.rfl
    exact ⟨fun h => h.elim (fun e => (sep e.1.symm).elim) id,Or.inr⟩
  exact ⟨Q,rows,every rows⟩

#print axioms audit
#print axioms Spectrum.every
end FrontierResearch.R3

```
