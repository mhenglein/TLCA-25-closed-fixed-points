import FrontierResearch.RestrictedFeedback.Column
import FrontierResearch.AxisWeight.Test

/-! Combine both slot tests. One can exchange the two anchors by
    solving the two opposite equations, but there is no diagonal. -/
namespace FrontierResearch.RestrictedFeedback.Test
open T Slots LiteralReturn SuffixReturn.Rules AnchorRows.Pins AnchorRows.Feedback
open Column
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Stages.Data} {p q x y : Pair} {D H K : Closed}

def bothSlots (H K : Closed) : Closed :=
  let t : T (Option (Option (Option Empty))) := enc (var (some none)) (var none)
  let r : T (Option (Option (Option Empty))) := var (some (some none))
  let lift := fun m : Closed => ren some (ren some (ren some m))
  lam (lam (lam (enc (lift H ·ₗ t ·ₗ r)
    (lift K ·ₗ (lift L ·ₗ t) ·ₗ (lift L ·ₗ r)))))

theorem applyBoth (c : Stages.Data) (H K : Closed) (x y : Pair) :
    Beta (bothSlots H K ·ₗ Z c y ·ₗ lab c x ·ₗ lab c x.swap)
      (enc (H ·ₗ Z c x ·ₗ Z c y) (K ·ₗ Z c x.swap ·ₗ Z c y.swap)) := by
  apply Beta.trans (.app (.app .root .refl) .refl)
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,encSub,BohmSeed.shift,up,plug,cancel]
  exact encCongr .refl (.app (.app .refl (swap _ _)) (swap _ _))

def Pass (c : Stages.Data) (D : Closed) (x y : Pair) := target c (D ·ₗ Z c y) x

def Exchange (c : Stages.Data) (p q : Pair) (D : Closed) :=
  Pass c D p q ∧ Pass c D q p ∧
  (∀ x, Pass c D x p → Beta (Z c x) (Z c q)) ∧
  (∀ x, Pass c D x q → Beta (Z c x) (Z c p)) ∧
  (∀ x, Pass c D x x → Beta (Z c p) (Z c q))

theorem columns (a : Fits c p q H) (b : Fits c p.swap q.swap K) :
    Exchange c p q (bothSlots H K) := by
  have read (x y : Pair) (e : Pass c (bothSlots H K) x y) :=
    recover ((applyBoth c H K x y).symm.trans e)
  refine ⟨(applyBoth _ _ _ _ _).trans (encCongr a.1 b.1),
    (applyBoth _ _ _ _ _).trans (encCongr a.2.1 b.2.1),?_,?_,?_⟩
  · intro x e
    obtain ⟨l,r⟩ := read x p e
    exact encCongr ((a.2.2 x p l).1 .refl) ((b.2.2 x.swap p.swap r).1 .refl)
  · intro x e
    obtain ⟨l,r⟩ := read x q e
    exact encCongr ((a.2.2 x q l).2.1 .refl) ((b.2.2 x.swap q.swap r).2.1 .refl)
  · intro x e
    obtain ⟨l,r⟩ := read x x e
    exact encCongr ((a.2.2 x x l).2.2 .refl) ((b.2.2 x.swap x.swap r).2.2 .refl)

theorem existsExchange (a : Covers c) (p q : Pair) : ∃ D, Exchange c p q D := by
  obtain ⟨_,h⟩ := column a p q
  obtain ⟨_,k⟩ := column a p.swap q.swap
  exact ⟨_,columns h k⟩

end FrontierResearch.RestrictedFeedback.Test
