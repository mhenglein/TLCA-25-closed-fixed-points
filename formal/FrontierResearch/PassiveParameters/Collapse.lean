import FrontierResearch.PassiveParameters.Project
import FrontierResearch.Generator

namespace FrontierResearch.PassiveParameters.Collapse
open T Relevant Bohm OpenLabels.Wait Frames Preserve Project
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {S R : Closed → Prop} {X Y U V F G : Closed}
variable {m n : T A} {b c : Prop}

/-- Any unmarked presentation suffices. The presentation may also depend on X. -/
def Plain (S : Closed → Prop) (G : Closed) : Prop :=
  ∀ X, ∃ b, Frame S X G b

def run (G U : Closed) := seed G ·ₗ seed G ·ₗ U

theorem fixed (G U : Closed) : Fixed G (run G U) := by
  unfold Fixed run
  apply Beta.symm
  apply Beta.trans (.app Beta.root .refl)
  rw [sub]
  apply Beta.trans Beta.root
  have shift : sub (up (plug (seed G))) (ren some (ren some G)) = ren some G := by
    rw [subRen]
    exact (renSub (ren some G) (plug (seed G)) some).symm.trans (by rw [cancel])
  simp only [sub,shift,up,plug,cancel]
  exact .refl

theorem framed (p : Plain S G) (X : Closed) :
    ∃ d, Frame S X (run G (tag X)) d ∧ d := by
  obtain ⟨_,g⟩ := p X
  have h : ∃ d, Frame S X (seed G) d :=
    ⟨_,.bind (.inr (.inl (.inl rfl))) (.bind (.inr (.inr rfl))
      (.ap (rename (rename g some) some) (.ap (.ap (.leaf _) (.leaf _)) (.leaf _))))⟩
  obtain ⟨_,a⟩ := h
  exact ⟨_,.ap (.ap a a) (.ink .refl),.inr trivial⟩

theorem collision (s : Pool S) (p : Plain S G) (ne : ¬ Beta X Y)
    (h : Beta (run G (tag X)) (run G (tag Y))) : Seen S X := by
  obtain ⟨_,a,u⟩ := framed p X
  obtain ⟨_,d,v⟩ := framed p Y
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨_,f,i⟩ := follow s l a u
  obtain ⟨_,g,_⟩ := follow s r d v
  exact project s.zero s.zero ne f i g rfl

theorem other (X : Closed) : ∃ Y, ¬ Beta X Y := by
  by_cases h : Beta X (witness 0)
  · exact ⟨witness 1,fun k => Nat.zero_ne_one (witnessDistinct 0 1 (h.symm.trans k))⟩
  · exact ⟨_,h⟩

theorem covered (s : Pool S) (p : Plain S G) (e : Beta F G)
    (fin : ¬ Infinite F) (X : Closed) : Seen S X := by
  obtain ⟨z,k⟩ := Flexible.finite fin
  have a (U : Closed) : Fixed F (run G U) :=
    (Beta.app e .refl).trans (fixed G U)
  have h (U : Closed) : Beta (run G z) (run G U) :=
    k (seed G ·ₗ seed G) U (a z) (a U)
  obtain ⟨Y,t⟩ := other X
  exact collision s p t ((h _).symm.trans (h _))

theorem infinite (s : Pool S) (p : Plain S G) (e : Beta F G) (miss : ¬ Seen S X) :
    Infinite F :=
  Classical.byContradiction fun fin => miss (covered s p e fin X)

end FrontierResearch.PassiveParameters.Collapse
