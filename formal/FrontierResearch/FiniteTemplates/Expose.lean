import FrontierResearch.FiniteTemplates.Mask

/-! Keep the specified endpoint when a safe open expression reaches
    the guard after specialization. -/
namespace FrontierResearch.FiniteTemplates.Expose
open T WeakHead Bohm BohmSeed Recurrence Address Guard
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

def Pending (s : α → Closed) (m : T α) :=
  ∀ U V, m = U ·ₗ V → ∃ z, Red (sub s U) (lam z)

theorem pending {s : α → Closed} (h : Path m n) (g : Pending s n) : Pending s m := by
  induction h with
  | refl => exact g
  | step d _ ih =>
    intro U V e
    cases e
    cases d with
    | root => exact ⟨_,.refl⟩
    | left d =>
      obtain ⟨z,t⟩ := ih g _ _ rfl
      exact ⟨z,.step (Canonical.headSub d _).par t⟩

theorem through {s : α → Closed} (h : Path m n) (g : Pending s n)
    (e : Red (sub s m) (guard i ·ₗ R)) : Red (sub s n) (guard i ·ₗ R) := by
  induction h with
  | refl => exact e
  | step d u ih =>
    rcases Shorten.expose (Canonical.headSub d _) e with a|a
    · have k := pending (.step d u) g
      cases d with
      | root =>
        cases a with | app b _ => cases b
      | left =>
        obtain ⟨_,t⟩ := k _ _ rfl
        cases a with
        | app b _ => exact (ClosedChoices.Orbit.active t b.red (inert _)).elim
    · exact ih g a

theorem root {b : Stages.Body} (h : Red (lam b ·ₗ X) (guard i ·ₗ R)) :
    Red (sub (plug X) b) (guard i ·ₗ R) := by
  rcases Shorten.expose .root h with a|a
  · cases a with | app b _ => cases b
  · exact a

theorem same {p : Guard.Body} {u : Stages.Body}
    (s : Safe i p)
    (h : Red (sub (args (lam (guard i ·ₗ u)) (guard i ·ₗ X) (guard i ·ₗ Y)) p)
      (guard i ·ₗ R)) :
    Red (guard i ·ₗ X) (guard i ·ₗ R) ∨
    ∃ q, Safe i q ∧ Red (sub (plug (sub (args (lam (guard i ·ₗ u))
      (guard i ·ₗ X) (guard i ·ₗ Y)) q)) (guard i ·ₗ u)) (guard i ·ₗ R) := by
  rcases Mask.project s h with e|⟨q,e,v⟩
  · exact .inl (through e (by intro _ _ d; cases d) h)
  · refine .inr ⟨q,v,root (through e ?_ h)⟩
    intro U V l
    cases l
    exact ⟨_,.refl⟩

end FrontierResearch.FiniteTemplates.Expose
