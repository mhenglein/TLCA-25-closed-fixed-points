import FrontierResearch.FixedTraces.Variation

/-! Necessary list membership under the failure of infinitude.
    `Infinite` supplies a sequence of pairwise inequivalent closed fixed
    points. The classifier here has literal Stages.Data parameters. -/
namespace FrontierResearch.FixedTraces.Result
open T Stages Choices Demand Family Bridge
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Data} {Y X : Closed} {p q : Body}

/-- A single second implementation works simultaneously for all the open
    tests and all the unlisted fixed classes. -/
theorem separateAll (fin : ¬ Infinite (classifier c)) :
    ∃ d : Shorten.Template, Traces c d ∧
      ∀ (x : Closed), Fixed (classifier c) x → ¬ Stages.Listed c x →
        ∀ u v : Body, Live u → Live v →
          Beta (Ans (lam (body c)) u) x → Beta (Ans (lam d) v) x → False := by
  obtain ⟨k,b,h⟩ := pick fin
  have t := Variation.traces h
  exact ⟨_,t,fun _ f off _ _ a b => avoid f off (actual t) (Bridge.split h f off) a b⟩

theorem necessary (fin : ¬ Infinite (classifier c))
    (l : Live (call Y)) (p : Chooses (classifier c) Y) :
    Stages.Listed c (Y ·ₗ classifier c) := by
  obtain ⟨k,b,h⟩ := pick fin
  exact force fin (Variation.traces h) (fun _ => Bridge.split h) l p

/-- Quantification here is over closed operators only. -/
theorem pointwise (fin : ¬ Infinite (classifier c))
    (h : ∀ F : Closed, Fixed F (Y ·ₗ F)) : Stages.Listed c (Y ·ₗ classifier c) :=
  necessary fin (ok (ClosedChoices.Peel.ofFixed h)) (fun _ _ => h _)

theorem infinite (h : ∀ F : Closed, Fixed F (Y ·ₗ F))
    (off : ¬ Stages.Listed c (Y ·ₗ classifier c)) : Infinite (classifier c) :=
  Classical.byContradiction fun fin => off (pointwise fin h)

theorem ofOpen (h : Beta p (fresh ·ₗ p))
    (off : ¬ Stages.Listed c (sub (plug (classifier c)) p)) : Infinite (classifier c) := by
  apply infinite (Y := lam p)
  · intro F
    have t := inst (plug F) h
    rw [sub] at t
    exact Listed.transfer t.symm Beta.root.symm
  · rintro ⟨k,e⟩
    exact off ⟨k,e.imp (fun a => Beta.root.symm.trans a) (fun a => Beta.root.symm.trans a)⟩

end FrontierResearch.FixedTraces.Result
