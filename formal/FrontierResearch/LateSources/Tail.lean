import FrontierResearch.InnerDelay.Paths

/-! A stage output cannot reduce to an abstraction whose body ends in the
    original open name. -/
namespace FrontierResearch.LateSources.Tail
open T Stages InnerDelay.Paths
set_option autoImplicit false

def Loose (X : Closed) : Prop := ∃ v : Body, Red X (lam (app v a))

theorem excludes (c : Data) (X : Closed) : ¬ Loose (output c X) := by
  intro h
  obtain ⟨v, r⟩ := h
  rw [output, outBody] at r
  obtain ⟨w, e, r⟩ := Shorten.binder r
  cases lam.inj e
  obtain ⟨N, U, v', t, travel, e, view, tail⟩ := stageCases r
  cases (app.inj e).2
  have noG : ¬ Red (gAt c 0) a := by
    intro h
    rcases gCases h with ⟨v, t, b, e, _⟩ | h
    · cases e
    · obtain ⟨v, t, e, _, _⟩ := nonempty h
      cases e
  have noTail : ∀ {M R N U}, Travel c 0 M R N U →
      (¬ Red R a → ¬ Red U a) := by
    intro M R N U h
    induction h with
    | refl => exact id
    | more h ih =>
        intro _
        apply ih
        intro r
        obtain ⟨v, t, e, _, _⟩ := nonempty r
        cases e
  exact noTail travel noG tail

end FrontierResearch.LateSources.Tail
