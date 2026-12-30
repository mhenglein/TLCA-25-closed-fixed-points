# Recorded observations

Historical outputs for coordinator/power-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lift.log

````text
theorem powerReviewReplay : ∀ {A B : Type} (m : T A) (merge : A → B) {j : T B},
  Red (ren merge m) j → ∃ k, Red m k ∧ j = ren merge k ∧ ∀ {C : Type} (fill : A → T C), Red (sub fill m) (sub fill k) :=
fun {A B} m merge {j} h =>
  Exists.casesOn (Recurrence.unrename m h) fun k h =>
    And.casesOn h fun d eq =>
      Exists.intro k ⟨d, ⟨eq, fun {C} fill => Red.map (fun {a b} p => Par.subst p fun a => Par.refl (fill a)) d⟩⟩
'powerReviewReplay' depends on axioms: [propext, Quot.sound]
````
