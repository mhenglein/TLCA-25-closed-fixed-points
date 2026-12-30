# Recorded observations

Historical outputs for swarm/X2. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean.log

````text
'FrontierResearch.X2.filterIff' depends on axioms: [propext, Classical.choice, Quot.sound]
FrontierResearch.Spectrum.stepIff (Q H A X : Closed) :
  Fixed (step Q H ·ₗ A) X ↔ ∃ x t, Beta X (Injective.box x t) ∧ Fixed (Q ·ₗ A) x ∧ Fixed (H ·ₗ x) t
FrontierResearch.Spectrum.every {A B Q : Closed} (r : Rows Q A B) (n : Nat) :
  Projection.Exactly (Fixed (chain Q n ·ₗ A)) (n + 1)
````
