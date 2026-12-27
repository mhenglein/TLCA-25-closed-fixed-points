# Recorded observations

Historical outputs for swarm/R2. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean.log

````text
'FrontierResearch.R2.transfer' depends on axioms: [propext, Quot.sound]
'FrontierResearch.R2.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
FrontierResearch.Canonical.collapse :
  ∃ C Y₀ u,
    Choices.Fpc Y₀ ∧
      Fixed C (Y₀ ·ₗ C) ∧
        (∀ (Y : Closed), Choices.Fpc Y → Beta (Y ·ₗ C) (Y₀ ·ₗ C)) ∧
          (∀ (i : Nat), Fixed C (u i)) ∧
            (∀ (i j : Nat), Beta (u i) (u j) → i = j) ∧ ∀ (i : Nat) (Y : Closed), Choices.Fpc Y → ¬Beta (u i) (Y ·ₗ C)
'FrontierResearch.Canonical.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## notation-failure.log

````text
<stdin>:13:43: error: overloaded, errors
  13:47 failed to synthesize instance of type class
    HSMul (T Empty) (T Empty) ?m.8

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

  13:47 failed to synthesize instance of type class
    HSMul (T Empty) (T Empty) ?m.7

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
<stdin>:15:26: error: Ambiguous term
  X i • c
Possible interpretations:
  X i • c : T Empty

  X i • c : T ?m.12
<stdin>:15:36: error: Ambiguous term
  X j • c
Possible interpretations:
  X j • c : T Empty

  X j • c : T ?m.12
<stdin>:16:19: error: overloaded, errors
  16:29 Unknown identifier `r`

  16:29 Unknown identifier `r`
<stdin>:18:53: error(lean.unknownIdentifier): Unknown identifier `r`
<stdin>:20:20: error(lean.unknownIdentifier): Unknown identifier `r`
<stdin>:20:64: error(lean.unknownIdentifier): Unknown identifier `r`
<stdin>:20:83: error(lean.unknownIdentifier): Unknown identifier `r`
<stdin>:22:40: error: overloaded, errors
  22:44 failed to synthesize instance of type class
    HSMul (T Empty) (T Empty) ?m.8

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

  22:44 failed to synthesize instance of type class
    HSMul (T Empty) (T Empty) ?m.7

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
<stdin>:24:23: error: Ambiguous term
  r • z
Possible interpretations:
  r • z : T Empty

  r • z : T ?m.13
<stdin>:45:14: error(lean.unknownIdentifier): Unknown constant `transfer`
'FrontierResearch.R2.cover' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
FrontierResearch.Canonical.collapse :
  ∃ C Y₀ u,
    Choices.Fpc Y₀ ∧
      Fixed C (Y₀ • C) ∧
        (∀ (Y : Closed), Choices.Fpc Y → Beta (Y • C) (Y₀ • C)) ∧
          (∀ (i : Nat), Fixed C (u i)) ∧
            (∀ (i j : Nat), Beta (u i) (u j) → i = j) ∧ ∀ (i : Nat) (Y : Closed), Choices.Fpc Y → ¬Beta (u i) (Y • C)
'FrontierResearch.Canonical.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
````
