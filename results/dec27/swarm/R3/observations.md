# Recorded observations

Historical outputs for swarm/R3. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean-1.log

````text
<stdin>:3:26: error: unexpected token '('; expected command
<stdin>:9:12: error: overloaded, errors
  9:32 failed to synthesize instance of type class
    HSMul Closed Closed ?m.5

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

  9:32 failed to synthesize instance of type class
    HSMul Closed Closed ?m.4

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
<stdin>:18:5: error: overloaded, errors
  19:40 overloaded, errors
    19:50 Ambiguous term
      var (some (some none)) • var (some none) • var none
    Possible interpretations:
      var (some (some none)) • var (some none) • var none : T (Option (Option (Option Empty)))

      var (some (some none)) • var (some none) • var none : T (Option (Option (Option Empty)))

    19:50 Ambiguous term
      var (some (some none)) • var (some none) • var none
    Possible interpretations:
      var (some (some none)) • var (some none) • var none : T (Option (Option (Option ?m.61)))

      var (some (some none)) • var (some none) • var none : T (Option ?m.65)

  19:40 overloaded, errors
    19:50 Ambiguous term
      var (some (some none)) • var (some none) • var none
    Possible interpretations:
      var (some (some none)) • var (some none) • var none : T (Option (Option (Option Empty)))

      var (some (some none)) • var (some none) • var none : T (Option (Option (Option Empty)))

    19:50 Ambiguous term
      var (some (some none)) • var (some none) • var none
    Possible interpretations:
      var (some (some none)) • var (some none) • var none : T (Option (Option (Option ?m.60)))

      var (some (some none)) • var (some none) • var none : T (Option ?m.64)
<stdin>:21:30: error: overloaded, errors
  22:5 Ambiguous term
    ren some (ren some q) • var (some none) • var none
  Possible interpretations:
    ren some (ren some q) • var (some none) • var none : T (Option (Option Empty))

    ren some (ren some q) • var (some none) • var none : T (Option ?m.70)

  22:5 Ambiguous term
    ren some (ren some q) • var (some none) • var none
  Possible interpretations:
    ren some (ren some q) • var (some none) • var none : T (Option (Option Empty))

    ren some (ren some q) • var (some none) • var none : T (Option ?m.69)
<stdin>:23:38: error: overloaded, errors
  23:42 failed to synthesize instance of type class
    HSMul Closed Closed ?m.59

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

  23:42 failed to synthesize instance of type class
    HSMul Closed Closed ?m.58

  Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
<stdin>:23:50: error: overloaded, errors
  23:55 overloaded, errors
    23:59 failed to synthesize instance of type class
      HSMul Closed Closed ?m.60

    Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

    23:59 failed to synthesize instance of type class
      HSMul Closed Closed ?m.59

    Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

  23:55 overloaded, errors
    23:59 failed to synthesize instance of type class
      HSMul Closed Closed ?m.59

    Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.

    23:59 failed to synthesize instance of type class
      HSMul Closed Closed ?m.58

    Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
<stdin>:14:69: error: unsolved goals
H K A b E : Closed
test : ∀ (a d c f g h : Closed), Beta sorry K ↔ Beta a d ∨ Beta c f ∨ Beta g h
off : ∀ (c z : Closed), ¬Beta c K → Fixed (H • c) z → Beta z (b • c)
p : Fixed (H • K) A
y : Fixed (H • K) (b • K)
sep : ¬Beta A (b • K)
B : T Empty := b • K
lift : Closed → T (Option (Option (Option Empty))) := fun x => ren some (ren some (ren some x))
G : Closed := sorry.lam.lam.lam
q : T Empty := point G
Q : Closed := sorry.lam.lam
⊢ ∃ Q, Rows Q A (b • K) ∧ ∀ (n : Nat), Projection.Exactly (Fixed (chain Q n • A)) (n + 1)
'FrontierResearch.R3.audit' depends on axioms: [sorryAx]
'FrontierResearch.Spectrum.every' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## lean.log

````text
'FrontierResearch.R3.audit' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.Spectrum.every' depends on axioms: [propext, Quot.sound]
````
