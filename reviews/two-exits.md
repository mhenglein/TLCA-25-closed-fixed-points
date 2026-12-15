# Review of the cyclic test

15 December 2026 · [Argument](../notes/two-exits.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753567971) · Local base `525e68a1aec2f6258e2fe3b7e7124cecdae9baed`

**Independent checks.** The first attack tried to implement a two-exit search in a single parameterized term. An independent reading supplied the Ω obstruction in §1. Another tried to decide the exits by visit matrices. Copying can spoil the rank hypothesis, and the word simulation in [Delayed openings](../notes/delayed-openings.md#4-a-stopping-problem-on-abstract-words) has no proved implementation by λ terms. Neither attempt yielded an unconditional selector or impossibility proof. The argument uses parity of the ordinary final exponent even when the proof makes a cyclic assumption.

A separate review confirmed the finite batch search, the open identity for the first projection without tuple η, and the use of H after a compensating rotation for a tail. A final reading checked the substitutions both ways, the halting time cutoff for symbols and the vector model. The tuples determine a computable system of residues for the chosen infinite T. They do not force one natural number for all moduli. Section 3 assumes undecidability on the open commuting promise. Section 1 has no such premise.

**Lean question.** Does the two-slot rotation return after two steps precisely on pairs of original fixed points, and does a program commuting on closed inputs preserve this promise? Tested with Lean 4.33.1, one thread, `lake env lean --stdin` from `formal/`, importing [Injective](../formal/FrontierResearch/Injective.lean). In namespace FrontierResearch.RotationTest use

    def g (F : Closed) : Closed :=
      lam (box (snd (var none)) (ren some F ·ₗ fst (var none)))

After computing g on an arbitrary closed term twice by substitution and the two box projections, the checked results were

    iffSq :
      Beta (g F ·ₗ (g F ·ₗ X)) X ↔
        Beta X (box (fst X) (snd X)) ∧ Fixed F (fst X) ∧ Fixed F (snd X)
    promise (x : Fixed F X) (y : Fixed F Y)
      (c : ∀ t : Closed, Beta (V ·ₗ (g F ·ₗ t)) (g F ·ₗ (V ·ₗ t))) :
      Fixed F (fst (V ·ₗ box X Y)) ∧ Fixed F (snd (V ·ₗ box X Y))

The two axiom checks reported propext and Quot.sound. The proof of promise uses the input pair's return after two steps and two instances of c. The hypothesis here is only on closed terms and follows in particular by specializing (1). General arity, alignment, computability and the example on names are ordinary arguments. No library edit.

**Bounded checks.** Run `python3.12 -B experiments/two-exits/trace.py` using Python 3.12.4. [Script](../experiments/two-exits/trace.py) SHA-256 `addfa5d1c1930e0a4a934d7e5481c6e0fc8cfa55396cac4005f092b79a861663`, [fixture](../results/two-exits/trace.json) `e4cbfd85322106e8ee2ad5e515f8f8a1de952ce7277f6394f7bb3353be173ad4`, [probe](../experiments/regular-separation/probe.py) `d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b`, [control](../experiments/fixed-descent/control.py) `1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f`.

Named and de Bruijn substitution checked all 36 projected one-step shifts through arity eight with free inputs. The finite test ran all functions on sets of size one through three with all tuples of lengths one through seven. Of 89556 inputs, 5162 returned after one revolution, matching the exact coordinate count. Testing all paired moduli one through nine gave 2025 compatibility checks. Simulated delays one through fifty, moduli one through twenty and predecessor depths through the lesser of fifty and the factorial gave 47660 checks. These are deterministic controls with no inference about unbounded termination.
