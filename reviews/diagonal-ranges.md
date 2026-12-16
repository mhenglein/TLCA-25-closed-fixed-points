# Checks for the diagonal range argument

16 December 2026 · [Note](../notes/diagonal-ranges.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757849422) · local base `cdd58a2b36acf84c95261f67108b6c886ccdf0c8`

## Independent readings and repairs

* The first idea was to build V_X using syntax unavailable to a closed context on X. The reversal of the two searches in §1 shows that this freedom alone does not improve A112 when the alternate fixed outputs must be recognizable. One reading proposed using disjoint first hits of certified labels. A c.e. list merely **containing** both alternatives at every input is insufficient, as the constant list of both shows.
* A second approach was to force many semantic escapes at each X. An independent construction with a finite budget of links per size was simplified to a fixed list of program outputs per numeral. The original product lift used a constant first coordinate, so only one anchor could be hit. The F(L X) version hits every fixed input. Two readings checked the index order, padding, promises and both oracle reductions. The finite exceptional set is a set of classes. It can have infinitely many spellings.
* The [first pairs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757960798) were separated by work between permanent pushes. The proof uses the same number of pushes at matched permanent positions and bounded factors over a finite conversion, as in [recurring visits](../notes/recurring-visits.md#1-measuring-a-run). At stage j the update u ↦ λs.uᵐ s takes m copies of the previous pass plus bounded administration and a lookup per forwarded argument. Starting with I this costs Θ(mʲ). Only the stronger same-trace version is needed in the note.
* One reader checked the simulation at visited sites and the extension through descents, and pointed out the separate failure for H Ω when a pending operand itself can be examined. Another supplied the initial grammar for differing arities and checked the permutation proof with arbitrary U. I corrected a separate injection argument before final review. Contracting just the first head step of E E t leaves the tag pending with a binder on the left. It need not leave a literal pair of halves at that location. Exact weak-head factorization now distinguishes that stop from the first exposure by the existence of a binder reduct. No change to the permutation proof.
* Final readings of §§1 and 4 and of §§2–3 found no remaining defect. The question in §5 now specifies every observer. No classification of all solutions of G in §3 is claimed. Its full **cardinality** is settled by injection and countability of syntax.

## Targeted Lean check

Can matching reductions at one comparison at a time be upgraded to a common pruning of actual reducts for an arbitrary finite list? I tested the following over the project's [reduction and confluence](../formal/FrontierResearch.lean#L231) with `lake env lean --stdin` in `formal/`, Lean 4.33.1, single thread. Here p is any function on terms.

    Agree x y := ∃ v w, Red x v ∧ Red y w ∧ p v = p w
    move       : ∀ x y z, p x = p y → Red x z → ∃ w, Red y w ∧ p w = p z
    result     : (∀ y ∈ ys, Agree x y) →
                 ∃ z, Red x z ∧ ∀ y ∈ ys, ∃ w, Red y w ∧ p w = p z

PASS by list induction using Red.confluent followed by move on the old and new comparisons. Read back the type, including the hypothesis move. `#print axioms` reported propext and Quot.sound. This checks the finite-list implication only. In particular the concrete pruning, simulation, hidden demand application, waiting programs and computability claims use ordinary arguments.

## Deterministic replay

From the repository root with Python 3.12.4 run

    python3.12 experiments/diagonal-ranges/trace.py | cmp - results/diagonal-ranges/trace.json

[Script](../experiments/diagonal-ranges/trace.py) · [Results](../results/diagonal-ranges/trace.json). No packages or random input. The [replay](../experiments/regular-separation/probe.py) calls two substitutions from [fixed descent](../experiments/fixed-descent/control.py), de Bruijn and fresh names. Each contraction is compared, including contractions under binders. U = Ω. At arities zero through five, 154 permutations gave 1,592 checked unfolding steps. At arities up to three the script also tried all contractions through depth five, merging identical syntax, for 1,238 additional steps. It compared 320 unshared visits for each starting spelling at its arity and checked the finite visited positions in 491 states against removal of the Ω fields. A finite trace alone cannot certify permanent nonvisitation.

SHA-256 in the order script, results, replay and fixed descent

    87ac3d9fb814d1cae9c5b8c81f986483c9f74479fc9d35c706eb3a51b453063c
    d110da158ecf3c2c77339e24ee7782b25d9b4e410e2b9845bbbf7d1c8c0b86d5
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
