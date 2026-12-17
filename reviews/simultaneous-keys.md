# Review of simultaneous keys

17 December 2026 · [Proof](../notes/simultaneous-keys.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7807063603) · [Programs](../experiments/simultaneous-keys/trace.py) · [Results](../results/simultaneous-keys/check.json)

**Status.** The universal injection is an ordinary proof for the projected list criterion. The concrete counterexample has a singleton default row and infinitely many other fixed classes. No exhaustiveness statement about the original unrestricted printer of [Key feedback](../notes/key-feedback.md) follows. TLCA 25 stays open.

## Why these hypotheses

* A direct stream D D n x, with D = λd i y.⟨g i y,d d (s i) y⟩, already retains the input even with constant g. For a join of two streams at arbitrary indices, an application endpoint retains the final argument by head factorization. A binder endpoint gives a strictly smaller join of the two tails by pair cancellation. Induct on the size of the common reduct. Thus the default at Ω cannot even be reached by a pair in this variant. Opening an arbitrary sequence of fields alone is a weak test. An independent attempt proposed using a separate initial classifier, and §4 retains real default equality.
* The [earlier growth calculation](../notes/growing-inputs.md#2-size-and-cancellation) uses one list in each field and compares minimum sizes against changing indices. That argument alone gives no contradiction between **two** simultaneously growing inputs. Here the bounds in (1) are uniform over the entire sequence on the charged side, even when the operator copies the inputs. An independent check of §1 strengthened the original equal-index estimate by allowing arbitrary i. Inert substitution works at each complete development since the inserted term cannot become a binder. It matters that the side branch is bounded too.
* The projection premise applies on all closed pairs, including those off the fixed promise. An early formulation assumed retention. The unbounded inert-input test removes it. An independent check caught the two-round allowance. Reaching a reduct of Xᵢ at a slot need not expose the binder there. The rectangle gives that binder within two extra rounds, and only then can the print test be applied. Advancing the print to its literal pair is free for the original comparison, so there is no accumulated allowance.
* Independent review of the completed list arguments checked the deterministic pair projection, literal recovery under the dispatcher, singleton row, and the free letter in §4. The test requires the indicated literal default keys in §2. A general proof of equality to a default gives no bound on the price of reaching that spelling. The price evidence is stronger than knowing just the kernels at the designated coordinates.

## Reproduction

From the repository root run

    python3.12 experiments/simultaneous-keys/trace.py | diff - results/simultaneous-keys/check.json
    cd formal
    python3.12 ../experiments/simultaneous-keys/trace.py --stdin | lake env lean --stdin

The Python search used all simultaneous successor choices from [Open transport](../experiments/open-transport/trace.py). It checked 72 guards, with Church index 0 through 3, lengths 1 through 9 and two sample results, expanding 1,602 states summed across raw and dummy searches. The other control used identity, single-field retention, doubling and an Ω application. It checked 432 development comparisons, at six initial sizes and budgets 0 through 5, and 1,296 chain tests over I, K and Ω. Computing the developed old operand once per case gave the same output as recomputing it during traversal. These are finite controls. They do not simulate the whole self-referential classifier.

The Lean stdin theorem `slack` takes a path from a print to a common endpoint and a reduction there from an input that can expose a binder in two rounds. It proves the stated binder allowance in the repository's β relation. The theorem `spread` checks the induction on hits and aligned pairs given the two propagation rules and eventual exclusions, including the different indices at the two kinds of next step. Both reported only propext and Quot.sound. The arguments supplying those propagation hypotheses are ordinary proofs.

**Resumption.** A candidate accepting all unwanted fixed inputs needs an affordable print escaping the default condition of §2 at every proposed choice of observation for some common h. A promising test would need to control a key obtained by arbitrary conversion in that print, or show that such control is impossible even when the spelling carries a proof of fixedness.
