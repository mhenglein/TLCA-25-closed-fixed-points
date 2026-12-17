# Review of guarded observations

17 December 2026 · [Proof](../notes/guarded-observations.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7791998009) · base `fced421837593254eb5609a2890e448d16aaac2d`

**Outcome.** The single-coordinate test suffices for an injection on all closed β-classes, assuming the literal low printer property proved in [Fixed guesses](../notes/fixed-portfolios.md#4-no-first-wrong-approval). The argument does not give that test for all distinct points. The two-list example at the end changes the acceptance rule. The original count is open.

## Adversarial checks

* One review checked the maximal-site construction separately, then the controls. A naïve simultaneous substitution at all sites is ambiguous for arbitrary tags. Reading an inner site before editing the mixed outer seed and cutting to **separate** variables is enough. Projecting through the final pure β-join uses predecessors of the chosen points. The proof does not need confluence for edits.
* Another checked shortness and the cost decrease. Factoring through one head step can increase the charges of earlier rounds. The later ones remain fixed and the consuming round loses exactly one. A partial stage after the first parameter is supplied has an infinite head computation under its remaining binders. An upper bound on the number of written binders alone would not establish this.
* A third checked the low installation argument, especially scope. Inside a completed mark the actual term need no longer use a variable of its reading. We allow the relevant extra references in a label **in the reading only** and use a forward cut. An equation asserting that such labels are ignored modulo β would be unjustified. The unfinished front and terminal cases use exact endpoints.
* The earlier zero-input approach could not treat a hidden argument selected by a program using an input binder. The proof via edits avoids that restriction. The raw pair Ω Ω u, Ω Ω v blocks the proposed recovery by ordinary observation. The changes to finite views and the strict comparison inside the lists are separate steps.

## Checks

Python 3.12.4, no random choices. From the repository root run

    python3.12 experiments/guarded-observations/trace.py | diff - results/guarded-observations/check.json

The [script](../experiments/guarded-observations/trace.py) checks 16 mixed unfoldings including divergent and open labels, four nested placements, 64 pairs of label scopes using every local binder and an external variable, and three instances of the front, pending and terminal formulas with the program arguments free. All 975 β-steps were replayed with de Bruijn and named substitution. The edit itself is a specified replacement. These tests check literal shapes. They do not search for inequivalence, establish the printer theorem or prove the universal assertion.

**Lean stdin question.** With an additional parallel clause stable under renaming and substitutions and with closed output, does contracting the application first give the stated cost at the same target? From `formal/` with the pinned toolchain and one worker run

    python3.12 ../experiments/guarded-observations/trace.py --stdin | lake env lean --stdin

Lean 4.33.1 accepted `FrontierResearch.Test.Charge.contract`, with axioms `propext` and `Quot.sound`. Given rounds a to b of charge i and m to n of charge j, substitution of m in a reduces to substitution of n in b with charge i plus the number of bound occurrences in b times j. The generated input adapts only the indicated sections of [WeakHead](../formal/FrontierResearch/WeakHead.lean#L88). Its Rule hypotheses include stability even when the substitutions on source and target differ, satisfied here because the edit result is closed. Instantiation, the termination argument and the theorem itself are ordinary mathematics. No formal library changes or full build.

SHA-256 of the checked inputs and output

    71a9830a12c36a0dc8beba55920aae4018e40a431ac22c7d2e1672c20cf93aa1  formal/FrontierResearch/WeakHead.lean
    10f5df4b11bf134d611906e0fd9ae06bcbec4a48ab5a4d7cfad041a1967f7b05  experiments/guarded-observations/trace.py
    c62fca3e119b2d3d90693b2ae6165b190faf4575dc1b2cc72b3b7439730be78f  results/guarded-observations/check.json
