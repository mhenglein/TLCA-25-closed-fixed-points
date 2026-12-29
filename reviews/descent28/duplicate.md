# One class given opposite answers

28 December 2026 · Independent falsifier for [the two-command test](../../notes/descent28/two.md)

With F = Q A and D = λx.F(x x), take X₀ = D D and X₁ = F X₀. One contraction gives X₀ → X₁. Unfolding the right child in X₁ gives F X₁, so each spelling has a fixedness certificate without needing any later assignment. Assigning A to X₀ and B to X₁ forces A = Q A X₀ = Q A X₁ = B. The reversed pair does the same. More generally, the same conflict arises from any opposite decisions on β-convertible inputs. The congruence part is also the argument checked for the earlier two-block case by [Alternatives.duplicate](../../formal/FrontierResearch/AnchorRows/Alternatives.lean). The file ran with no diagnostics from formal using

    lake env lean FrontierResearch/AnchorRows/Alternatives.lean

The [small controls](../../experiments/descent28/controls.py) separately exercise the two contractions. For a general closed F the same two terms are fixed for F. Specialization to Q A is necessary to infer anything about the A row.

## Why an immediate diagonal fails

Convert a procedure assigning a label to a certified input to a partial function f of an input spelling. Find a fixedness proof by dovetailing, then use its assignment. In the omission variant a positive proof to A used to suppress printing counts as the A answer. By numerical self-reference make Z compute f at its own text and return the opposite anchor if this halts. Halting then forces a wrong assignment, since that opposite anchor is fixed, and the argument above applies. The procedure is only required to return at genuine fixed inputs. When it runs forever, there is no evidence that Z is fixed. Totality on all syntax would be an unsupported assumption.

Conversely, assuming the exact two distinct classes already, searching for a proof of equality to either would give a coherent partial rule on every fixed input. Using this observation to generate the links that are required for coverage would be circular. An unbounded wait for that comparison in the program at a level could prevent even the link program from being total. A new list realizing only the resulting redundant links would still need coverage.

**Verdict.** An actual falsifier for policies making different decisions on these proofs. No universal impossibility. A coordinated rule faces the unresolved problem of classification from finite proof records. See also the [contract review](README.md).
