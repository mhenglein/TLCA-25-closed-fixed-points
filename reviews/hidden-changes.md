# Checks on changes of a fixedness proof

16 December 2026 · [Note](../notes/hidden-changes.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759765038) · Clean local base `679b138d0af09e513416c4265d50708ac6633a88`

## Proof checks

* An independent reading checked the isolated queries under capture-avoiding substitution, coverage by one family, and exact recovery by abstracting the unused parts. The tests only ask for normal right sides. In the transfer proof apply [A106](../notes/visible-recursion.md) to the tests themselves. No effective estimate of the time needed to read an oracle is required. The original closed-to-open strengthening fails even for the [contractive singleton](../notes/congruence-feedback.md#4-what-the-guard-excludes). The suggested tags in §2 use [the mixed-call cut](../notes/return-phases.md#2-arbitrary-labels-and-codes) without any of the additional hypotheses used there to prove separation.
* The initial tuple stored J itself, which did not exclude surviving copies in U. A normal code fixes this. A separate reading checked the revised projections, one changed call, head arities and all nonnormal labels. The extra alias at the red call in the literal macro expression changes the visit count from three to four. This does not affect boundedness. Corresponding red sites on the two halves become linked at the final copy. The original negative test used weights of two labels at two zero inputs. Repeating all links arbitrarily late and forcing every payload to be positive allows the stronger one-hit argument. There is no assertion of open equality of the constant map in case 2.
* The single operator obstruction needs the implication from an arbitrary label hit at a zero, including a zero which is not itself one of the constructed points. At a hit its surviving copies inside a finished forest cannot be generators, because the generators contain the locally bound protecting letter and have only normal closed subterms. A free change can affect even all the printed ends separately in the payload positions. The one-expansion argument uses the link relation at the **next** level on each actual pair of old and new fillings. No finite bound on the level of the link is required.
* The slope test was proposed separately and checked by another reader. When using projection one must discard low-rank events even at large arities. The redundant identity in λd s.I(d d s d) can give such events in every pair. The cutoffs need to be uniform only at the present descent across a pair of fillings. Through successive descents keep the original projection bound, without resetting the labels at each new argument. Arity one sees the pop of Aₕ and the later first store. Large labels put onto the state application at the stores remain on the outside through root contractions and cannot contribute to the first pop inside. No recursion on an uncomputable supremum is used to assert an algorithm.

These arguments include the two directions of the family criterion, coverage of the reconstruction image and its failure of exhaustion. They are ordinary proofs. In particular no program decides the original fixed count.

## Forward reduction on stdin

The two open labels after lifting a reduction at a zero need not be identical. Used Lean 4.33.1 on stdin in `formal/`, one worker, importing [Generator](../formal/FrontierResearch/Generator.lean). With c the second projection, aux(w) the constant returning w after three arguments, half(w,u) the Aᵤ of §3 at U = w, checked for arbitrary variable type α and arbitrary w,u,v : T α

    Red (half w u ·ₗ half w v) (half w v ·ₗ half w v ·ₗ w).

By [fire](../formal/FrontierResearch/Generator.lean#L11) and substitution, half(w,u) x reduces to x x (x c (aux w) u). At x = half(w,v), applying x to c gives c c (c c (aux w) v). Two second projections and the three constant eliminations on v, aux w and u finish the right argument. Read back the reduction direction and the named arguments. Axiom report for the test was propext and Quot.sound. Removed an unused simplification lemma and reran on stdin. No new formal files. This check does not cover any list or rank theorem.

## Bounded tests

From the root run

    python3.12 experiments/hidden-changes/trace.py | cmp - results/hidden-changes/check.json

[Source](../experiments/hidden-changes/trace.py) · [Output](../results/hidden-changes/check.json). Python 3.12.4, no random input or external packages. Every contraction goes through [dual replay](../experiments/regular-separation/probe.py) with the independent [named substitution](../experiments/fixed-descent/control.py).

* Track the application and abstraction vertices in the macro expression by a third substitution of origins. Use a normal code decoding to I as a control for J. This checks placement and erasure, without implementing the list. Align the final colored terms. Among 274 starting sites the four specified red sites form one component distinct from ground. These are the only two components remaining at the join, after 492 steps over both paths.
* Check the open decoder law and both the translated half and its directed return at arities 1 through 8 with repeated filler I, first projection and Ω. All 24 tests pass, 744 steps.
* At each of arities 11 and 18 take six hidden descents on X and on Xₕ for h = 0,…,4, with Ω tags. Bound the search per descent by 3k+h+12 head contractions (h = −1 at X). Check each literal return, the operand before the selected pop, and all the initial ranks through the return. First ranks progress by 1,3,4,5,6,7 respectively. Total 2400 steps. This does not test unbounded projection or family invariance.

SHA-256 of source, output and the two dependencies in order

    4a4b7e785466ef811367a6ec29d36b0b892f935fd75aabd69cdddaa952f22960
    b8e685022682b78c9fcd34207ab5e448e20783c4b6da8d859f52201796a1323d
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
