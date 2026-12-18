# Checking the three tests

18 December 2026 · [Argument](../notes/joint-seeds.md) · [First comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7854800994)

## Scope and dependencies

The question was whether two independent readings of a common seed result can give an actual mixed fixed point. The [earlier counterexample](../notes/fixed-changes.md) already rules out that inference from a collision alone. The new proof instead uses one wait and one seed in a comparison, then changes the other input with the first change still free. No mixed value is asserted to be fixed.

* Independent checks of the lifts confirmed that the only redex in a clean waiting stage cannot be the marked seed. Disjointness must hold **after** advancing to clean stages. A normal half contains no closed zero. A seed has a binder reduct. In the second lift the two occurrences of w are the displayed arguments of L. Other occurrences of that text do not acquire marks.
* Going backwards, H(b) is available before deciding w. The assertion at a is used only **after** the reply. In the exchange case n is chosen before the lifts giving m. The unbounded search computes earlier texts without running their searches. One edge needs no lifts. A trailing unmatched edge uses reversed inputs because g interchanges a,b.
* Two independent checks tracked the direction of each label at a crossing. The same pin used on both sides of a peak would allow coincidence of residuals with different roles. The final proof uses three different pins. Each new edge need only pass one test. Both paths in (5) start at c. Reversing an original edge uses d = c, while the preorder at w alone has no stipulated symmetry.
* A final reader checked the unbounded construction, the three waits and the transfer to histories, and asked for clearer quantification at b. A second reader checked the head factorization of §4 and the algebra of §6. In §4 the last operand before selector supply is normal and thereafter a zero. All the earlier immediate operators after supply can reach binders, unlike Ω. This includes m = 0 in the image obstruction.
* The three-test theory is c.e. via finite paths and proofs at all three pins. For histories one can include the witness index. No finiteness of intermediate classes is used.

## The subtraction comparison

[Carraro and Salibra, *Ordered Models of the Lambda Calculus*, LMCS 9(4:21), pp. 12–15](https://lmcs.episciences.org/726/pdf#page=12) give two equations (π),(φ) and a consistency assertion in Theorem 2.10. Section 6 of the note uses **only** their closed instances and β in contexts. The proof was independently simplified to the two terms p,q and checked in Lean using the repository's definition of a theory. Its conclusion does not depend on the following diagnosis.

In that paper's notation take

    B = λx.x(λy.y x),      C = λz.z B,       Θ = B C,
    D = λx.Θ x Ω,          A = Θ I Ω,
    F₁ = λf.Θ (f I) A,     F₂ = λf.Ω.

In λπ alone, F₁ D reduces by β to Θ A A. The root π contraction gives Ω, also a reduct of F₂ D. Only the **first** occurrence of A came from D. There is no residual of the supplied D at the endpoint of this contraction of the outer unmarked Θ. Replaying with I yields Θ I A instead. By the criterion of Theorem 2.5(ii) of the paper, this cannot equal Ω in λπ, since I and A differ there. Indeed I is a normal abstraction, while A is unsolvable. One can use the paper's semisensibility of λπ, or its Theorem 2.5(i) and the three-step cycle at Θ. Hence the argument for (∗) in Lemma 2.9 does not justify replaying a test of equality after changing just one of the compared operands. This check concerns that replay. The direct collapse avoids relying on either part of Theorem 2.5 or a labelling convention.

The related [Plotkin–Simpson argument in Selinger §3](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf#page=8) concerns Mal'cev operations. [Peng §2](https://hexagonmath.org/pdf/2612.01329v1#page=3) treats generalized Mal'cev chains via selectors. No order-completeness theorem or novelty assertion about subtractivity is needed here. None of these literature claims is used to infer a fixed count.

## Reproduction

Use Python 3.12.4 and the pinned Lean 4.33.1 with one thread. [Replay script](../experiments/joint-seeds/replay.py), SHA-256 `93c2b7e9bb511bf23a06bea985b12fe4acb773d57efa4d5dc9e11f0c014bda03`. No randomness.

```sh
python3.12 -B experiments/joint-seeds/replay.py
cd formal
python3.12 -B ../experiments/joint-seeds/replay.py --stdin | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
{"crossings": 114687, "projection_steps_each": 9, "sign_words": 8191, "theta_period": 3, "triple_steps": 5}
'FrontierResearch.JointSeeds.collapse' depends on axioms: [propext, Quot.sound]
'FrontierResearch.JointSeeds.subtractive' depends on axioms: [propext, Quot.sound]
'FrontierResearch.JointSeeds.mergeTwo' depends on axioms: [propext, Quot.sound]
'FrontierResearch.JointSeeds.cross' depends on axioms: [propext, Quot.sound]
'FrontierResearch.JointSeeds.backward' depends on axioms: [propext, Quot.sound]
'FrontierResearch.JointSeeds.shorten' depends on axioms: [propext, Quot.sound]
'FrontierResearch.JointSeeds.bothWays' does not depend on any axioms
```

The β paths in §§4 and 6 are checked with both de Bruijn and named contractions from [the existing controls](../experiments/fixed-descent/control.py). An initial path for R b δ tried the root before R b. The checker rejected it and the corrected sequence contracts R b first. These tests do not decide π or arbitrary β equality. The sign test compares adjacent exchanges with a separate sort and inversion count for every word up to length twelve.

Lean checks collapse for every closed application congruence extending β. It also checks the closed calculations for shortening one edge, going backward, merging two edges at a prescribed reply, crossing a peak and obtaining both directions once c and w are available. The hypotheses of those calculations are explicit. The simulation theorem, disjoint histories, search constructions, path inductions and distinctness proof of §4 remain ordinary arguments. The unrestricted spectrum is open.
