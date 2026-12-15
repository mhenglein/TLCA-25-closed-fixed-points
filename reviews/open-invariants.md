# Review of open orbit invariants

15 December 2026 · [Proof](../notes/open-invariants.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728256393) · base `2f0646b040342bf85ed8d7023aaa8f8429936dff`

## Proof checks

* Two independent derivations of Q used weak head stops and long arguments respectively. At Ω and the starts I, Ω I a meeting uses unequal times. Cancellation at Ω excludes a common time. For an injective operator J with just one periodic class, no other input meets that class. A nonconstant invariant therefore does not imply a second fixed class.
* The [first lifting plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728376738) excluded the case of just one component. Review found that a mark covering the body of a pending binder gives a projection, so this hypothesis is unnecessary. The operator comparison recovers equality after application to a free state. It does not use η. The [normal-state implementation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728414833) also works, but the extra decoder argument in P lets us use J directly.
* An independent reading of §§1–4 checked the pending operator grammar, cofinality by full developments, unsolvable calls under substitution, comparison of open payloads in [A123](../notes/finite-without-return.md#reading-a-finished-forest) and the waiting instruction. The proof now states that a further common iterate after the decoder must actually return the two original values or exchange them. The [A149 contraction](../notes/congruence-feedback.md#1-the-condition) is applied only to closed terms. Agreement of all closed specializations would not justify open injectivity. The proof uses the literal [list](../notes/contractive-tails.md#1-contracting-all-the-lists-together) and its β-trivial links.
* The [bound by the period of a chosen tuple](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728434057) was [withdrawn](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728445969) by the swap example. The final proof uses preservation of zero tuples before the last step and computes rotations on all cycle vertices. Independent review of §§5–6 checked k = 1, the last possible edge at depth k, rotations with arbitrary other rows, pending selectors with nonnormal arguments and the example at k−1.
* This coding differs from [the earlier two-equation intersection](../notes/contractive-tails.md#exact-common-solutions). Here even an arbitrary family cannot have two distinct codes as its only common fixed points. The common constant code under the waiting equation is used only inside that theory. No argument identifies those codes by β when the test is sound.

The results are ordinary proofs. No new formal work was run. The unrestricted problem remains open.

## Trace checks

Run `python3.12 -B experiments/open-invariants/trace.py` with Python 3.12.4. No randomness. The [source](../experiments/open-invariants/trace.py) and [recorded output](../results/open-invariants/trace.json) have SHA-256 respectively

    8ad88dff95d1e93f4fff574cb4666469387f7e6fa165d432f346e246bd42e0dc
    1e9ada4420b4eb8684bae682d3dc3ee0b4d6d5d8b15f415a9c71fda14c054c37

The de Bruijn implementation checks each contraction against independent substitution on fresh names from the unchanged base helpers in `regular-separation` and `fixed-descent`.

1. On I, Ω, λu.K and λu.Ω u check Q and P unfolding at a free input. Explore every P reduct within six contractions by breadth first search. Per operator the four runs have 78, 91, 79 and 104 different terms. Of 657 edges, 467 are under at least one binder. Each term reaches a literal stage in at most 12 further head contractions and the simplified state matches one of the first eight iterates starting at zero. This tests the shape and state. The caps are 21 head steps and 160 simplifier iterations. A cap is unknown.
2. The first state comparison used the leftmost redex except at literal Ω. On the decoded Ω this reached the cap. A direct replay repeated step 2 at step 5 because only one half had been restored. The same cycle occurs at steps 5 and 8 for λu.Ω u. The revised comparison chooses a deepest redex other than literal Ω. No cap was reached after this change. This is a finite control for the displayed operators only.
3. Check the three-row cycle in the source at a free label, I, K, Ω and Ω K. Each setup takes six steps. Four complete turns leave the predicted eight arguments with the call intact. The early visit is checked at k = 2 through 7 together with three fixed labels for the first row. The source reviewer noted that this check uses P_I I as a zero in place of C₀. This tests the reductions alone. Membership in C, contraction and injectivity are separate proof obligations in the note.
4. As a separate finite control consider every graph on one to four rows, each row constant zero or a projection. For all 700 graphs enumerate every trajectory on three letters until a repeated tuple. Compare counts with independent cycle enumeration. Across the graphs there are 3,412 fixed tuples and 7,330 periodic tuples including the fixed ones. This finite model has no classifier implementation and supplies no proof of contraction.
