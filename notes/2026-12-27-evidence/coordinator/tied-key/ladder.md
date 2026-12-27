# A linear price for the exact key before a merger

27 December 2026. C0. Use the fixed outputs of spec.md and the marked five/three list history of menu/phase3 §5. No dependence of J delivery on current or previous approval decisions. The two presentations appearing in the proof differ by real reductions. All schedules and thresholds are part of the installed term.

## What is new

The first line of plan.md about overlap concerns menu/phase2 §1 and the later address arguments. On rechecking that long report, §2 **already** iterates a single literal row. Its general size estimate requires the number of literal iterations to exceed the greatest possible size after the allowed number of rounds from K. That bound grows by iterated exponentials. The claim here is a **linear** bound on the K arm using product cancellation and just one specific nondefault printed value. It applies before any separation conclusion, as an alternative to merger. In particular many compactly written applications may be developed simultaneously and lose a total of one round.

## Statement

Write Y₀=P, Yₙ₊₁=G_P(Yₙ) using literal templates. Write H=λz.G_P(z) and Xₙ=H^n(P) with actual unevaluated applications. Let d(M,N) count the least parallel length from M to a common reduct, with no bound on the N arm. Use infinity in absence of a join.

Either P =β B, or, simultaneously for every n≥0,

    n ≤ d(P,Yₙ),       n ≤ d(K,q(P,Yₙ)),
    n−1 ≤ d(P,Xₙ),     n−1 ≤ d(K,q(P,Xₙ)).

More generally if Z ⇒ᵐ Yₙ, replace n−1 by n−m for Z. The zero and one cases with nonpositive bounds impose nothing. Conversely j(P,Yₙ) and j(K,q(P,Yₙ)) are O(n+1), also for Xₙ. These are inequalities on the very terms being checked, including all J and L deliveries.

## A projected comparison

Assume P and B are different. If y =β P, then

    d(K,q(P,y)) ≥ d(P,y).                                              (1)

Take any actual join, allowing i rounds from K. The old pair in q(P,y) survives as a reduct of [P,y], by transport of the old wrapper under front and back expansion, including partial supplies. The matched payload from K must be a real raw at one of the slots. Its old I and the dummy I cannot be the source. By the marked list calculation, advancing the payload yields a common reduct of [P,y] and the emitted pair, with at most i rounds from the latter. This uses the branch in menu/phase3 §5 from an old against a raw, with the original unreduced iterator. The wanted direction does not charge any work on the old side. In detail the indices at time t are filled by t-round descendants of their iterates. At the step supplying an index, ordinary parallel substitution updates the index and the surrounding expression at once. Thus at time i the filled raw reaches the matched position in i rounds. The old payload is closed, hence unchanged by this index filling. Project these rounds across the ordinary delivery of the raw by the parallel rectangle. No upper bound on delivery time is needed. Both pair components retain the same budget by structural cancellation.

The second component cannot have been B, or T(c) for any c. Indeed T(c) =β P forces c =β K by P =β F_K(P) and cancellation at Ω, and then T(c) =β B. Thus the second printed component was literally P. Projection proves (1).

Next, for arbitrary closed z,

    d(P,G_P(z)) ≥ 1 + d(K,q(P,z)).                                     (2)

The Ω head on the second side is rigid. It can never have the lambda operator of P. In the first non-idle round of P the two normal halves force the unique step P → (B₁ M B₁ D I) P. The result reaches F_K(P) by forward reduction. Project the remaining rounds over this path to get a comparison of F_K(P) with G_P(z) at that remaining budget. Cancel the rigid Ω fields and take their keys. This is (2). In particular no decoding cost needs to be added to the price on the P side. Here the direct activation to the **literal** K is essential. Decoding instead to a convertible computed key would lose this argument.

The proof of P =β G_P(P) uses the single [P,P] entry of J. By congruence every Yₙ is in the P class. Combine (1)–(2) inductively. When Z ⇒ᵐ Yₙ, project those m rounds across an arbitrary Z-side reduction in a proposed join, then append at most m rounds to the paid side. The same holds for q(P,Z) ⇒ᵐ q(P,Yₙ). This proves the claimed loss m. For Xₙ take m=1, by contracting all displayed H redexes inside out without contracting any redex of the template. Finally j(P,Yₙ) ≤ n j(P,G_P(P)) by congruence, padding and triangle, and the same bound plus j(K,q(P,P)) works for the key. Converting Xₙ to Yₙ costs one more round.

## A consequence for literal admissions

Fix a real base comparison P ⇒ᵖ N ⇐ʳ G_P(P). For every n≥1 there is an actual proof

    Xₙ ⇒^{p+1} G_P(H^{n−1}(N)) ⇐^{r+1} G_P(Xₙ).                        (3)

On the left apply the outermost H and carry out the P-side comparison at all copies of the bottom P. On the right apply just the innermost H P in each input copy, then use the other arm. All copies under q and V must participate. All written trees in this proof have size O(n+1), for fixed installation and base proof, even with no sharing. There are a fixed number of rounds. In the full de Bruijn encoding with one selection bit per node and a copy of the full next term for every round, length Lₙ is O(n+1) and tends to infinity. Each repeated H is a closed template, so the index lengths inside it do not grow.

If in this very installation any such script is offered with threshold s<n−1 and the first rule of spec.md, merger is forced. Otherwise the key comparison is too slow. The trial is valid, hence must be approved, but its class is P, contradicting the approval lemma. The optional direct tests there do not help, provided their P-side bound is also below n−1. B or T(c) contacts already give merger, and d(P,Xₙ) handles P. In particular a total budget o(L) on **all actual scripts** with each fixed pair of arm lengths is insufficient. The explicit test on (3) also applies under an arbitrary address rule. For example reserving these words via an effective description schedule is not needed for the o(L) corollary.

This leaves the full script threshold i+2p+r+1 with shortlex i open. The same proof for literal applications of H alone cannot beat that price. The O(n+1) upper bound on the cost of the key and at least n application symbols in the script exclude all sufficiently large n in this family. The neutral-constructor bound of specialize/neutral.md prevents an appeal to arbitrary compression of the same shift across an open inert letter. That argument relies on the terminal letter. It does not dispose of a genuine closed proof which changes old occurrences to prints.

## Check

Bound.lean uses the actual closed term type and beta and parallel relations. The hypotheses of Setup include the ordinary kernel projection on the selected rows, the valid, complete and issued implications, the Ω cancellation and the template laws. The counts at both rows are derived, not assumed. ProjectionLaw adds the raw-to-output implication used above, inertness of Ω, the lambda-headed form of P and its forced first step into a term reducing to F_K(P). The key lower bound, transport of an arbitrary short spelling, synchronized ladder and conditional merger are proved from these hypotheses. There is no assumption of P ≠ B in the forced merger conclusion. The implementation of the lists and the old-slot projection are ordinary arguments, not derived from those Lean checks.
