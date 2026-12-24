# Where six proposed arguments stop

22 December 2026. Working notes for [#140](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-7933263777). These are diagnostics for choosing the next test. An unsuccessful argument leaves its intended conclusion open. All calculations below are ordinary mathematics in pure λβ, with the original choices of operator kept separate.

## 1. Two open axes without leastness

Consider

    I = λx.x
    S = λu v.u v
    F = λz u v.u (z I v)
    g[a,b] = λu v.u (a I (b I v)).

We have g[a,S] =β F a and g[S,b] =β F b openly and F S =β S. Also F(F z) =β F z, so z remains at a head position in the Böhm tree of every positive iterate on the variable z. The two axes and fixedness alone do not eliminate such a position. In this example S does not have the least tree. At Ω the inner application is unsolvable. In fact F fixes λu v.u N for every closed normal N, as is seen by applying this term to I and v. There is no finite count here. Any use of leastness in an argument for finite count still needs to be addressed.

## 2. A default for an undecided event

In the [one-class printer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/137fd0ee8b3b4489e10963c8b73593d95ff6e018/notes/astra-dec21/certified.md) even points whose proofs appear very late are certified. In a proposed diagonal, a term waits until the printer chooses a class, then switches to the opposite class. Without a choice it can diverge, and its fixedness in that case is missing. Replacing the wait by a sequence with each term β-equal to F of the next gives a backward history. It supplies no equality between successive terms. Assuming a closed map into the fixed set at every input and different values at two inputs already assumes a workaround for the main obstruction. The range argument would then give infinitely many fixed classes on its own.

## 3. Position matching for the scheme printer

Consider the proposed printer with links (H t,H I) for certified families H and closed t, including constant families λt.x for every fixed x. The attempted separation of two specified fixed-point combinators on this printer is withdrawn. The positional argument in [§275.1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9080c1098a6fda54fb3b8ee77c96bab4b57fadb0/notes/universal-dec20.md#L13703-L13725) needs distinct back classes and avoidance of those classes by the target. Here back classes repeat, and constant schemes put the proposed targets on both sides. A finished forest can move its old root slot to a child and install the new printed slot at the root. Index-free slot matching cannot be read from one spelling. In addition a printed constant scheme can contain the entire operator. Looking only at the two normal generators misses occurrences in interpreter states. The attempted join-size induction had no bound on a new comparison with one of these prints.

## 4. Paying for only one side of a meeting

In the [original Meeting-prefix installation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md), minimizing the parallel cost p on the raw side of a join R →* Q ←* W gives no numerical upper bound by itself on the time t spent from W. A complete development standardizes the raw endpoint, but the corresponding bound on the other route still includes t. A lower bound on t from the padding and initial agreement cannot be substituted for an upper bound. This stops the proposed inference from the two cost inequalities. It leaves open a semantic upper bound from the actual minimizing instruction. See [the literal lifting audit](literal.md) for the distinction between an approved trial and an occurrence still approved after use.

## 5. Spelling, models and common reducts

For the same printer, changing an applied decoder leaf c into λz.c z can preserve both traversals. Distinct normal decoders give distinct literal roots before the first contraction. The test for reduction to a specified literal root says nothing about meeting at a third spelling. For a minimal control, (λz.z) I and (λz.I) K reduce to I and neither reduces to the other. The inference of fourteen different β-classes from fourteen proposed openings and literal mismatches is withdrawn. For the other direction, equality in an extensional model or after allowing η would not give the needed finite β-conversion. The search in graph models yielded no separating interpretation. An approved link for a changed leaf must still be traced through the actual installation.

## 6. Eliminating a shared print

At a [normal-generator forest](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cffe6ca96c3d879bd5d32cef2bb4ba28507f107a/notes/astra-dec21/continuations.md), two sides can meet different reducts of the same printed value M. These are joins with a common **source** M. They need not already supply a single shared subterm. Confluence gives a joining term, without a strict bound on its size from either of the compared subterms. In a parallel accounting, the two subcomparisons may independently spend the full allowance on opposite sides. Summing them can lose the saving of one decoded prefix. This stops a pairwise cost induction. A charge on a whole walk, including the proofs used to print M, is a separate question.

## Limits

Only item 1 is a counterexample to the proposed mathematical implication as stated there. Items 2 through 6 identify missing inferences, not general impossibility theorems. None decides the fixed count of the original Meeting-prefix printer, the scheme printer or the general TLCA problem. The [A108 test](a108.md) concerns a different construction.
