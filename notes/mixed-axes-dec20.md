# One stopping bound for arbitrary mixtures of power axes

20 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7884137000) · Base 56a1d985df0756740835fca66ddaacda4a241881 · Ordinary argument for review

Work in [closed λβ](../research/problem.md), including divergent inputs. Let F fix distinct b,a. Write P for the closed classes y such that

    for every closed unary C, C b = a implies C y = a.

Assume [§18.2, (62)](universal-dec20.md#182-the-earlier-argument-under-a-stronger-assumption). Namely P contains the start of each computable F-history Yᵢ = F Yᵢ₊₁ (computable on finite texts). In particular a and b belong to P. We do not know whether this assumption follows from finite exhaustion.

**Claim.** Choose a finite nonempty list of binary programs M with possibly different positive integers d satisfying

    M(b,z) = Fᵈ z for every closed z,        M(a,b) = a.

For each finite nonempty set B of closed inputs there is a computably searchable bound N such that every word of length at least N in z ↦ M(a,z), in any order, takes every member of B to a. The same N works if in each letter we use a program G(z,p₁,…,pₖ) with arbitrary extra parameters from P, provided

    G(z,b,…,b) = M(a,z) for every closed z.

The word, choices of G and parameters need no computable presentation. In particular use both orientations at once for any finite list of [collision templates](paired-inputs.md#1-keeping-the-input-free) at b. This adds a common bound over all orders, powers in the list and extra parameters to the [single sequence test](closed-replacements.md#1-a-test-using-computable-histories). No uniformity over all closed starting points is asserted.

## Proof

Whenever a finite expression with designated parameters b has value a, replacing them individually by arbitrary members of P preserves a. Freeze all the other slots at each step and use the resulting closed unary program. Thus M(a,a) = a, and each allowed G also fixes a. A program returning b on the all-b row maps tuples from P into P, by applying the same argument after any C taking b to a.

Here is the finite test needed for the bound. For any finite list of pairs C,y with C b = a there is a common n ≥ 0 with

    C(Fⁿ y) = a for every pair.                                           (1)

This is the constant-terminal case of Closed replacements §1, (4), with ordinary update F. To see the simultaneous quantifier, form one computable history candidate Zᵢ per pair by numerical self-reference on the literal texts. At step i all columns test the same bounded search for proofs of all C(Z₀) = a at their own columns. On success each returns its own y, otherwise it returns F applied to its next term. A permanent miss makes all columns computable histories, so (62) supplies the very proofs sought. The first success at n gives (1) by unfolding the preceding n steps. Search directly for n and finite β joins in parallel. Testing a single n to completion first could diverge.

Take D the largest d. Use (1) jointly for every y in B, every M, and

    C(z) = M(a,Fʳ z),      0 ≤ r < D.

These programs send b to a. Read any word from the input outwards. Take the shortest inner segment whose total weight (sum of d) reaches n, empty for n = 0. It has at most n letters, with total n+r for 0 ≤ r < D. In a word of length at least n+1 there is a next letter. Keep that letter M(a,−) at its designated a. Temporarily set all inner first arguments and all extra parameters to b. The inner segment computes Fⁿ⁺ʳ y, so the next letter gives a by (1). Restore the inner first arguments to a and all extra parameters to their actual values in P, one at a time. The result remains a. The outer letters fix a. Thus N = n+1 works.

The same proof allows additional intervening letters with G(z,b,…,b) = Fᵈ z for 1 ≤ d ≤ D, if the next designated M is at most q such letters away after crossing. Test offsets 0 through (q+1)D−1 and allow n+q+1 letters, with at least one designated letter in every q+1 consecutive letters. These extra letters also fix a. Arbitrary completely unmarked words fail even at input b, since F b = b.

## A way to challenge the assumption

Any backward sequence zᵢ = Gᵢ(zᵢ₊₁) under the stated rules which is not constantly a visits each finite set only finitely often. Otherwise choose a starting index with zᵢ different from a and apply the bound to a sufficiently late return. This includes noncomputable choices. In particular a mixed loop off a is impossible.

For a direct refutation test take **plain** letters with no extra parameters. Suppose words of arbitrary length at a single y avoid a at their output. If a letter moves a, C = M(a,−) already refutes (62) on the constant a history. Otherwise failure of the bound implies no common n in (1) for the probes above, provided a belongs to P. If a does not belong to P, its constant history already refutes (62). When (1) fails, the synchronized programs in the proof never stop unfolding and give actual computable histories, at least one refuting (62). This disjunction gives no algorithm to identify which equality fails.

A finite example with two answers and a collision would therefore have to satisfy this bound at any ordered pair where (62) holds, or admit a violating history where it fails. This does not exclude an example on either side. Neither an extra solution of the auxiliary word equations nor failure of (62) is by itself a third fixed point of F. The next question is whether the two tests in [§19](universal-dec20.md#191-just-two-equalities) can be forced by a bounded mixture in the absence of (62).

## Independent powers are insufficient in pure β

Here is an unconditional control for the one-sided hypotheses on M. Take F = I, the identity, with K = λx y.x and K′ = λx y.y. Let

    D(x,y,p) = λk.k x y p,     a = D(I,I,K′),     b = D(I,I,K).
    T z = D(I,π₁ z,K′),        U z = D(π₂ z,I,K′),
    Mᵥ(x,z) = (π₃ x) z (V z)       for V = T,U,

where πᵢ applies its input to the i-th ternary projection. Both programs satisfy Mᵥ(b,z) = z and Mᵥ(a,z) = V z, so Mᵥ(a,b) = a. Each of T² and U² sends **every closed term** to a by β alone. In particular all constant-letter histories are trivial. But T takes D(K,I,K′) to D(I,K,K′) and U takes it back. Neither point is a, by projection and distinct normal forms. The failure requires no uncomputable choice of letters.

Here T b = a but T applied to the first loop point differs from a. The constant F-history at that point refutes (62). Also the first loop point and second loop point cannot pass their respective tests at any F-depth. This example has infinitely many F-fixed classes and does not impose the transposed axis on either program. It separates individual from joint convergence in the stated one-sided setting only.

## Checks

Run `python3.12 experiments/mixed-axes-dec20/check.py` from the root. The checker uses finite ordered sets to test the weight argument directly, including the extra-parameter rule, crossing a threshold by more than one and a failure control. The 260 finite systems include 88 with an overshoot witnessed using unit steps followed by one larger step. The maximum computed bound was 15 under Python 3.12.5. The λ control used 82 contractions checked by de Bruijn and named substitution independently, including both square identities under a binder with variable input. The checker does not model all λ-contexts or verify the history construction in Lean.
