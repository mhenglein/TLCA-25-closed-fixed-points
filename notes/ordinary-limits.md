# Settled answers and one ordinary program

14 December 2026 · [A122](../research/approaches/A122.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7702537421) · [Checks](../reviews/A122.md)

## 1. What is sufficient?

Fix an exact [C016](../research/claims/C016.md) classifier C with one transposition. Throughout, equality of terms means β-conversion, including on terms with no normal form. Use [A118](finite-interpolation.md#1-result) notation. The data D are the range of P. Reversal L is an involution there with exactly two fixed classes. A run of closed maps qᵢ eventually passes the strengthened tests at each t qᵢ. Its reversed maps are F(qᵢ) x = L (qᵢ x).

A representative is one closed h with h x = F(qᵢ) x arbitrarily late for each closed x. The indices can depend on x. Call the run settled if for each x some ordinary closed value H(x) satisfies qᵢ x = H(x) eventually. This also gives settlement after reversal. Conversely, settlement after reversal suffices by applying L again once the range test at x holds.

* One common finite bound on the number of different answers across the sequence at infinitely many of the [A083 zeros](zero-return.md#3-one-sequence-chosen-before-the-maps) suffices for a retraction among the qᵢ. With stabilization of searchable predicates or with settlement, the entire tail agrees as maps and there is a representative.
* The possible settled limits are exactly the external retractions onto D that agree on each finite sample with some closed map. Every such limit works even with the self-tests, stabilization and the two-class count on expressions in qᵢ. The reversed limit also has the two fixed classes on ordinary inputs as an **external operation**.
* If there is any settled run, there are settled runs with **no** representative. Assuming a closed retraction exists, one can even have a computable sequence of genuine retractions settling at every x within an arbitrarily slowly growing computable bound on changes as a function of the least index of x. Stabilizing the sequence can require a noncomputable choice.

The positive results and the construction combining operations are checked in Lean for n transpositions, n+1 fixed classes. The coding and change bounds in §§5–6 are ordinary proofs. We have no proof of existence of even one settled run for an exact C with n ≥ 1. The [original question](../research/problem.md) remains open.

## 2. Uniformly bounded answers

The [universal sequence](../formal/FrontierResearch/ZeroReturn/Sequence.lean) zⱼ avoids each proper searchable β-invariant predicate at all sufficiently late positions. For a sequence q of arbitrary closed maps, suppose some fixed k bounds the number of distinct β-classes among **all** qᵢ zⱼ, separately at each of infinitely many j.

Then q has at most k different pointwise actions. Otherwise choose k+1 different actions. For each pair of chosen maps the predicate that they agree on input x is searchable by [testing conversion](../formal/FrontierResearch/OrdinaryLimits/Width.lean) and proper. Take j satisfying the bound beyond all those cutoffs. There are k+1 different answers there, a contradiction. This includes the degenerate case k = 0, where the premise fails.

Consequently some action recurs arbitrarily late. If q is a run, any entry with such an action is a retraction. Indeed for any x we can find a repetition beyond the cutoffs for x and P x, which gives the range and fixing conditions. If q settles, all recurring actions agree on every x. The same follows from stabilization of searchable predicates by comparing the output at each fixed x to a fixed written answer of one recurring action. With only finitely many actions the tail therefore agrees everywhere with a single entry. Reversing that entry gives a representative and the exact count. See [Width.goodRun](../formal/FrontierResearch/OrdinaryLimits/Width.lean).

This uses no equality of written programs and makes no effective selection of the entry. In particular, if there is no retraction, every run has more than k different answers at **every sufficiently late** zⱼ for each fixed k.

## 3. The ordinary limit

Let H be a function from written closed terms to written closed terms. Call H local if on each finite list there is one closed map agreeing with H modulo β. Locality on two inputs implies that H respects β. Call H a return if its values are in D and H(d) = d for every d in D.

Settlement to H gives locality by taking a common cutoff. The return conditions follow by the tests at constant arguments, using a name w with P w = d for a given datum d. Conversely let H be a local return. Keep finitely many conditions q x = H(x) on top of the ordinary finite tests. Any additional list can be met by interpolating H at the old inputs, the new inputs and their P images. The extra conditions are searchable on q since we can fix the finitely many values. No effective presentation of H is required.

Apply [the A118 self-test](finite-interpolation.md#2-asking-about-the-map-itself) at stage i with the first i+1 such conditions and the first i+1 templates. Thin to stabilize the search questions. All fixed conditions and templates are retained eventually. This is [Ground.criterion](../formal/FrontierResearch/OrdinaryLimits/Ground.lean). In the ordinary argument one may stabilize all c.e. questions by the same countable thinning.

If x = L(H(x)), then x belongs to D, so H(x) = x and L x = x. Conversely each fixed datum of L is fixed by L ∘ H. At one transposition these are precisely Z(I,I) and Z(I,δ), where δ = λx.x x. Equality would identify the diagonal with a transposition by slot recovery and exactness. For general n use [Projection.restrictedIff](../formal/FrontierResearch/Projection.lean). No normalization assumption occurs.

For a settled run a representative h must realize L ∘ H, by taking a late match beyond the cutoff at x. Conversely any realizer of L ∘ H represents the run. Applying L again recovers H itself. Thus a single closed program for H is necessary and sufficient. This is [Main.representative](../formal/FrontierResearch/OrdinaryLimits/Main.lean).

## 4. Combining two ordinary operations

Write K = λx y.x and L = λx z.z x. For any local operation U let

    e(x) = x I I I,              B x = λa b c.x,           E x = λa b c.c x,
    Wᵁ(x) = x (λw.K) x (K (U(e(x)))),              G(x) = H(Wᵁ(x)).

Every slot S satisfies S (λw.K) = K by one unfolding. Hence Wᵁ fixes every slot. Also Wᵁ(B x) = x and Wᵁ(E x) = U(x), since e(E x) = x. If H is a local return then so is G. To interpolate on a list first realize U on the e-images, then realize H on the resulting Wᵁ-images. The fixing condition uses only that data are slots. For a data-valued U we have

    G(B x) = H(x),                     G(E x) = U(x).

Thus G has a closed realizer iff both H and U do. This equivalence also works for algorithms giving output names on input names, relative to any oracle. The two formulas give necessity, and forming the terms in the definition gives sufficiency.

By §3 such G always gives a settled run under these hypotheses. If h realizes H and uᵢ tends pointwise to U, the composites h composed with W for uᵢ are themselves retractions and settle to G. Each satisfies the self-tests at every input. Thinning preserves settlement. See [Switch](../formal/FrontierResearch/OrdinaryLimits/Switch.lean), [Transfer](../formal/FrontierResearch/OrdinaryLimits/Transfer.lean) and [Main.both](../formal/FrontierResearch/OrdinaryLimits/Main.lean).

## 5. Prescribing a binary sequence

Number closed syntax effectively, starting at 1. Write μ(x) for the least index of a name equal to x. Fix a computable nondecreasing unbounded function g on positive integers with values in the natural numbers. The identity suffices here. Let R be any infinite sequence of bits, numbered from 0.

Use a [list classifier](finite-without-return.md#2-normal-generators) J on raw pairs ⟨x,t⟩ with disjoint normal numeral tags t for finite binary words and for deterministic output machines. Interpret a tag by the finite or infinite string of bits it prints. Link two pairs if their first entries are β-equal and both strings have printed the same first g(μ(x)) bits. Use ordinary β-equality as well, even for tags not printing that many bits.

These links are c.e. Search for a common written name of the first entries, with index m, and matching printed prefixes of length g(m). Necessity uses μ(x) ≤ m and monotonicity. Sufficiency uses a least name. A length of zero requires no bits. The links with equality already give an equivalence on classes, since a long enough prefix, when present, is unique, and projections recover the first entry and the tag. Nothing else is identified. We can enumerate pairs with harmless repetitions. Denote the label by J(x,t).

For a finite word v let [v] be its tag. Define

    fᴿ(x) = J(x,[R restricted to the first g(μ(x)) bits]),
    d(y) = Z(⟨y,I⟩,Ω),                 Uᴿ(x) = d(fᴿ(x)).

Here d(y) denotes a single datum in the set D. Its raw pair has an abstraction as first entry and a zero as second entry. It is outside the diagonal and every exceptional transposition. Thus equality d(y) = d(y′) implies y = y′ by slot recovery, the singleton ordinary block and projection. Each such datum is different from its reversal. These facts require exactness only on the prescribed raw pairs.

For each s the map x ↦ d(J(x,[the first s bits of R])) is closed. Its value equals Uᴿ(x) for all sufficiently large s, proving locality. An oracle computing R computes output names by using g(m) bits for the supplied index m of x. If R is computable, a single tag of a machine printing R realizes the required choice inside J. This gives one closed realizer.

Conversely an oracle giving any correct output names for Uᴿ computes R. For bit k choose b ≥ 1 with g(b) > k. Use 2b+1 distinct normal numerals x with known indices mₓ. For each x search all words v of length max(k+1,g(mₓ)) for a β-proof that d(J(x,[v])) equals the oracle answer. All searches terminate, as the true initial segment works. By injectivity and the kernel, the recovered word is correct at bit k whenever μ(x) ≥ b. Fewer than b of the probes can have smaller least names. Take the majority. This uses no λ-decoder for d and no algorithm computing μ.

By §4, for any local return H there are settled runs whose ordinary limits admit an oracle for output names exactly when that oracle computes names for H and computes R. A closed representative exists for the constructed run iff H has a closed realizer and R is computable. Applying or undoing reversal makes no difference to either test. Taking a noncomputable R proves the claimed failure of representation **given any one settled run**.

## 6. An arbitrarily slow unbounded allowance

Suppose h is a closed retraction. Let b be any computable nondecreasing unbounded function on the positive integers with nonnegative integer values. Choose a computable strictly increasing majorant M(n) of the written indices of e(x) over the first n written inputs x. Set

    g(j) = b(min{n ≥ 1 | M(n) ≥ j}).

This g is computable, nondecreasing and unbounded. Use a least name of x in the estimate μ(e(x)) ≤ M(μ(x)). Then g(μ(e(x))) ≤ b(μ(x)).

Let R be the halting set in binary. At each stage s make a machine tag printing its entire computable approximation obtained by allowing s steps for each computation. Each bit changes at most once. Use that tag in place of the word in §5 to define a closed uₛ. The sequence is computable and settles pointwise to Uᴿ. At x, the term uₛ(e(x)) changes class at most g(μ(e(x))) times since all its later bits are irrelevant to equality. The closed retractions obtained by composing h with W for uₛ, and their reversals, therefore change at most b(μ(x)) times at x. All the reversed operators have the exact fixed classes. Yet there is no single representative by §5.

For stabilization use a **strictly increasing** subsequence, choosing each index from the current infinite set above the preceding index and the stage number. This preserves the change bound. We make no claim of computable thinning. A uniform finite bound on changes would imply a uniform bound on different values and so would suffice by §2.

## 7. A further distinction about computability

The [computable local operation f with no closed realizer](finite-without-return.md#5-a-computable-local-operation-with-no-closed-realizer) can also appear as an exposed coordinate. Given a local return H consider the external operation

    T(z) = ⟨L(H(π₁ z)), f(π₁ z)⟩.

It is local by interpolation on the projected inputs. Its fixed classes correspond bijectively to those of L ∘ H by x ↦ ⟨x,f(x)⟩ and first projection. Indeed a fixed term is equal to the indicated pair by the defining equation, without any η-law for arbitrary inputs. A closed realizer would give one for f by applying it to ⟨x,I⟩ and taking the second projection. If H has computable output names then T does as well. If H is closed-realizable the computable approximants of f give closed approximants of T with exactly the same **number** of fixed classes at each stage. Their second coordinates may change.

This last construction changes the operator. We cannot infer failure of closed realization for d ∘ f merely from injectivity of d. A closed decoder is a stronger requirement. In particular we have no example here of an exact C with finite coverage but no retraction. Can one force a uniform bound at infinitely many common zeros for **some** successful run, or can one find a failed finite test for every exact C?
