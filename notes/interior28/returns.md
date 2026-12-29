# Finite lists of observations force periodic families

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8150329324) · [Setup and genuine example](retract.md) · [Lean](Local.md) · [Replay](replay.md)

Which hypotheses on a single row would already force infinitely many fixed points? A single invariant observed image suffices. For a finite union there is a uniform finite action, with each cycle of that action realized on infinitely many disjoint cycles of the *same* length. For a precomplete subset of a finite union the answer is more restrictive.

All equations here mean β on closed inputs. Use the simultaneous [path projections](../resolution/path-retracts.md#1-statement) for a finite set S of fixed anchors. Let Rᵢ = Hᵢ Pᵢ in composition notation, allowing independent labels and times in the Pᵢ. The subscript now indexes an entry in the list. Each Hᵢ must fix at least two members of S. Anchor pairs may differ. Neither injectivity of F nor the optional phase disjointness is assumed unless stated explicitly.

## 1. One return

For all n ≥ 0,

    Rᵢ Fⁿ Rⱼ = Rᵢ.                                                      (1)

Indeed Fⁿ Hⱼ fixes the same two anchors as Hⱼ. Read it back with Pᵢ and then apply Hᵢ. In particular Rᵢ² = Rᵢ. Its range Aᵢ consists exactly of the points it fixes. Each Aᵢ misses S and contains a copy of the full quotient by reading back on tagged inputs.

If y and Fⁿ y both lie in Aᵢ then

    Fⁿ y = Rᵢ Fⁿ y = Rᵢ Fⁿ Rᵢ y = Rᵢ y = y.                            (2)

Thus any F-invariant subset of a single Aᵢ is fixed pointwise. Invariance of a whole Aᵢ gives infinitely many fixed classes. If each of x,F x,…,Fᵐ x belongs to some one of m specified ranges, there is a repeat among those m+1 values. For injective F cancel the common prefix to get a positive period ≤ m at x. These last assertions need only the individual laws with i = j. [Lean](Local.md) checks them starting with the individual readback hypotheses. It makes no use of computability.

For a fixed label, one entry may use an operation of several variables evaluated at finitely many phases of **one common input**. Given a nonempty list of phases t₁,…,tₖ, take t = min tⱼ. Then

    H(P(t₁) x,…,P(tₖ) x) = G(P(t) x),     G z = H(F^(t₁−t) z,…,F^(tₖ−t) z).

If H fixes two anchors on the diagonal, G fixes them too. This argument works for negative as well as positive phases. Independent payloads need a separate argument.

## 2. A finite cover on a precomplete domain

Suppose a precomplete numbering ν has a finite cover by classes of names C₁,…,Cₘ. Each Cᵢ is c.e. and saturated for equality under ν. One of them covers the entire domain. Otherwise choose a name outside each Cᵢ and store all m choices. On input e, wait for an enumeration putting e into some Cᵢ and return that outsider. This is a total computable operation without a fixed point modulo ν, contrary to the [diagonal argument](retract.md#no-invariant-retract-on-the-raw-union). There is no need for the operation to preserve equality of names.

Apply this to a nonempty F-invariant subset Y of the union of m ranges. Suppose Y has a precomplete numbering with an effective presentation by closed terms, so that the tests Rᵢ y = y are c.e. on its names. Then Y is contained in **one** Aᵢ. By (2) each member of Y is F-fixed. In particular, if Y has two distinct classes, it must be infinite. Indeed a finite Y would be covered by finitely many c.e. singleton classes. For an image of a closed program the input numbering is precomplete as in the [example](retract.md#a-genuine-example-on-the-generated-set). If S exhausts the fixed classes there can be no such nonempty Y.

## 3. A finite action on full images

Now suppose the entire union A of m ≥ 1 full ranges is F-invariant. No precompleteness of A is needed. Identify entries that agree on all closed inputs. This leaves exactly the distinct ranges, since equal ranges imply Rᵢ Rⱼ = Rⱼ by idempotence and (1) gives Rᵢ Rⱼ = Rᵢ.

For each i there is one j such that

    F(Rᵢ x) = Rⱼ x     for every closed x.                               (3)

For each x, F(Rᵢ x) belongs to some Aⱼ. Then Rⱼ fixes this output, so (1) gives (3) at that x. For fixed i these m equality tests are a finite c.e. saturated cover of the precomplete numbering of **all closed terms**. Section 2 yields a single j. This step does not use any uniform lifting from equality on closed terms to equality at a free variable.

Consequently F acts by a self-map σ on the distinct entries. For injective F this is a permutation by cancellation. Regardless of injectivity there is at least one cycle. If σ fixes an entry then S(F) is infinite by §1. If S exhausts S(F) and is finite, **every** cycle of σ has length at least two.

## 4. All distinct entries simultaneously, on infinitely many inputs

Here is a stronger separation than the existence of an input distinguishing two entries. There are computably listed closed terms x₀,x₁,… such that

    Rᵢ xₚ = Rⱼ x_q    iff    i = j and p = q,                             (4)

where i,j range over the distinct entries. The list is computable given finite nonuniform choices. It is not asserted that the equivalence classes of programs or the choices can be found from the initial syntax alone.

For each i ≠ j fix a witness uᵢⱼ of disagreement on a closed input. Take a,b distinct in S. Then Rᵢ a ≠ Rⱼ b for all entries by applying any one P and using its separation on S. Construct the terms together by numerical self-reference. Search the actual terms at these indices for a finite proof of a violation of (4). Use a common deterministic order so all calls see the same first success.

* If the input numbers agree, the two entries differ. Make that input return uᵢⱼ.
* If the numbers differ, return a on the first input and b on the second.

Other inputs may return a on success. More explicitly, totalize the following partial algorithm on pairs (e,p) by the closed β numbering. Use e as an index of the total sequence of closed texts, search using that sequence, and return the indicated text for p on success. Take a recursion-theorem index for the total program p ↦ totalizer(e,p), with e its own index. This gives the actual xₚ even if no test succeeds. Each proposed first success contradicts its own equality. The only parameter tests are on natural numbers, with no procedure for deciding inequivalence of arbitrary terms. This is the same [closed-term totalizer](../periodic-open.md#why-the-indices-cannot-be-chosen-effectively) used in the power tests.

Equations (3) and (4) realize the whole finite directed graph of σ on each of infinitely many disjoint sets of actual closed classes. They give infinitely many cycles of each length that occurs in σ, with exact least period. They do not classify points of A arising at other inputs. Special inputs might identify some entries.

## 5. What is missing

The raw phase union of [the example](retract.md) cannot be covered by finitely many Aᵢ since it contains a nonrepeating orbit. Closing a single row under unrestricted operations may require countably many. Precompleteness has no general finite-subcover property for countable c.e. covers. The closed classes themselves are a countable union of c.e. singleton classes. An effective procedure giving an outsider for each proper member would restore the diagonal argument, but such a procedure needs proof.

A precise sufficient condition for the full question would be precompleteness of the numbering of programs H fixing a,b by syntax with proofs, modulo agreement of H P on all closed inputs for one chosen P. Composition on the left by F has a computable action on these names. Its fixed point would make H P a pointwise fixed observed image. This is a test of the **observation programs**, not precompleteness of just their output set. Neither the finite-list theorem nor the example proves that condition. A proper cycle, even an infinite family of proper cycles of one length, does not increase the count of fixed classes.
