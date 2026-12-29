# A proposed encoding that covers every input

28 December 2026 · E28 · [revised test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8143766184) · [problem](../../research/problem.md)

## Target

The [earlier list action](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8142400688) implements the desired operation on codes but has infinitely many extra fixed classes outside. Here we exchange the exact kernel on arbitrary inputs for **every output being a code**. Use finite closed terms modulo β. We give an ordinary construction under the [C021](../../research/claims/C021.md) classifier theorem and the [syntax totalizer](../../research/approaches/A019.md#a-general-waiting-argument). We do not settle the number of fixed codes for this installation.

## One installation

Let T x = λf.f (x (λv.f v)), A be Curry, B = Y₁, D the remaining T-fixed classes other than A including B. Use the [previous c.e. presentation of D](../readings27/codes.md#1-the-proposed-two-class-carrier). Use disjoint tags a(x) = ⟨I,x⟩ and b(x) = ⟨λu v.u,x⟩ with Church pairs. Both constructors reflect equality by projection and the tags are β-distinct.

For one C021 list J define the two closed terms

    C x = J(a(x)),             H z = J(b(z)).

Generate exactly the following links up to reflexive fillers. Variables indexing the last two rows run over **every literal closed text**.

    a(d)       — a(B)          d in D
    b(C x)     — a(T x)        all x
    b(z)       — a(W_z)        all z

The closed term W_z waits for a finite certificate z = C x for some closed x. Dovetail all witnesses in a fixed order, taking the first, and return T x then. If none exists W_z has no abstraction reduct. A concrete way to secure this last condition is the second concurrent search of A019. If the waiting text itself is seen to reduce to an abstraction, return Ω. This event cannot win by confluence. Thus failure to find a code forces a zero. The term is indexed by the **text** of z. There is no operation quoting a run-time argument.

Here are details on fixing the circular syntax. Use an ordinary machine index e with disjoint numerical addresses for a link endpoint and a wait. From a proposed e write W_z as the totalizer text for its wait address and compile J via a fixed λ program taking e and a numeral, running the corresponding machine for an endpoint and evaluating the returned closed syntax. Use even and odd addresses of each row for the two endpoints, as in the [tagged construction](../represented-actions.md#literal-list). Concretely take t₀ = 0, s = successor twice and d = successor on Church numerals. E uses a universal machine on numerals followed by the closed syntax evaluator of [Common output](../resolution/common-output.md#1-a-single-term). The endpoint instructions always halt and return syntax using this J or the designated totalizer text where needed. Cycle over the three row kinds and all candidate data, using bounded certificates for the first kind and a reflexive a(B) filler on failure. Only the wait instructions have unbounded searches. The numerical recursion theorem applied once gives e computing these instructions with the very same syntax. A proof checked in a wait refers to the resulting C. No prediction of the answers is used.

## What is forced

Write x K y for C x = C y. Every d in D has the same code. Every H(C x) equals C(T x). **For each closed z, H z = C(W_z)** by the row for that spelling, including when W_z never answers its search. Hence the image of H is contained in the image of C, so all H-fixed terms are codes. In particular this removes *every* off-image fixed point. It gives no closed uniform selector z ↦ W_z. Both C A and C B are fixed. Their separation has to be proved for this list.

## Accounting for the additional identifications

Let U join W_z to W_z′ when z = z′ and this common class lies outside the image of C. These are pairs of zeros. The description uses a negative predicate only for analysis. No program enumerates that complement. Then

    K = equivalence closure of (D × D) ∪ U ∪ {(T x,T y) | x K y}.         (*)

This is an equation satisfied by the actual kernel. There is no claim of a least solution.

For the forward inclusion take a finite [C021 path](../../research/claims/C021.md) between two a-packets. Distinct tags cannot join. Every b-packet visit lies between two a-packets. If the b-argument is not a code, both neighboring readers are waits in U. If it is a code, every neighbor is T x with C x that same code, either directly or by the successful wait. Two such readers are related by the final set on the right. Edges staying among a-packets are equalities or the D links. Conversely the D edges are printed, U uses two prints meeting at the same b-packet and the last set follows by applying H to the two equal codes. Equivalence closure preserves the implication.

## A necessary depth condition for every fixed code

Let Lₙ be the image of Tⁿ on all closed classes, with L₀ everything. Each Lₙ is K-saturated. Here is the full induction. For any x,

    T x = λf.f (x (λv.f v)),
    T² x = λf.f (f (x (λv.f v))).

Hence T is injective on L₁. If T² x = T² y, confluence under the binder and cancellation of the common free head twice give T x = T y. If z is a zero, T z is **outside L₂**. Its inner z (λv.f v) cannot acquire the head variable f, while the corresponding term of T² y has that head already. Indeed z remains closed with no abstraction reduct, and the application cannot contract at its root.

For n = 1, all D and T edges in (*) lie in L₁, all U edges outside. Suppose Lₙ is saturated for some n ≥ 1. In testing Lₙ₊₁ the D and U edges are again settled. For a T edge from T x to T y with x K y and x ≠ y, start a path in (*) at x. If x is outside L₁, every nontrivial edge on that path is in U by saturation. Then both x,y are zeros and neither T x nor T y is in L₂. Otherwise both x,y lie in L₁. For such an x, T x lies in Lₙ₊₁ exactly if x lies in Lₙ, by injectivity on L₁. Apply the induction hypothesis to x,y. This proves saturation at every finite n.

If C x is H-fixed then x K T x, hence x K Tⁿ x for every n by the action. Thus **every representative x of every fixed code lies in all Lₙ**. In the intersection L, T is bijective. Each element has a predecessor in L₁ by membership in L₂. This predecessor is unique there. Membership in each Lₙ₊₁ shows that the same predecessor lies in each Lₙ for n ≥ 1. This gives a complete two-sided orbit of genuine readers. A code is fixed exactly when one such orbit is sent to that single code. The same-code assertion needs the cancellation argument below, since the finite-depth calculation alone supplies only the orbit. All periodicity here is equality of terms modulo β, not a comparison of finite views.

## Where the proof stops

On L the U edges disappear, but the last term of (*) can refer to the same question one step earlier forever. In particular both C A = C B and its negation are consistent with that part of (*) alone. Any nonconstant orbit collapsed into one new class could also produce another fixed code. To prove exactly two it suffices to show C A ≠ C B and that every collapsed orbit in L has code C A or C B. It is not necessary to separate every nonfixed pair.

The unmodified tagged representation does not print all b-packets. Its argument from an unlisted outside term cannot simply be repeated. Conversely an equality involving W_z can be proved by reductions which never expose the answer of the wait. Treating every such equality as a prior completed search would assume the descent needed for separation. A first test is to track the first exposed T layer in a single C021 path when the wait on the opposite side has not yet been activated.

## Stronger check on the whole preceding layer

[Depth](Depth.md) gives another proof of the history assertion and a cancellation result. In the proof, Z denotes any zero. A path can use a fixed edge with equal codes, a pair of zeros, or a step T u to T v where u K v. This overapproximation is used only in the forward direction. If u is outside L₁ and is not a zero, its only paths are trivial.

Suppose u is in L₁ and T u K y. Carry a predecessor along the path starting at T u. At each position it belongs to L₁ and has code C u. At a fixed edge use the fixed endpoints themselves, with uniqueness in L₁ on the incoming side. A zero edge is impossible. At a step T a to T b, if a belongs to L₁ so does b and the incoming predecessor is a. Otherwise a cannot be a zero since T a belongs to L₂. Its path to b must therefore be trivial, so keep the preceding predecessor unchanged. This proves `liftPath`.

Consequently T x K T y for x,y in L₁ implies x K y. Both H² z and H² w are codes of elements of L₁. So H³ z = H³ w implies H² z = H² w. If H(C x) = C x, then x is in L₁ and T x K x. Applying the path result produces a predecessor of x with the same code. Iterate to get the full history in that one fibre, as checked by `history`. The finite-depth argument above can also recover the same-code assertion by using this cancellation at the unique preceding point.

The [injective transformation](../../research/claims/C010.md) shows why even injectivity everywhere would not alone solve the counting problem. The value here is the condition on *every* representative of a fixed code in this particular attempt.

## Control with a retained final argument

One can force a measurable failure of the original kernel without adding a single off-image fixed class. Keep all three rows and change the wait to W_z = M_z n_z. Here n_z is an injective Church numeral for the literal spelling. Run the same construction at the revised syntax. On finding z = C x have M_z return λr.T x with r unused. The second search is for an abstraction reduct of M_z itself, with Ω on success as before. Thus the active waits still return T x. At an omitted input M_z is a zero, so W_z is a zero. All the preceding conclusions apply to this variant at its own C and H.

Every C output is represented by the single list abstraction. Take any z equal to Ω, for example Iⁿ Ω with n varying over the naturals. These inputs are omitted and the corresponding W_z are pairwise β-distinct. In a join the final numeral cannot be lost, since its operator has no abstraction reduct. Yet all the waits here are identified by K through the equal b-packets. They are zeros, whereas a T-fixed reader has an abstraction reduct. Hence this installation definitely violates the original thin-kernel condition. It does so on infinitely many classes which **cannot** represent a fixed code.

More precisely, for z outside the image, H z has a representative W_z as a code input outside L₁. If H z = H z′, then z′ cannot be a code, since H of any code has a representative in L₁ and L₁ is saturated. The path in (*) between W_z and W_z′ lies outside L₁ and can only use U and equalities. Two omitted waits which are β-equal have the same literal index by the numeral argument. Each U edge is between spellings of the same β-class. Therefore z = z′. This shows that the update itself is injective at all omitted inputs of this variant. The argument does not give injectivity of C there.

## The wait compiler after review

The [independent review](../../reviews/codes28/list.md) asks for the precise guard. Encode closed terms by de Bruijn syntax and use a computable pairing with disjoint address tags, decoding invalid term indices as I. Fix h,s as in [the search supplement](escape.md#precision-after-the-independent-objections). Given index e, write Eₑ to simulate e at an endpoint address and evaluate the returned syntax on numerals. From it write Jₑ, Cₑ literally. Put M(e,z) = h(s(e,wait(z))). For the first installation W(e,z) is M(e,z). For the control W(e,z) is M(e,z) applied to the numeral for the spelling of z. Use a separate recursion theorem instance for each.

For proposed e implement one partial computable function of the following address.

* At endpoint 2k or 2k+1 compute the left or right endpoint of row k. Interleave the three sets of indices by k modulo 3. In the first stream enumerate all candidate tuples of d and the three finite β certificates in the [definition of the default set](../readings27/codes.md#1-the-proposed-two-class-carrier). On failure use the reflexive filler at both ends. In the other two streams the quotient of k by 3 indexes the literal text x or z. Write the two printed texts by finite substitution using Cₑ and W(e,z). Return the requested text. In particular do not run the wait machine here.
* At wait(z), enumerate candidate certificates in increasing bit length, then lexicographically, alternating one candidate of each kind. First test a closed x and a finite β chain from z to Cₑ x. On success return the syntax T x (respectively λr.T x in the control). Second test a finite reduction of M(e,z) to an abstraction. On success return Ω. Each verification is finite. Without success this computation runs forever. A β chain may use expansions. The second test uses forward contractions alone.

Choose the numerical fixed point e for that function. The λ program Eₑ at a numeral is β-equal to the prescribed endpoint because the endpoint algorithm halts, including when a returned expression diverges. Only this equality is needed to apply C021. If the second test at a wait ever won, the totalizer equation would make M(e,z) equal to Ω despite an abstraction reduct, contrary to confluence. If there is a certificate of the first kind it is reached in finitely many checks unless an earlier such certificate already won. Either gives the stated result for **some** x at that same code. Otherwise no test wins and there can be no abstraction reduct, since its finite proof would have been tested. Convertible z spellings can yield different winning x. In the path argument the only comparison needed is C x = z = z′ = C x′. This does not assert equality of x and x′.

## Why the kernel equation alone cannot decide separation

Freeze the actual edge set U and consider (*) just as an equation in a relation. Let R be the equivalence generated by D × D and all (Tⁿ u,Tⁿ v) with u U v and n ≥ 0. T preserves R by construction. The right side of (*) at R contains the generators at depth zero and all later generators by one T step, so it equals R. Every U endpoint is a zero. The calculation T z outside L₂ and injectivity on L₁ imply Tⁿ z outside Lₙ₊₁ by induction for n ≥ 1. Thus the endpoints at all finite depths miss the fixed classes of T. In particular R separates A and B. Adjoin (A,B) to the generators. The resulting equivalence also solves (*), because T fixes both and the added pair is supplied by its own T step. Only the second relation identifies them. This is a control on the abstract equation with U held fixed. No second realization of the installed list is inferred.
