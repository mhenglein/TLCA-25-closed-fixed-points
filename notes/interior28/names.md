# Which algorithms can range over the operators fixing two points?

28 December 2026 · [Plan](names-plan.md) · [Lean evidence](BinderHead2.md) · [Independent tests](../../reviews/interior28/names.md) · [Replay](names-replay.md)

All equalities are β. Use two distinct closed classes a,b. Write M for the set of closed operators H with H a = a and H b = b. The identity I belongs. Names consist of an operator and two finite proofs. Equality of names here means β equality of the **operators**. Validity of a certificate in a fixed proof calculus is decidable. One may index the valid names in an effective list with repetitions, or replace invalid names by a fixed certificate for I.

## 1. Why this could solve a counting problem

A numbering is precomplete if each partial computable function into its names has a total computable replacement agreeing in the quotient wherever the original function returns a name. Such a numbering has the fixed point property for every total computable operation g on names. Indeed totalize the partial diagonal d(e) that runs program e on e and take an index k for the total program e ↦ g(totalizer(e)). Then the output of the totalizer at k represents the same class as g of that output.

If this holds on M, take any F in M. The operation H ↦ λx.F(H x) is effective, using the given proofs to obtain the output certificates. Its fixed point supplies H in M with H x = F(H x) for every closed x. The range of H contains a,b, so the [range theorem](../../sources/README.md) gives infinitely many fixed classes of F. Even without general precompleteness this single operation suffices. The last implication also follows by the [finite cover argument](returns.md) applied to the full input numbering and the preimages of a proposed finite list.

This is a sufficient condition. When M is nontrivial, two different obstructions apply.

## 2. A closed parametrization fails even with one anchor

**Theorem.** Suppose C is closed and C r a = a for every closed r. If C w fixes both Ω and I for just one closed w, then C r = I as operators for every closed r. Here δ = λx.x x and Ω = δ δ.

First, a closed F fixing Ω and any b ≠ Ω equals I. Call a term a zero if it has no abstraction reduct. A zero F cannot fix Ω. Any reduct of F Ω retains its application and has right child Ω by rigidity, whereas the right child of Ω itself is δ. By confluence F reduces to λx.t. Project a reduction t[Ω/x] →* Ω back into t. The only internal step of Ω is an exact loop and a marked copy cannot give an abstraction for a crossing step. The result is a reduct u of t with u[Ω/x] literally Ω. It is x or the literal Ω, since each proper subterm of Ω is normal. In the latter case F b = Ω, impossible. The former gives F = I without η. In particular M(Ω,b) is a singleton, so its numbering is trivially precomplete.

Now use p(r,x) = C r x at two free variables. At w, the [two probes](../../research/claims/C012.md) give p(w,x) →* x. Project back across the substitution of w. In p(r,x) one can reach x itself or a spine headed by r. To see the dichotomy, mark the substituted copies of w and hide an entire application spine whenever its operator is hidden. Steps in a hidden spine, including crossing contractions, stay hidden. Other steps project to open steps. At the final free x the only alternative to the actual x is a hidden head. The [Lean test](BinderHead2.md) uses the mask relation to implement this projection.

The r-headed case would let p(r,a) be any closed y by supplying r as a constant of the displayed arity returning y, contradicting preservation of a. Thus p(r,x) →* x. Each C r fixes Ω and I and hence equals I by the first paragraph. In particular **no closed program on all closed inputs can parametrize a nontrivial M surjectively**, even if one asks only for the identity action at one parameter.

Access to syntax is different. A total computable operation on closed syntax respecting β, onto M and supplying proofs, would transfer precompleteness. To lift a partial output, search in parallel for a preimage by enumerating β-conversions. Totalize the partial lift in the ambient [closed numbering](../periodic-open.md), then apply the operation. Ordinary enumeration of M lacks the β-respect requirement. The closed program obstruction alone cannot rule out every such algorithm.

## 3. Two ways to give a fixed-point-free operation on names

These maps need only produce valid names different in the quotient from their inputs. The following two are even constant on each input class. Neither argument asserts that one can uniformly detect its hypotheses from a,b.

* If M contains a zero Z, there is at most one such class. At a shared fixed point a, equality Z a = Z′ a for zeros forces Z = Z′ by joining the left children of the permanent applications. Fix a name for Z. Search in parallel for H = Z and for an abstraction reduct of H. In the first case return I, in the second return Z. The searches are disjoint by confluence and exhaustive by uniqueness. This is the [independent test](../../reviews/interior28/names.md).
* Suppose M is nontrivial and one anchor, say a, has an abstraction reduct. Test equality H = I against the following positive predicate on H x at a fresh variable x. It has a reduct which is an abstraction or a nonempty application spine headed by x. These two alternatives to identity persist under reduction and cannot join x. Conversely H a has an abstraction reduct by confluence. Projecting across a as in §2 shows that H x reaches an abstraction or an x-headed spine, now including the empty spine x. In the empty case H = I by §2. Thus the two searches cover all names. Return a fixed nonidentity member on I, and I otherwise.

[Lean](BinderHead2.md) checks zero uniqueness, the exact identity conclusion, the family argument and both directions of the second head test. The computability deductions are ordinary proofs.

## 4. A necessary infinite family in the remaining precomplete case

Suppose M is nontrivial and precomplete. Both anchors are zeros and every member has an abstraction reduct. There is a computable sequence of names of pairwise distinct Hᵢ in M for which **Hᵢ x never reaches an abstraction or a variable head** at fresh x. This includes the bare variable. In contrast each Hᵢ itself reaches an abstraction.

First obtain one such D. Otherwise the two positive tests in the second bullet of §3 already cover M, giving the same contradiction. Fix names for D and I. For the simultaneous sequence, use the [numerical self-reference construction](returns.md#4-all-distinct-entries-simultaneously-on-infinitely-many-inputs) on M. Search for a positive violation at any index, ordering all finite successes deterministically.

* If Hᵢ x reaches a head of either kind, prescribe D at i.
* If Hᵢ = Hⱼ for i ≠ j, prescribe D at i and I at j.

Use I as the default output elsewhere on success. Formally, totalize the partial procedure on (e,i) which does this search using program e for the sequence. Apply the numerical recursion theorem to obtain e computing i ↦ totalizer(e,i). This is a total sequence of names even in the absence of a success. The first success contradicts its own prescribed values. In particular no nontrivial finite M is precomplete.

There is a useful shape check. For a closed zero y let its depth be the number of permanent applications on the left spine before a root-active head, possibly infinite. Depth zero means root-active. Use the [display test](../resolution/root-cover.md#2-from-a-collision-to-two-projections) and confluence at the two children of each permanent application. These make the depth β invariant. An open term with no abstraction or variable head reduct has this same depth at **every** filling. Indeed weak head computation never reaches a binder at the root or a free head. An infinite sequence of root contractions replays unchanged at every filling. If there are only finitely many root contractions, the remaining computation runs inside the operator of a permanent application. That operator again has no abstraction or variable head reduct, since either would force a further root contraction or a free head. Repeating proves invariance of each finite depth test, including when there are infinitely many permanent applications.

It follows from Hᵢ a = a and Hᵢ b = b that both anchors have the same depth. More generally, if two closed zeros have **different** depths then M consists of I alone. A member H cannot reach an abstraction at H x, and divergence without a variable head was just excluded. A head x with k positive arguments would add k to the finite depth of at least one of the two zeros. Thus H x reaches x, giving H = I by §2. This last display argument is ordinary, separate from the Lean tests.

## 5. Boundary

The singleton of §2 works for any second point, even when both depths are zero. Equal depth by itself gives no precompleteness assertion. The remaining possible nontrivial cases have only abstraction-reaching operators and two zero anchors of equal depth. In particular two root-active anchors are still allowed. Even failure for the numbering of operators leaves open the [weaker question](returns.md#5-what-is-missing) modulo the observations of one row. Can an operation defined on that smaller quotient supply a fixed class for left composition by F?
