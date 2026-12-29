# How many parameters witness a failed lift?

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145657473) · [Plan](tail-plan.md) · [First lift](universal.md) · [Lean inputs](Parameters.md)

## Answer

If even one class disappears, every proposed closed continuation through it must fail at a whole copy of the closed β-classes. The copy is given by a closed term. The bad parameters can all be chosen to satisfy the second equation of the lift exactly. For distinct constant proposals the resulting copies are disjoint.

The statement is conditional on a loss. The proof does not exhibit one. A separate [necessary condition](permanent.md) rules out a loss when the old value can avoid certain subterms.

## Construction and quantifiers

Use Church pairs ⟨x,y⟩ = λp.p x y, with projections L and R, and allow every closed input. Equality is pure β. For a closed binary V and marker k write S(V k) for all closed z with V k z = z, up to β. As in [the earlier construction](universal.md), use a literal C021 list J whose block consists of the accepted packets. Freeze the tag at base = ⟨e₀,⟨I,I⟩⟩. The second test always passes at this tag. Set

    C(h,X) = J ⟨base,⟨h,X⟩⟩,       k = C(I,I).

C is a unary operation on pairs. It identifies exactly equal frames and pairs of fixed frames, so C(h,X) = k iff h X = X. The list and k are chosen before V. By ordinary self-application form a closed H satisfying

    H X = ⟨ V (R X) (L X), C(H,X) ⟩.                                (1)

Here the first component is allowed to read the second. The earlier survival argument no longer applies.

## The exact residual test

Suppose H X = X. Then R X = k by (1) and the forward marker law. Projecting again gives V k (L X) = L X and substituting in (1) gives X = ⟨L X,k⟩. These steps do not assume that the given X is syntactically a pair. Conversely for any z fixed by V k,

    H ⟨z,k⟩ = ⟨z,k⟩     iff     C(H,⟨z,k⟩) = k.                       (2)

The marker law alone just repeats the same assertion. Self-application to H ensures at least one projection lifts. The resulting injection gives 1 ≤ |S(H)| ≤ |S(V k)|. In fact H is injective on all closed classes. Equality of two outputs forces equal second components. Either the inputs were equal or both were fixed, which again makes them equal. If V k has two fixed classes the bound allows either one or two for H.

## A family of residual equations

Let s be any closed term. It need not be a solution at every input or even at k. Consider the equation

    w = C(H,⟨s w,w⟩).                                                 (3)

It has at least one closed solution. At any such solution we have H ⟨s w,w⟩ = ⟨V w (s w),w⟩. Thus if V w (s w) = s w there, (1) gives a fixed pair, and w = k. In particular every closed section satisfying V w (s w) = s w for all w lifts at k. The same holds for any choice obtained by applying a single fixed-point combinator to each row. This does not account for arbitrary solutions of V k.

Now suppose H ⟨s k,k⟩ ≠ ⟨s k,k⟩. We do not assume there are only finitely many solutions of H. Every packet

    A(w) = ⟨base,⟨H,⟨s w,w⟩⟩⟩

is outside the block. Indeed acceptance would imply that ⟨s w,w⟩ is fixed, hence w = k, contradicting the miss. Every solution of (3) must therefore satisfy V w (s w) ≠ s w. When s k is fixed by V k this excludes w = k itself.

## Why one closed program gives all the witnesses

Write J̄(t) for the literal abstraction after the first classifier contraction. The outer lambda is important. With the indicated occurrences substituted literally set

    M(x) = J̄(A(x)),            U = λr t.M(r r t),            B = U U.

For every closed t, B t reduces in two head steps to M(B t), hence solves (3). Suppose t,u are inequivalent and choose a common reduct W of B t and B u of least node count, if one exists. On each side either the endpoint still ends in a reduct of its tag, or M at the original call reduces to that very endpoint. The alternatives follow by exposing each of the two weak-head steps in sequence. Reductions under the pending lambdas are allowed. Two pending endpoints would equate the tags by a common reduct. One pending and one exposed would equate an application with an abstraction. Consequently both are exposed.

The literal packets A(B t), A(B u) differ because their last arguments differ syntactically. Apply [C021](../../research/claims/C021.md) to the exposed outputs meeting at W. The first edge leaving the first packet cannot go to a printed endpoint, since any such meeting would imply acceptance. Thus the packets themselves have a common reduct of strictly smaller size. Projecting through the right children of the three Church pairs gives a smaller common reduct of B t and B u. At each pair only the two components can reduce. This contradicts minimality. The argument does not restrict t or u to normal terms. It proves injectivity of B on all closed β-classes.

For a second proposal r with y solving y = C(H,⟨r y,y⟩), if w = y in (3), the exact kernel and the first packet's nonacceptance give s w = r y. Taking s and r constant at different classes therefore gives disjoint sets of parameters, even when only the first of the two lifts is known to fail.

## Where the witnesses go under iteration

Each pair X = ⟨s w,w⟩ in (3) for a missed proposal is outside the entire range of H. Otherwise H Y = X gives C(H,Y) = w = C(H,X). As X is not fixed, the exact kernel gives Y = X, a contradiction. Also every pair ⟨z,k⟩ in the range of H is fixed. Indeed its preimage Y satisfies C(H,Y) = k, so Y is fixed and hence equals the given pair.

Injectivity of H now gives a stronger separation. For any two of these starting pairs X,Y, equality of Hⁱ X and Hʲ Y lets us cancel the shorter prefix. A positive remainder would give a predecessor to one of the starting pairs. Thus i = j and X = Y. Applying this to w = B t gives pairwise disjoint nonrepeating forward paths indexed by all closed β-classes. These starting pairs have **no** backward history even one step long. The result complements [C029](../../research/claims/C029.md), which concerns complete histories in a different part of a candidate operator.

## Scope

[The fixed-point choice problem at its own parameter](../resolution/own-row.md) constrains effective choices at a diagonal row. Here the surviving parameter is fixed before the input family. Even the second equation alone for a missed proposal forces a definable injection into the parameters where the first fails. The obstruction is stronger than the absence of an everywhere-valid section. The argument concerns parameters of V. The bad parameters are not new solutions of H. It gives no unconditional example of a loss or count in the original problem.
