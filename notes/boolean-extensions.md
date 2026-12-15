# Counting fixed points in proper extensions

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739750840) · [Two closures](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739792507) · [Exhaustion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739831002) · [Cancellation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739938481) · [Criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740082687) · [One equation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740314147) · [Review](../reviews/boolean-extensions.md)

[Q001](../research/problem.md) concerns **pure β**. [A018](../research/approaches/A018.md) gives many solutions after adding equations. Can these extensions give a test in both directions? We obtain such a test. The extra requirement on a theory is that one function still cancels and its closed term algebra cannot be split as a product. The proof also works when the original fixed points have identical weak head trees or are unsolvable.

## 1. Result

Write S_R(H) for the classes of closed terms x with H x = x in a theory R. All syntax is ordinary finite untyped λ-syntax. Throughout, a theory is a λ-theory containing β, with no additional constants. An extension is proper here if strictly stronger than β and consistent. We use **directly indecomposable** for the closed term algebra with application and its named constants, meaning that it is not isomorphic to a product of two nontrivial algebras. Only cancellation at **closed** terms is required.

For a closed β-injection H let N(H) be the supremum of |S_R(H)| over proper directly indecomposable extensions R in which H is still injective. These extensions need not be computably enumerable.

1. N(H) ≥ |S_β(H)| for every H as above. In fact any given computably enumerable (c.e.) list of true β-inequations can be preserved in one such R.
2. For every closed F there is such a β-injection H with the same periodic classes up to bijection, preserving the action, and N(H) = |S_β(F)|. When the original count is finite n, **every** eligible R for this H has exactly n fixed classes. Before requiring indecomposability, the full count in an H-cancelling extension is the number of partitions of the unit of its Boolean center into n labelled parts, allowing empty parts.

Thus the assertion that there are no finite counts above one is equivalent to the following.

> For every closed β-injection H with at least two distinct β-fixed classes and every natural number m, there is a proper directly indecomposable λ-theory in which H still cancels and has at least m fixed classes.

For the forward implication use 1. For the converse use 2 at any proposed finite counterexample. This test allows **different theories at different m** and asks for no reduction of a witness back to β. The proofs below do not establish the quoted assertion.

The terminology of central elements and direct decompositions is from [Manzonetto and Salibra, *Applying Universal Algebra to Lambda Calculus*](https://doi.org/10.1093/logcom/exn085). We give the needed elementary arguments, including the extra requirements on cancellation and inequations.

## 2. Selectors and products

Write I = λx.x, T = λx y.x and D = λx y.y. Use k ≥ 1 and let πᵢ be the i-th k-ary projection. Call e a k-way choice in a theory if

    δₖ e = I,                δₖ = λw z.w z … z                         (k copies).

In β the only closed choices are the πᵢ. Apply the equation to a fresh z. The reduction to z lifts when each supplied argument is given a separate free variable. Identifying variables creates no redex. The resulting term reduces to one of those variables. By weak head factorization e first exposes a binder, then its body on a fresh argument exposes the next binder, and so on. An earlier variable head could not lose its nonempty pending stack. Opening these binders with fresh variables and reducing the final body therefore gives e =β πᵢ. This uses no η.

We use ground rules with any finite number of equations as premises and one equation as conclusion, all on specified closed terms. A rule is β-valid if the conclusion holds in β whenever all its premises do. In particular we can use the following rules for each k. If δₖ e = I, write p(x₁,…,xₖ) = e x₁ … xₖ and impose

    p(x,…,x) = x
    p(p(row₁),…,p(rowₖ)) = p(x₁₁,…,xₖₖ)        for every k by k matrix
    p(u₁ v₁,…,uₖ vₖ) = p(u₁,…,uₖ) p(v₁,…,vₖ)
    p(π₁,…,πₖ) = e.                                                     (2)

All instances are β-valid by the projection result. The rules form a c.e. list. They are requirements on the extensions that use them, not presumed laws of arbitrary theories.

**Splitting.** In a closed term algebra satisfying (2) fix such an e. Say x and y agree at i if putting x into slot i of a row otherwise filled with y gives y. By the matrix law this means they can be interchanged in that slot in *every* row. Indeed replace the other rows by constant rows and use this test row as row i. The converse uses the constant law. Thus agreement at i is an equivalence, and the application law makes it an applicative congruence. The natural map to the product of the k quotients is injective by successively interchanging slots in a constant row. It is onto since p applied to representatives supplies their respective coordinates, again by the matrix law. The last law of (2) makes e equal to πᵢ in quotient i. In a nontrivial indecomposable algebra this forces e to be a projection.

In the other direction any product with two nontrivial factors contains the pair (T,D), which satisfies the binary diagonal and differs from both projections. T = D collapses a whole factor by application. Thus if there are just the two binary choices, the algebra is directly indecomposable.

All quotients used here give genuine λ-theories. On open terms compare abstractions over a common ordered list of their free variables. Permuting the list, adding unused names or substituting terms respects this comparison by application of closed contexts followed by β. For instance an operation producing the new abstraction applies the old abstraction to the desired arguments under the new binders. Conversely extra unused binders can be removed by applying to I. This gives compatibility with application and abstraction and recovers the chosen closed congruence.

**Counting.** If (2) holds for binary and n-way choices, the binary choices form a Boolean algebra. Interpret e x y as the conditional. For instance negation is e D T and conjunction of e,f is e f D. A finite collection of choices can be split simultaneously. Split one as above and continue on the images of the remaining choices. Their unconditional equations (2) in the original algebra descend by surjectivity, which suffices for this finite calculation. In each factor the claimed operations are the truth tables. This also proves closure and the Boolean laws. These binary choices are precisely the central choices coming from direct products, including the trivial factors.

An n-way e gives the partition with i-th part e D … T … D, with T in slot i. Recover e by a nested binary decision returning πᵢ at that part, using the last projection as default. Conversely every disjoint partition with join T gives an n-way choice by this formula. Both verifications reduce to the same finite splitting. This includes n = 1, where δ₁ e = I forces e = I under (2).

## 3. Keeping inequalities through the split

Let H be any β-injection. Add T ≠ D to the prescribed c.e. list of true inequalities, using closed abstractions if needed. Use (2) for binary choices and these rules for all closed instances, the second one for each protected a ≠ b.

    H x = H y                         implies x = y
    δ₂ e = I    and    e a b = b      imply   e = D.                       (3)

These are β-valid. By the [waiting construction](../research/approaches/A018.md) take a closed w which searches for any forbidden equality in the least theory containing w = I and closed under these rules. It returns I if the search succeeds, otherwise it has no abstraction reduct. This is the usual program on its own syntax by the recursion theorem, with finite proof search and a head computation waiting for a certificate. On success the added equation would hold in β, contradicting β-validity and the protected inequalities. Thus w = I gives a strict extension, still consistent, with all the rules. No decision about which equations fail was needed.

Now whenever a nontrivial binary choice h occurs split along h and take its first factor, where h = T. Nontriviality of h makes both factors nontrivial. Every protected inequality survives, since a = b in the first factor would give h a b = b and hence h = D before splitting. H cancels in the first factor. Fill the second coordinate of the two inputs identically, then use cancellation in the product.

What if a **new** choice appears after splitting? Lift it by putting D at the second coordinate. Its diagonal equation holds in the product. The laws (2) there project to the laws at the new choice. For the second rule of (3), its other premise holds automatically at D, so it too descends. This explains why using just global inequations at the first stage would be insufficient.

Revisit every closed term infinitely often, taking this quotient whenever the term is a nontrivial binary choice. This step is classical. The increasing union is consistent, keeps the differences and obeys the rules by finite support. Every diagonal at the limit holds from some stage onward, so ultimately gives T or D. Section 2 proves indecomposability. This proves 1 by protecting any finite set of differences between β-fixed points. There is no need for an effective infinite list of distinct fixed points.

## 4. Requiring rules by cancellation of one closed term

Take arbitrary F and **any** c.e. family of β-valid ground rules. We construct a β-injection H such that in every theory in which H cancels

* all these rules hold, and
* first projection gives a bijection of the entire periodic parts of H and F, respecting their actions.

Use Church pairs ⟨x,y⟩ = λp.p x y with projections L,R. Use tuples of pairs to combine any finite list of premises into one equality P = Q. A rule with no premises can use I = I. Write U = V for its conclusion. Give each printed rule its own distinct normal numeral j. We use disjoint tags

    M(h,t) = ⟨T,⟨h,t⟩⟩,           A(h,j,z) = ⟨D,⟨h,⟨j,z⟩⟩⟩.

Use an exact list classifier K from [C021](../research/claims/C021.md) with these edges on its inputs.

1. Link M(k,x) to M(k,y) whenever x and y are periodic under k and L x = L y in β.
2. For every rule and every closed h link

       A(h,j,P) — M(h,⟨I,U⟩),          A(h,j,Q) — M(h,⟨I,V⟩).            (4)

   Include in the family these additional rules, for every closed k,x,y and all r,s ≥ 1.

       kʳ x = x,  kˢ y = y,  L x = L y    imply    K(M(k,x)) = K(M(k,y)). (5)

In particular the edges for (5) are printed **without waiting for its premises**. Only the first kind of edge above waits for those proofs. The list with K in the displayed conclusions is supplied by [A149 §3](congruence-feedback.md#3-self-reference-and-exactness). The rule giving the edge set is searchable with K as argument and stable under β in that argument, since it just inserts K in the output terms. One may use the code of the record and its finite enumeration certificate as j. The exact kernel is the least equivalence containing β and the edges for this K. The stronger contractivity conclusion there is unnecessary.

There is no assumption of a correct kernel in checking (5). The **forward** direction on the first kind of edge already proves that all these rules are β-valid. Now any auxiliary vertex leaving an ordinary vertex and returning to an ordinary vertex has β-equal destinations. Indeed the tags identify h and j, and a meeting between the two different sides requires P =β Q, so U =β V. There are no links between auxiliary vertices other than equality. Thus after dropping these detours, on ordinary inputs the kernel is exactly agreement of the h fields and either agreement of the second fields or periodicity of both with equal first projections. This last relation is transitive. This proves the needed converse before defining H.

Use ordinary self-application, as in [C010](../research/claims/C010.md), for

    H t = ⟨F(L t), K(M(H,t))⟩.                                           (6)

In β an equality H t = H u forces t = u or periodicity of both under H. In the latter case apply enough additional steps to finish a common period, giving t = u again. So H is injective on all closed classes.

In any theory retaining that injection, a premise P = Q gives agreement of the two A inputs of (4) at h = H. Therefore H agrees on ⟨I,U⟩ and ⟨I,V⟩, as both first outputs are F I. Cancel H and project to obtain U = V. This includes (5). No reverse kernel assertion in this larger theory was used.

By (6) first projection commutes with the actions. If two periodic points have equal first projection then (5) at k = H gives equal second outputs. Thus the H-images agree and cancellation gives the same point. Conversely if Fʳ x = x in this theory for r ≥ 1, choose a β-fixed w of λv.R(Hʳ⟨x,v⟩). The pair ⟨x,w⟩ returns under Hʳ in the theory. Indeed Hʳ has pair output by (6) and both projections agree. We never identify arbitrary terms with pairs of their projections. This proves bijectivity and preservation of periods, including fixedness.

## 5. Where actual exhaustion enters

Assume **all** closed β-solutions of F are represented exactly once by a₁,…,aₙ, n ≥ 1. On names (codes of closed terms) use a total computable assignment s with

    s(aᵢ) = πᵢ,      s(x) = s(y) if x =β y,      s(x) is a zero if x is not fixed.

A zero is a term with no abstraction reduct. More generally any computable β-invariant classification total on a β-saturated c.e. promise extends this way with zeros outside the promise. First require a positive proof of the promise before accepting an answer. At each name x run a waiting program searching both for that answer and for conversion to a strictly smaller name. On a smaller name continue with the corresponding waiting term. This can be compiled uniformly as in [A113 §1](equivariant-numberings.md#1-setting). Strict decreases are finite. On a promised class every final answer is correct. Else every name leads to the same minimum name and that program waits forever. This proves the assertions. It uses no quotation of a program by a λ-argument.

Compile (2) for k = n and k = 2, the rule x = y ⇒ s(x) = s(y), and these rules for all closed names.

    F x = x    implies    δₙ(s(x)) = I   and   s(x) a₁ … aₙ = x
    δₙ e = I   implies    F(e a₁ … aₙ) = e a₁ … aₙ   and   s(e a₁ … aₙ) = e. (7)

Split multiple conclusions into separate rules. The first line needs the exhaustive list. For the second, every β-choice is an actual projection, and s is correct at the selected anchor. The rules are c.e. and β-valid. This argument differs from using just a classifier on some family of solutions.

In every extension retaining H-injectivity, s is well defined on classes and (7) supplies inverse maps between S_R(F) and the n-way choices. Section 4 gives the same count for H. Section 2 gives the claimed partition description and the count n for directly indecomposable R. The projections are distinct in every consistent theory, by applying them to arbitrary arguments. For infinite |S_β(F)| use just §4 and the lower bound in §3, since no quotient can have more than countably many classes. This proves 2.

The closed representative of a choice e is a term of the theory. The **assignment s** operates on names, and no λ-term implementing it on the fixed inputs is asserted. H itself is a single ordinary closed term. Its cancellation is the only extra condition on the theory in this construction.

## 6. What a promised classifier alone forces

Now assume only a partial computable β-invariant bit total on S_β(F), with both values attained at A,B respectively. Use s as in §5 with answers T,D. Compile the binary laws (2), compatibility of s and the implication F x = x ⇒ δ₂(s(x)) = I. Allow **any** further c.e. β-valid ground rules. There is a computable sequence of closed terms Xᵢ such that adding

    F Xᵢ = Xᵢ       for every i                                           (8)

has two different outcomes.

* With just λ-congruence, the least extension preserves finite weak head observations and hence solvability.
* Requiring also H cancellation, the least extension can still keep any prescribed c.e. list of true inequations chosen before the sequence. But s(Xᵢ) are now independent binary choices. In particular the extension fails to preserve solvability. Each s(Xᵢ) was a zero in β and now s(Xᵢ) I I = I. The new fixed classes are distinct in this extension.

Here independent means that every finite pattern of the two truth values gives a nonzero Boolean part. This holds for infinitely many solutions regardless of the size of the original promise.

**Construction.** Include T ≠ D among the protected pairs. Use the history search of [A109](choice-orbits.md#1-one-array-for-different-operators) in this simpler form. Take closed programs Yᵢⱼ and put Xᵢ = Yᵢ₀ F. In all rows use the **same** finite search at depth j. Search for a proof of a forbidden equality in the theory with H cancellation and finitely many extra equations Xᵢ = aᵢ, at most one per row, where aᵢ are certified β-fixed inputs of F. At a miss, Yᵢⱼ f gives f(Yᵢ,ⱼ₊₁ f) at a free f. At a hit Yᵢⱼ returns λf.aᵢ in a prescribed row, with default λf.A otherwise. The bounded check uses the codes Xᵢ, available without evaluating them by the ordinary recursion theorem. Enumerate finite strings with all needed certificates and take the first hit in a common order. This uses the same [assembly of programs on their own codes](orbit-equivalences.md#1-meeting-with-no-specified-displacements) as for complete histories.

A first hit at depth j gives Xᵢ =β Fʲ aᵢ =β aᵢ at each used row. Then all the equations used are true in β and the forbidden proof is impossible. Therefore the open miss equations hold forever. No assignment, even one per row simultaneously, violates the protection since every proof is finite. The assignment extensions all contain the least extension by (8) with cancellation. Choosing independently A or B gives precisely the truth tests for the s(Xᵢ). Any purported zero part would remain zero when choosing that pattern, giving T = D. In particular each Xᵢ differs from Xⱼ for i ≠ j, by compatibility of s.

Already in β no forward iterate of Xᵢ is fixed. Otherwise the corresponding value of s is a particular projection. Assigning the opposite fixed input in that row identifies the projections. Different rows cannot meet, by opposite assignments. This does not exclude proper periods in a row. For instance the identity operator does not even admit the assumed classifier, by precompleteness on the whole domain.

In fact include the local guards of (3) for the protected pairs in the search. Each infinite binary assignment then extends to a proper directly indecomposable theory retaining H cancellation and the protected differences, by §3. It is already strict because Xᵢ was nonfixed. Two different assignments yield incomparable theories since the common base with (8) and cancellation forces s(Xᵢ) to take opposite values on a row of disagreement. Thus even continuum many such theories need not address the count in a single factor.

For the first outcome, all the open Yᵢⱼ f have the same infinite tree of unary f nodes as Θ f, where Θ is Turing's fixed-point combinator. To see agreement after substitution, run a finite successful weak head observation in a context, expanding an occurrence of a productive program to its next f head only when demanded. Each such call exposes the next layer in finitely many steps. One can prefix each program by a fixed initial head redex, so reaching a finite display asks for finitely many layers, with copies expanded separately. Equivalently use congruence of the [finite views](../research/approaches/A060.md) on the open programs and substitute F. Each Xᵢ therefore agrees with Θ F and with F Xᵢ in those observations. The observational congruence contains (8). The second outcome shows exactly where this particular way of preserving solvability fails after cancellation.

There is even an obstruction independent of the classifier. For every pair of closed names x,y use the rule

    x = y   implies   W(x,y) = I,

where W(x,y) is syntax for a wait returning I on finding a β-conversion and having no abstraction reduct otherwise. The rules are β-valid. By §4 **every attainable fixed count occurs at an injection losing cancellation in every proper semisensible extension**. Semisensible here means never equating a solvable and an unsolvable term. A newly true equality, abstracted over its free variables if necessary, makes its wait equal I. This explains the allowance for non-semisensible extensions in §1.

## 7. A test with one equation and a positive proof search

Fix a closed β-injection H and a finite list b₁,…,bₘ of pairwise distinct β-fixed classes, m ≥ 2. For closed X use the **least** λ-theory Rₓ containing

    H X = X

and closed under the first rule of (3), cancellation for H on closed terms. A mixture in Rₓ is any finite expression built from the bᵢ by binary operations x,y ↦ e x y, allowing any closed e for which Rₓ proves δ₂ e = I. Include single leaves and allow new selectors at different nodes. No product laws enter this definition. A proof that X equals a mixture is a c.e. condition on syntax, including proofs of all the diagonals. An inconsistent theory proves membership.

The following assertion is **equivalent to the impossibility of finite counts above one**.

> For every H and list as above there exists a closed X without such a proof.

If there are no such finite counts, a further β-fixed class suffices. Then Rₓ is β and every mixture selects a listed answer. Conversely suppose a finite example F of size n ≥ 2 exists. Take H from §5 and use the complete list of its n β-fixed lifts bᵢ of aᵢ. For every X apply §§4–5 in Rₓ. The inconsistent case is immediate. Otherwise L X is an F-fixed point, hence e a₁ … aₙ for some n-way choice. Express this value as a binary decision on the parts of e by §2. Make the same decisions with the bᵢ at the leaves. The result is fixed under H since each conditional p commutes with any closed unary application h by (2),

    p(h x,h y) = p(h,h) p(x,y) = h (p(x,y)).

Its L projection therefore gives L X by the same calculation. Uniqueness on the periodic part makes it equal to X. Thus **every** X has a proof for this H and list, with no bound on the search needed.

Two refinements help locate the gap.

* When H has a nonfixed input C, one may in the universal assertion require X to be a zero and nonfixed in β. Given an actual extra β-fixed point E, run a wait on the syntax of X returning E on a mixture proof and C on a β-proof of H X = X, with a fixed order for ties. The second outcome contradicts the choice of C. The first makes Rₓ equal to β and the mixture impossible. Thus neither search succeeds. If H acts as the identity on closed classes, infinitude is immediate but nonfixedness is unavailable. This refinement does not construct E from two solutions.
* One may strengthen Rₓ by adding binary (2) and the second rule of (3) protecting all listed differences and T ≠ D. The same equivalence holds. Both directions just proved still apply, since the added rules hold in β. For this stronger version one can **extract a factor** retaining nonmembership. Whenever a nontrivial binary split occurs, at least one side still has no mixture. Otherwise take the two finite expressions witnessing membership. Lift each of their selectors to the product by filling the unused component with D. The lifted selectors are binary choices in the product. Join the two lifted expressions by the splitting choice itself, giving membership there, a contradiction. The rules descend to either side as in §3, using the other projection for the symmetric split. Iterate fairly. An equality with a finite mixture at the union would have held at a finite stage, including all its diagonals. So the resulting indecomposable theory keeps the old differences and contains a fixed X distinct from every listed answer. It is proper when X was nonfixed in β. Conversely a fixed X off the list in any consistent indecomposable extension obeying all the indicated rules cannot have a mixture proof, since every binary choice there is a projection.

An obvious response to a mixture proof is to return the same decision tree with a cyclic permutation of the answers. The problem is that each diagonal has been proved **using H X = X**. Returning the permuted tree therefore gives no independent reason why H X = X holds in β. Even a proof that the theory then collapses does not show that the triggering proof was impossible. This is the precise circularity to break.

## 8. A control with two equations

A stronger sufficient condition for §7 would be to add a fixed X in a cancellative extension such that on no nonzero binary part does X equal a listed answer. With the binary rules (2), one can pass to a directly indecomposable quotient retaining such differences by §3. More precisely impose (3) also for the listed differences and the differences from X, and arrange consistency. Repeating from the original list of **all** fixed classes would contradict §5 for the compiled lift in the finite case. No effective recognition of such an exhaustive list is needed to state this sufficient condition.

[A018](../research/approaches/A018.md#the-step-for-one-pair) gives global inequalities by returning a different old answer on a first hit. The same move fails for (3). A proof of e X b = b at a binary choice e may already be true at e = D. After returning an alternative, deriving e = D supplies no contradiction. In fact under (7) any new X with global differences from all the answers must agree with some old answer on a nonzero part. A partition of unity cannot have all its parts zero. The construction in §6 realizes independent choices without preventing this local agreement.

This last obstruction occurs unconditionally for a finite system. Use the [two closed operators](closed-arguments.md) with exactly two common fixed classes. Those two classes agree on every closed argument. In (7) replace F x = x by their two equations, and require both equations of e a₁ a₂ in the second rule. These are β-valid. Section 4 can enforce them by cancellation of an auxiliary lift. Then every consistent indecomposable extension keeping that cancellation has exactly the same two common classes. Likewise §6 for the two equations can use ordinary waits returning the prescribed answers on a hit. The guarded history assertion about weak head observations there was for **one** equation and is unnecessary for this control. Thus a general argument about c.e. systems with two distinct solutions will not suffice.

**Next question.** For a single closed β-injection H fixing distinct A,B, can a consistent extension retaining its cancellation force a fixed class outside the Boolean combinations of a prescribed finite list, while preserving the binary laws and keeping that list distinct on every nonzero part? The finite-system example uses an auxiliary cancellation condition. Counting in a larger theory without controlling the factors leaves the original question open.
