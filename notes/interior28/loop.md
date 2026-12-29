# Two anchors with arbitrary tests away from them

28 December 2026 · [Plan](letters-plan.md) · [General case](letters.md) · [Lean proof](ListsPrescribe2.md) · [Review](../../reviews/interior28/letters.md)

Here a zero has no abstraction reduct. A closed term is root-active when no reduct is an abstraction or an application with zero operator. A zero need not be root-active. Equalities are β, with all closed terms permitted.

## 1. A family with root-active fixed points

Put

    D = λd x.d d x,       W = D D,       B = λx.W x,       R(t) = W t,
    U = {x | ∃t. x = R(t)}.

W reduces to B. The weak head of R(t) alternates between W t and B t. By weak head factorization any reduct is an application of a reduct of W to a reduct of t. The left field can reach an abstraction by confluence with B. This proves root activity and cancellation of t. Also no element of U is equal to p q with **p** zero. Compare a common reduct, which would have a permanent zero operator on one side. [Independent Lean test](TripRootVerified.md).

Use a C021 list linking ⟨x,u⟩ to s = ⟨R(I),I⟩ for all x in U and all u. Membership is witnessed by t and a β proof. The code in P28Print.ok prints the list, including every representative, by comparing x to R(t). Let C be its classifier and k = C s. For arbitrary closed J put

    H_J x = R(⟨x,C ⟨x,J x⟩⟩),       P x = R(⟨x,k⟩).

Every output lies in U. Equality of any two outputs even at different letters forces equality of inputs. On U the letter acts as P. For any nonempty word of length n its complete fixed set equals the fixed set of Pⁿ. Indeed both images are in U, so a return for either starts in U, where their actions agree. In particular every periodic point of every such word is root-active.

At an arbitrary input x, compare the two C fields. They agree iff x lies in U or J x = K x. Sufficiency uses the links, and necessity follows from the one block of pairs with first projection in U and the least-equivalence direction of [C021](../../research/claims/C021.md). Now set Jᵤ x = Q ⟨x,u⟩ using the [policy list](letters.md#3-the-policy). The agreement of H_Jᵤ and H_Jᵥ at every p q with zero p is exactly E_(p q)(u,v), for the same E simultaneously. This is a separate family from the lift in the general construction. No identification of their counts is needed.

## 2. Many distinct common fixed points

For any t set

    V = λd t.W ⟨d d t,k⟩,          X(t) = V V t.

This reduces to P(X(t)) in two weak-head steps. Thus X(t) lies in U and every letter fixes it. To separate **zero** tags take any common reduct of X(t) and X(u). On each side the last operand comes either from the tag, before the second step, or from the displayed pair thereafter. This covers reductions under all pending binders by weak head factorization.

If both last operands came from tags then t and u agree. A zero and a pair cannot meet. If both came from pairs, [boxSmaller](../../formal/FrontierResearch/TwoClasses/Return.lean) gives a strictly smaller common reduct of the first fields X(t), X(u). Induction gives t = u. In particular t = Ω applied to the library's distinct normal witnesses gives a countably infinite sequence of different classes, shared by all letters. We do not claim these exhaust the fixed points. Section 1 gives exact equality of the complete fixed sets being compared.

## 3. An effective identity test still works

For **any** closed H promised to fix even one member of U, exactly one of the following positive tests succeeds, with v fresh.

1. H = I.
2. H v reduces to B M, with M possibly open in v.

Suppose x = R(t) and H x = x. At a join of H x with R(t) the operator on the latter side is a reduct of W. Every such reduct reaches B. Indeed the full parallel development of B reduces back to B and [cofinality](../../formal/FrontierResearch/Size13Audit/Cycles.lean) applies after joining with B. Reach a term B N on the H x side.

Mark the initial input x. It is a zero, so pull the reduction back across the substitution. If the entire endpoint is the marked input, the open action reduces to v. The [operator identity lemma](bare.md) gives H = I. Otherwise no whole marked reduct fits in B. Its body ends in a free bound name and W has no closed zero subterm. The pullback retains the literal operator B, proving the second test. Conversely if H = I and the second test succeeds, put I for v. Then I equals B M[I/v] in U, which is impossible since members of U are zero.

The tests use only effective enumeration of finite proofs. Their exhaustiveness has a promise. They do **not** make every such H the identity. For example λz.R(t) fixes R(t) and takes the second branch. Thus even a family with infinitely many common root-active fixed points and arbitrary external comparisons can admit a decision of identity on all promised programs.

## 4. A shorter example with two absorbing terms

The [independent construction and separation](TripAll2.md) use

    δ = λx y.x x,      a = δ δ,      d = λx t y.x x t,      b = d d Ω.

Each reduces to a vacuous abstraction over itself. Every reduct of a is a tower of vacuous abstractions over a, with no Ω subterm. The towers over b are cofinal among its reducts. Indeed the parallel development of a tower over b reduces to the next tower. Each still contains Ω. A join would therefore force a reduct of a containing Ω. This proves separation without comparing rates of head reduction.

Let H_J x = x (J x). All such operators fix a,b. At a zero x the comparison of H_J and H_K is exactly that of J and K by cancellation. In particular take J = I and K constant with value p v, for a zero p. At p u the two letters agree iff u = v. One coincidence says nothing about another. Also x ↦ x I and x ↦ λy.x both fix a,b. Both differ from I and the former undoes the latter. This explains the need for the zero-output hypothesis in the [composition test](bare.md#2-two-maps-in-succession).

The examples resolve obstacles to using agreement at arbitrary probes. None establishes a computable switch between identity and nonidentity in a general stabilizer, and no implication of a new finite total follows.
