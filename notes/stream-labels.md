# Varying the operator inside a fixed-point calculation

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720290612) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720369107) · [Two operators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720428429) · [Recovery](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720532409) · [Review](../reviews/stream-labels.md)

Suppose F has finitely many closed fixed classes, at least two. There is **one pair** that no closed calculation taking solutions of an independently supplied operator to solutions of an independently supplied target can distinguish when both operators are set to F. At count two each such calculation is constant on all fixed inputs. This answers the question in [the marked stream example](marked-answers.md#5-limit-of-the-test) at count two. A second infinite computation shows why one cannot simply separate the two roles of the operator in every proof.

## 1. A test using all the promised inputs

Use λβ throughout. Quantified inputs are closed unless stated otherwise. S(g) consists of all fixed classes of g. A choice Y satisfies Y g ∈ S(g) at every closed g. Write U(g) for the values of choices there, a nonempty subset of S(g). There is no equation required at a free variable. A classifier is an integer-valued partial computable function on syntax halting and β-invariant on the specified promise. A finite exhaustive list gives such a classifier separating all classes there by search for conversion proofs.

For n ≥ 1 consider all tuples

    (g,x₁,…,xₙ)   with each xᵢ ∈ S(g).                                 (1)

**Every classifier on (1) takes one common value on all tuples with xᵢ ∈ U(g)**, even as g varies. Indeed substitute any fixed choices Yᵢ g. The resulting label on all g is a total computable β-invariant, hence constant. At g = I every tuple is allowed, so the label there is independent of the chosen programs too. For the last step vary the coordinates separately. Constancy on the whole closed quotient follows by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). If there are two answers, let a term wait on its own syntax for its label and then return a term with a different label.

This includes further tuples. Any closed family of valid tuples indexed by an arbitrary closed term gives a common label. Take finite chains of such families with intersecting images starting at g = I. For example use g z = A (B z), xᵢ = A (Yᵢ (λz.B (A z))) with A,B varying independently. The tuples qualify by the choice equations. At A = B = I the displayed g may be taken to be I. This argument does not require that the xᵢ be known choices at g.

For fixed F, any closed term H taking (1) to S(F) pulls a classifier on S(F) back to (1). In fact if two outputs on the indicated chains differ, S(F) contains a nonconstant closed family of solutions, since some family along the chain has differing endpoint values. Consequently S(F) is infinite, and that differing pair cannot be separated by **any** classifier on S(F). There is a direct escape from any two disjoint c.e. sets containing all representatives of the two classes, respectively. Wait on the syntax of a family value at a self-referential parameter. On entry in either set, make the parameter denote the opposite endpoint. Either event is impossible. The value is fixed even when the search never stops. See [A151 §8](regular-separation.md#8-what-a-search-using-actual-exhaustion-would-add).

## 2. A common pair for all the calculations

Now let P be any closed term with

    P f g x₁ … xₙ ∈ S(f)    for every f and every tuple (1).            (2)

Every output actually belongs to U(f), since we can hold the inputs fixed and vary f. With f = F fixed we can apply §1. Write P_F for the diagonal operation P F F on S(F).

Suppose S(F) has finite size m and U(F) has size k. Then P_F takes a single value on U(F)ⁿ. Its image has size at most

    min(k, 1 + mⁿ − kⁿ).

In particular unary images have size at most ⌈m/2⌉. For m > 1 choose any two different members of U(F) if possible. Otherwise choose any different members of S(F), since every P_F has singleton range then. Every operation P_F is constant on tuples drawn from that pair. This is simultaneous in P and n. When m = 2 it covers the full domain. When k = 1, restricting (2) to g = F and arbitrary f would already suffice for constancy. For k = 2 the variation in g in §1 matters.

Two stages suffice at any finite size. Substitute outputs of terms satisfying (2) into each input of another such term, allowing different intermediate programs. All intermediate values at F lie in U(F), so the result is constant. In between one may apply any closed operation L g preserving S(g) for every g, since substituting choices makes its result a choice too. In a simultaneous system on S(F) with right sides P_F of the coordinates, every solution has coordinates in U(F). Thus the tuple of the constant answers there is the unique solution. For infinite S(F), any two different such solution tuples give a differing output in §1 at some coordinate, hence a pair inseparable on S(F). This argument does not assert that every solution of the auxiliary system lies in S(F) without imposing those equations as well.

## 3. The stream case

Write ⟨a,b⟩ = λk.k a b. Put

    Dₓᶠ = λd s.f (d d ⟨x,s⟩)       Rₓᶠ(s) = Dₓᶠ Dₓᶠ s
    T_g = λt w.⟨w,t t (g w)⟩       S_g(y) = T_g T_g y.

Every solution s = ⟨x,s⟩ gives Rₓᶠ(s) ∈ S(f), as one unfolding gives f (Rₓᶠ(⟨x,s⟩)). In particular

    P f g x = Rₓᶠ(S_g(x))

satisfies (2), by S_g(x) = ⟨x,S_g(g x)⟩. At a finite F, P F F x agrees with P F I y for every x ∈ U(F) and arbitrary y by §1. At count two they agree for **every** x ∈ S(F), since if k = 1 both outputs lie in U(F). A disagreement at any finite count would require at least two choice values and a fixed class outside them. This calculation includes the case where changing representatives cannot remove the fixedness requirement in the [open proof](marked-answers.md#4-can-an-infinite-open-computation-forget-the-answer-condition).

**What this skips.** We have not decided whether all classifiers on the single promise s = ⟨x,s⟩ must agree at S_I(x) and S_g(x) when g x = x. The narrower promise of just such presentations can behave differently. If x reaches a binder, recover a transition by positive search. Its action on a free variable z is unique by [the stream comparison](marked-answers.md#1-the-hidden-stream). Weak head reduction of g z must reach a binder or z with a spine since g x reaches a binder. Bare z decides the identity action. This separates I and λu.x on this narrower promise.

Nor does varying the transition alone connect these two answers. If G t x = x for all t and G t₀ z = z at a free z, the weak head path with t free must already expose bare z or expose t with a spine. In the latter case substitute Ω and Ω Ω for t and x for z. The two results cannot agree by cancellation of the respective rigid spines. So every transition already acts as identity. For this argument and below, Ω = (λx.x x)(λx.x x).

## 4. When the same binder supplies both operators

Consider a different [symmetric proof](symmetric-proofs.md#1-what-the-test-decides).

    D = λd h y.h (d d h (h y))      V(f,x) = D D f x
    E_g = λe y.g (e e y)           X_g(a) = E_g E_g a.

Here V(f,x) reduces to f (V(f,f x)). It is fixed if f x = x and exposes arbitrarily many f's at a free f. Every X_g(a) reduces to g (X_g(a)), so X_g(a) belongs to U(g). In D the bound h is used both outside and in the new state.

**Exact criterion.** Put A = Ω and take any zero B different from A, for instance Ω Ω. A zero is a closed term without an abstraction reduct. Choose any nonempty set of closed digits a and write X = X_A(a). These conditions are equivalent.

1. Some closed W satisfies W A X = V(A,X) for every such X, and for **one** such X satisfies Bʳ(W B X) = W B X for some r > 0.
2. A single closed H recovers every digit, H (X_A(a)) = a.

Indeed 2 gives W g z = V(g,X_g(H z)), fixed at every g on **all** arguments z. Conversely we prove the open factorization

    W A z = V(A,X_A(H z))       with z free.                              (3)

It follows that no term as in (2) realizes V on the diagonal even just at f = A and x the two values X_A(I), X_A(K), where K = λx y.x. Take W g z = P g A z. In fact if even one digit has a normal form then H applied to its zero input reduces to that normal form. Track the input as a mark. It cannot supply a binder or survive inside a normal form. Thus H z reduces to the same normal form with z free, excluding any different digit. This gives open erasure of z in W A z by (3), hence in W g z as well by projecting away the zero A. These examples use nonnormal fixed points.

**Comparisons.** For any zero J, V(J,y) and X_J(y) are zeros and each is injective in y. In a reduct either the state argument is pending, with an operator still able to reach a binder, or one J is exposed with the remaining computation as argument. Use [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) up to state consumption, after which the zero head stays. For V the new state is J y, for X it is y. In a common reduct peel matching exposed heads. Each pass enters a proper subterm, so two pending states must meet. Cancel equal numbers of J applications on the states by confluence. This gives injectivity. Also V(J,y) is J-fixed exactly when y = J y, by its unfolding and cancellation.

The two images are disjoint at the same J. In a comparison between them the operators at the pending stops would have to join D D J to E_J E_J. Applying both to I would give V(J,I) = X_J(I). The latter is J-fixed whereas I is not, a contradiction.

**Surviving inputs.** Take the particular X from condition 1 with a period at B. On the path from W A X to a join with V(A,X), mark the displayed arguments A and X separately. Both are zeros and closed, so no exterior step can use a binder from a mark. The path projects to W g z by omitting steps inside marks and replays with arbitrary replacements. Advance the join, tracking the marks, to

    Aⁿ (D D A (Aᵐ (E_A E_A a′)))                                      (4)

where a′ is a reduct of a. Such forms are cofinal. Starting with n = m = 0 take a full parallel development. Besides contractions in a and idle contractions of Ω, the only redexes are D D and E_A E_A. Complete the two pending head steps of V and the one of X. This raises n by one and m by two. The [parallel rectangle](guarded-arguments.md#2-a-general-erasure-lemma) overtakes any specified path from the starting term in finitely many such rounds.

An X-mark cannot occupy a whole outer suffix up through D D A (Aᵐ (E_A E_A a′)), since each such suffix is β-equal to V(A,X), distinct from X. It cannot lie in the normal form D or fill D D or D D A, which can reach binders. Inside E_A only Ω itself could house a closed zero mark. But X cannot reduce to Ω since X = Ω X and Ω has only itself as reduct. Nor can X fill E_A E_A, which reaches a binder. Hence any surviving X-mark is inside a′ or occupies a whole suffix of the state Aᵐ (E_A E_A a′), including the possibility E_A E_A a′.

**Changing the operator.** Suppose a whole suffix is marked. No A-mark can cover an outer suffix or a larger part of the state containing this mark. Replace the marked A's by B, keeping X unchanged. Since A reduces only to itself and D is normal, the result has the form

    h₁ (… (hₙ (V(h,L))) …)          with L = l₁ (… (lⱼ X) …),

where hᵢ,h,lᵢ are each A or B. The displayed X stands for the marked suffix up to β. In particular it keeps its own E_A unchanged.

If Bʳ T = T then T = B T′ with T′ also Bʳ-fixed, simply by taking T′ = Bʳ⁻¹ T. Compare with any zero-headed spelling J U. Confluence forces J = B and U = T′. Strip the n exterior heads and one unfolding of V, so h = B and V(B,L) is Bʳ-fixed. But V(B,L) = Bʳ (V(B,Bʳ L)). Cancellation and injectivity give L = Bʳ L. Strip its j outer heads in the same way. This would make X periodic at B despite X = A X with A and B different zeros.

**Reading the digit.** Thus all surviving X-marks are inside a′. Leave A unchanged and read each of these marks as z. Abstract z in that reading of a′ to get H. There are no surrounding local binders at this slot. The projected reduction of W A z gives (4) with a′ replaced by H z up to β. Now X_A(H z) is A-fixed and so is V(A,X_A(H z)), removing both prefixes and giving (3). Substitution in (3) at **every** supplied X gives H X = a by the two injections. One cofinal comparison sufficed.

**Limits.** Take a fixed point a of E_A E_A and X = X_A(a) = a. Then H = I works and W g z = V(g,X_g(z)) keeps z in every reduct, since all its binders are used, a property stable under contraction. For ordinary normal digits, failure to separate the operators does not give a nonconstant classifier. In fact the values V(A,X_A(t)) form a closed injection into S(A), so all classifiers on that full promise agree there.

The [original count](../research/problem.md) stays open. In particular, for a hypothetical two-class F could x ↦ V(F,x) exchange the two classes or fix both? Either would make its square the identity on S(F). The proof of §2 would prohibit both actions for independent operators. Here the additional identity V(F,x) = F (V(F,F x)) holds even on nonfixed x.
