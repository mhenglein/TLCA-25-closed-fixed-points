# Deciding finite exits by intervals on the path to a variable

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7768042683) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7768219975) · [Argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7768311365) · [Review](../reviews/exit-diamond.md)

**Result.** The [two-exit decision problems](two-exits.md) have positive answers, including termination. This holds for arbitrary proofs on the indicated rigid letters. It eliminates undecidability of parity on these promises as a way to prove infinitude. It also gives the decision needed by the [earlier printer §36](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#36-allowing-any-effective-collection-of-infinite-runs). It does **not** decide a fixed class from an arbitrary proof on closed terms.

## 1. A sharp bound

All terms are finite. Use ordinary β including under binders. With f,x free, put σ = [f x/x]. Consider the promise

    Tσ = f T.

Then T either normalizes to fⁿ x for n ≥ 0 or emits arbitrarily many consecutive unary f heads. A head form exists since substitution of a block f x cannot enable an application to contract and the right side has a head form. A binder cannot agree with the right side. A head x must be bare by arity. A head f has exactly one operand, which satisfies the same promise by cancellation at f. This proves the alternatives recursively.

Except in the immediate x case, find by confluence ordinary reductions

    T →* f U,            T →* Uσ.                                      (1)

Indeed lift the path at Tσ, since the inserted blocks cannot supply binders. At a join the lifted term has to start with f unless it was x. The other path gives the second reduction.

Write r(U) for the maximum number of **right** application edges on any path from the root of U to a free x, default zero. Neither passing under a binder nor entering an operator counts. Then

    T = fⁿ x    implies    n ≤ 1 + r(U).                               (2)

Thus observing one more output than this bound suffices for a decision. Every requested observation up to the exit terminates by the promise. This bounds the number of outputs to inspect, without any assumption on the time taken to emit one.

More generally let d ≥ 1. If the two endpoints in (1) are fᵈ U and U[fᵈ x/x], the bound is d(1+r(U)). This is sharp. Take L = λz.fᵈ z and T = Lᵏ⁺¹ x for k ≥ 0. Contract the outermost or the innermost L to take U = Lᵏ x, with r(U) = k.

## 2. Recording one lexical path

Suppose p normalizes to fⁿ x. There can be other free variables. Use the [ordinary unshared closure machine](pointed-tests.md#1-the-cost-of-an-observation), distinguishing visits even to one syntax node. At an application save the operand with its environment and visit the operator. At a binder pop a saved closure, bind the parameter to it and visit the body. At a bound variable enter its binding, restoring the saved environment. At f with exactly one pending argument emit an output and enter that saved argument with empty stack. Stop at x with empty stack. This run is finite by weak head normalization, descending into each exposed operand. Inlining the closures implements the same head reductions by substitution.

Use a counter equal to the number of outputs so far. Give every visit except the initial one a parent visit.

* At an operator or binder body the parent is the preceding visit.
* At an operand root it is the **actual push which saved this operand**, whether entered by an output or a lookup. Each binding keeps this reference. For a lookup, the push can be far earlier than the lookup, and there can be other uses of the same binding.

Following parents backwards from the terminal x gives exactly a path in the original syntax. Each parent is one level up with the required child index, including on entry through a saved environment. Counters along the path from the root are nondecreasing. A left edge or a binder body edge does not change the counter. Assign each right edge the interval [i,j] from the parent's counter to the child's. These consecutive pieces partition [0,n], allowing length zero. In particular one interval may contain many outputs. It need not come from a literal occurrence of f.

**Refinement.** One β-step replaces at most one piece by a partition of that piece. All other pieces stay unchanged and in order.

To see this, compare the runs before and after the step (λv.M) N → M[N/v], with all binders fresh. In the old run delete each visit to the contracted application and its immediate pop, and each lookup of that pop's parameter. These are exactly the [deletions for β](diagonal-choices.md#4-from-a-fixedness-proof-to-linear-equations). More precisely each time the redex is entered the old push saves N in the then current environment. Every later lookup of this particular v enters this particular closure. The new run enters the corresponding inserted copy of N directly, with the same bindings on its free names. Intervening local binders cannot capture a name in N. Outer bindings keep their allocating push references. Every other push, pop, use of a binding and output corresponds in order, including the association between a surviving operand entry and its push. This simulation follows immediately on entering the body and each substituted copy, so it also works under unapplied binders that are later supplied arguments. No output is deleted.

For the selected parent path, if it stays outside the changed subtree it is unchanged. If it passes through the operator into the body and stays in the body, only the application and binder edges on the left are lost there. If it passes into N, the edge from the redex push to its selected operand entry is replaced by the path through the body to the particular variable occurrence where this copy was inserted. That path starts at the old push count and reaches the inserted root at the old operand entry count. Below the root the parent edges in N persist. Equivalently restore the deleted visits from the new run. At an inserted root the restored lookup points back to the push at the entry to this instance of the body, replacing that entire intervening lexical path by one right edge. The argument uses one terminal visit, so it requires neither a unique dynamic use of N nor a unique static occurrence of v. This proves refinement.

## 3. All reducts at once

**Lemma.** Every interval of every reduct of p occurs at some stage of the single normal-order reduction of p to fⁿ x. Consequently two intervals from arbitrary reducts cannot cross, that is, have endpoints i < k < j < l in the order [i,j], [k,l].

Induct on the number of normal-order steps. At a normal form there is nothing to prove. The next step is a weak head step, possibly under some already exposed unary f heads. Ignore this fixed prefix, which just translates the remaining intervals and gives its own unit pieces. In the remaining term the redex is on the operator spine

    (λv.M) N A₁ … Aₛ.

Call the step at (λv.M) N the selected step, and write p′ for its result with any prefix restored.

Take any reduct q. Up to the selected step all reductions are internal to M, N or one of the Aᵢ. Thus if the step was taken, q is a reduct of p′. Indeed substitution allows the preliminary internal steps to be replayed after the step, reducing all retained copies of N as necessary. Otherwise the redex is still at the same place. Contract it in q to get q′, again a reduct of p′. By refinement, every interval of q survives in q′ except possibly the interval on this very application's operand edge. But that edge, if on the selected path, has remained unchanged from p by refinement through the preliminary internal steps. In particular nothing could move a selected x into or out of this separate operand while the step was pending. This proves the induction. Successive partitions on one reduction refine one another, proving the no-crossing assertion.

**Apply the lemma to (1).** If the answer is finite, U normalizes to fⁿ⁻¹ x. For each interval [i,j] in U there are intervals

    [i,j] in Uσ,        [i+1,j+1] in f U.

Substitution only changes the terminal visit into the start of one more output, since a bare x cannot be visited earlier. At the new application root the counter is unchanged from the old terminal. Prefixing f adds one to all old counts. Both endpoints are reducts of T. Hence j ≤ i+1 by the lemma. Summing the lengths proves (2). For d outputs the translation is by d and each length is at most d, proving the general bound.

Why go through normal order? Factoring a shared first contraction from the two given paths can fail because a needed copy can be kept elsewhere. The lemma allows changing the reduct under consideration by a further step. The [literal controls](../experiments/exit-diamond/trace.py) include paths with arbitrarily large initial pieces and one such retained copy.

## 4. Symmetric proofs and several exits

Let c₁,…,cₘ be rigid free letters distinct from f. Consider a promise fᵈ p ≈ p for d ≥ 1, where ≈ is generated by β and fᵈ cᵢ = cᵢ in contexts with those letters rigid. The following proof also allows the single-step equations f cᵢ = cᵢ instead. Use just f and the indicated letters as free names of p. This includes the symmetric proof problem of [A119](symmetric-proofs.md) and both theory promises of [Two exits §1](two-exits.md#1-two-equivalent-proof-promises).

By [block alignment](symmetric-proofs.md#2-the-two-paths-and-the-last-block) obtain β-reducts of p and fᵈ p differing only in the lengths of blocks fᵃ cᵢ. For the d-step equations the lengths also agree modulo d. For clarity, align the maximal blocks including those of length zero. Reductions on one side replay on the other since these blocks cannot supply binders. Newly adjacent f heads add the same length, copying or erasure moves whole blocks. To compose witnesses join the middle reducts by confluence and replay the two continuations on the outsides. This proves the claim on the generated equivalence. One may search for witnesses.

If the aligned reducts are whole blocks the exit is already known. Otherwise the aligned endpoints have the form p →* fᵈ Q and fᵈ p →* fᵈ R. Strip the d leading f heads on the fᵈ p side. We have the following two ordinary reducts of p, with a distinct fresh hole zᵢ for each block position, and bᵢ its particular letter among the c's.

    R = C[f^aᵢ bᵢ / zᵢ],                fᵈ Q = fᵈ (C[f^eᵢ bᵢ / zᵢ]).

In a finite exit fⁿ b, reducing R to it gives C →* fʰ zⱼ, with bⱼ = b and n = h+aⱼ. Indeed a terminal block may be held as a single free variable throughout the reduction. The same skeleton computation works at Q. The interval list of C up to that variable occurs in R and with shift d under fᵈ Q. The proof of §3 gives

    h ≤ d r(C),            n ≤ d r(C) + maxᵢ aᵢ,                         (3)

where r(C) now counts right depth to any hole. Take the maximum over no blocks as zero. In that case there is no finite exit.

As before, the only other alternative is arbitrarily many outputs. In the nonblock case the second reduction emits d heads, and Q ≈ p since the aligned R and Q are equivalent. Repeat at Q. Thus we have a decision, including the exact ordinary length and letter in the finite case. On the infinite cases return a fixed default if an exit letter or residue alone was requested. This last procedure is invariant under the theory for the letter, and for length modulo d with the d-step equations, by the same alignment. Exact lengths need not be theory-invariant.

## 5. Consequences and limit

The abstract undecidability control of [delayed openings](delayed-openings.md#4-a-stopping-problem-on-abstract-words) cannot give an effective faithful simulation under the β promise. Those words omitted the parent relation to the actual storing push. The calculation also settles termination beyond the guarded queue in [exit programs](exit-programs.md). It supplies no decision off the promises.

For the [§36 instruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#36-allowing-any-effective-collection-of-infinite-runs), enumerate the proofs with f free and filter by this decision. The ones with no finite exit are productive on the open letters. Under that construction's separation and printing results, all the commutation instances T(F,P) are therefore covered by S and P, with the finite ones equal to P. More generally one may use the certified infinite symmetric terms as the list there. With fixed points filled at the letters for single-step equations and d = 1, the installed terms are fixed by substitution. Finite exits give the corresponding supplied points and infinite ones give S. This consequence uses the cited construction as a hypothesis. The decision proof above uses none of it.

**[Q001](../research/problem.md) remains open.** No presentation of every closed fixed class by these terms is known. A decisive extension would handle actual fixedness proofs whose payloads are never reached by ordinary head evaluation, for example the pair of lists in [the masked return test](masked-returns.md). There is no terminal x in such a computation to which §2 applies directly.
