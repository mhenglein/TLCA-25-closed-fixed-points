# Changing a parameter without increasing either proof length

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7823476941) · [Keys](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7823607900) · [Forward paths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7823720701) · [Transport](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7823829269) · [Review and checks](../reviews/parameter-proof.md)

Can we get an exceptional fixed point by inspecting actual proofs? The proposed [printer](nested-lists.md#6-what-the-narrower-schedule-still-requires) has a unique fixed class off one parameter K. It also gives an explicit fixed term P at K. If P differs from the default there, [Nested lists §1](nested-lists.md#1-from-the-proposed-count-to-the-first-obstruction) and [C027](../research/claims/C027.md) give every positive finite count. The problem is that an approved proof at another spelling of K could identify P with the default.

Here is a restriction on **any** such construction. Every fixed class at K has representatives with uniformly short proofs at every spelling of K, measuring both arms in parallel β rounds. Yet if the exception survives, even the **smallest input term** witnessing a nondefault class at those lengths must exceed every computable bound somewhere. This happens among the forward reducts of each spelling of K and among its ancestors separately. Thus neither proof lengths nor any computably bounded depth of the written proof can protect P in the proposed approval scheme. The actual scheme can read the entire syntax. Its separation and the [original count](../research/problem.md) remain open.

These are ordinary arguments in finite untyped λβ with a focused Lean check of the transport. All term quantifiers include divergent terms. Write = for β-conversion, →* for forward reduction and ⇒ for one parallel round, allowing idling. Use syntactic comparisons up to bound variable names. A zero is a term with no abstraction reduct.

## 1. The same two lengths

Write H_c(x) literally for H c x with H closed. A witness at (r,s) consists of two paths

    x ⇒ʳ W ⇐ˢ H_c(x).

A witness for a **class** may use any spelling x in that class, with c prescribed literally.

**Transport.** For r,s ≥ 1, the set of fixed classes witnessed at (r,s) is identical at any two convertible parameters. No bound on their conversion is required.

Choose a β walk c₀,…,cₘ changing one redex at a time in either direction. Take the walk through a common reduct so all terms stay closed. Write u ~ v when they have a common reduct at (r,s), in that order. Adjacent parameters satisfy this relation. It is reflexive and compatible with simultaneous application in both arguments, by the parallel application clause in [the definition](../formal/FrontierResearch.lean#L112). It need not be transitive.

Given x ~ H_{c₀}(x), set

    X₀ = H_{c₀}(x),       Xⱼ₊₁ = H_{cⱼ₊₁}(Xⱼ).

Then Xⱼ = x and, whenever cⱼ ~ t,

    Xⱼ ~ H_t(Xⱼ).                                                       (1)

At zero, compare c₀ with t and x with H_{c₀}(x) simultaneously. At the next step first use (1) at t=cⱼ₊₁. This gives Xⱼ ~ Xⱼ₊₁, so compare those arguments and cⱼ₊₁ ~ t simultaneously. Put t=cₘ at the end. Use the reversed walk for the reverse inclusion. Omitting the initial layer would require a comparison of x with H_{c₁}(x) at the original lengths.

The same argument works for a literal two-hole template by simultaneous substitution. The Lean check is for application, including on open terms. On a forward walk only r must be positive and on a backward walk only s. These refinements concern transport in the given direction. In particular, the upward-closed set of attainable positive pairs and its minimal elements are invariants of the **parameter and fixed classes together**. A fixed spelling of x need not inherit a short proof.

## 2. Impossibility for bounded inspection

Let K have undecidable β-class. Write b(c) = G G c for G = λd t.H t (d d t). This is a literal two-contraction witness at (2,0) everywhere. Let P be any fixed point at K. Fix positive r,s large enough to witness both P and b(K), with r ≥ 2.

Consider a computably enumerable (c.e.) approval rule on actual proofs with these lengths. Suppose

* it approves **every** such proof at every literal c ≠ K,
* approval of a valid proof implies x = b(c),
* it may read all of c, but uses only the top g(c) levels of the two proof trees for a total computable g.

Here the trees record the literal paths and the parallel contraction decisions on them, with no annotations giving information about deeper subtrees. One may include all intermediate terms to that depth. A c.e. predicate of the truncated data suffices.

**Then P = b(K).** Test the rule on the proof of b(c) padded to (r,s) and surrounded on both paths by n = g(c)+1 unchanged layers H_c. This is a proof for H_cⁿ(b(c)) since H_c commutes with its own iterates. Its approval is c.e. in c and holds off K. Thus it holds for some c = K, or we could decide the class by dovetailing approval and equality. At this c take the proof for the class P by §1 and put the same n idle layers on both sides. The observations agree. Approval forces equality with b(K), as claimed. This includes rules using just the two lengths and an arbitrary search on the literal parameter.

For [the printer](nested-lists.md#6-what-the-narrower-schedule-still-requires) the second condition is supplied by the printed link and the two actual fixed equations. The first is coverage **of proofs**, stronger than just hitting every fixed class by some proof. The printer has this coverage off K when all finite scripts are tried there. Its cutoff by full script number does not satisfy the stipulated inspection bound.

### The true minimum sum

There is also an obstruction without padded proofs. Assume H_c(z) reaches a binder by open weak head reduction at every c, as in the proposed printer, and suppose there is only the default fixed class off K. Suppose a c.e. test on (c,m) must approve the **minimum sum** r+s of the two lengths for each literal fixed input off K. Assume approval at that minimum for a fixed input forces it to equal b(c). Then P = b(K).

Indeed, for c ≠ K and any m ≥ 2 use fresh names and m−2 separate copies of I = λv.v to form

    U = λu₁ … u_{m−2} g w.H c (g I … I g A),       q = U I … I U A,

with the u's and w unused and A closed normal. Then q →ᵐ H_c(q), so q = b(c) for every choice of A. Choose A outside the finitely many classes of last operands of applications along the open weak head path of H_c(z) up to its first binder, after substituting b(c) for z. There are infinitely many normal numerals to choose from.

Every reduct of H_c(q) that is an application has a last operand in this finite set by [exact weak head factorization](../research/claims/C019.md). The open head path works unchanged after substitution, and a restricted suffix from an application only reduces its two parts separately. In fewer than m parallel rounds q still has last operand A. Only one of the m initial supplies can be consumed per round even when the body reduces under binders, since the next application is not yet a redex at the start of the round. Thus m really is the minimum sum.

For any alias c = K take X representing P at (r,s) by §1. Put Q = (λu v.X) I A with unused binders, choosing A by the same finite exclusion with P in place of b(c). The minimum for Q is at least 2 and at most r+s+4, by paying two on both sides and using the proof for X. Now require simultaneous approval of **all** m from 2 through r+s+4. This c.e. predicate holds off K by the previous paragraph and hence holds at some c = K. There it covers the true minimum of Q. This argument allows arbitrary test behaviour on numbers which are not minima. It does not claim the same result for a rule inspecting the actual minimizing derivations.

## 3. Two zeros and literal forward paths

Write D(U) for all forward reducts of U, including U. For an acceptable numbering of partial recursive functions put Sᵢ = {e | φₑ(e) halts with value i}, i=0,1.

**Claim.** There are distinct closed zeros Z₀,Z₁ and a computable sequence of closed zeros Yₑ such that Yₑ = Zᵢ iff e ∈ Sᵢ. For any context M taking closed terms to closed terms and any finite nonempty lists of spellings Uᵢⱼ = M(Zᵢ), we can compute Vₑ with

    M(Yₑ) →* Vₑ   always,           Uᵢⱼ →* Vₑ   for all j if e ∈ Sᵢ.      (2)

In particular whenever M distinguishes the zeros, even D(U₀₁), D(U₁₁) are effectively inseparable. From indices of disjoint c.e. supersets one can compute a term in neither. Indeed use a program with its own index e by the recursion theorem, returning 1 on enumeration of Vₑ in the first superset and 0 on enumeration in the second. Either event contradicts disjointness by (2). This also works with the intersection over j on each side. Conversion alone in (2) would be insufficient for this argument about D.

### Construction

Use Ω = (λv.v v)(λv.v v) and the literal list L of [A123 §2](finite-without-return.md#2-normal-generators). Choose disjoint normal numerals A₀,A₁ and Bₑ for all e. Repeat each pair (i,e) cofinally among list addresses k by a computable schedule. At k use front output Aᵢ and back output Wᵢₑ τᵢₑ. Take distinct normal numeral tags τᵢₑ and let Wᵢₑ wait for e ∈ Sᵢ, then return λt.Bₑ.

On failure Wᵢₑ never exposes a binder. This is ordinary λ-simulation with an unbounded search, for instance the [guarded machine](proof-bounds.md#2-a-machine-that-keeps-the-invariant) releasing the desired term. The enumerator of **syntax** always terminates. A failed back is a zero with permanent last operand τᵢₑ. Failures cannot connect different colours. On success the back reduces to Bₑ, also for the actual output program at the numeral by confluence and normality. The A123 kernel now gives the claims on classes for

    Zᵢ = Ω L(Aᵢ),          Yₑ = Ω L(Bₑ).

Indeed Bₑ is incident only to its successful colour, if any. Failed backs for different (i,e) have no common reduct because of their tags. The Ω prefix never changes and cancels by confluence.

### From arbitrary spellings to the same target

Join each Uᵢⱼ with M(Zᵢ). Lift the path from M(Zᵢ) with Zᵢ marked. No marked copy can supply a binder, so every exterior step works with a free variable in place of the marks. Each endpoint is a reduct of Uᵢⱼ and consists of some reduct of M(z) filled independently by reducts of Zᵢ. Join these finitely many **open** reducts to one open expression. Replay the continuations on the filled terms, duplicating or deleting the fillings as the open steps require. If no variable survives we already have a target for every e.

All surviving fillings have form Ω followed by a reduct of L(Aᵢ). Lift the latter reductions to L(w) with a free old payload w. The old Aᵢ is normal and always protected under the variable head a in a wrapper a Aᵢ. No reduction consumes it as an operator. Join the finitely many open reducts and finish to a common finite forest by [cofinality](finite-without-return.md#cofinal-finite-forests), which works equally with this free payload. The one old wrapper occurs once in the finished forest. A front expansion moves it to the root of a new child, and a back expansion leaves it alone. The same open forest is available from L(Bₑ) with w filled by Bₑ. All preparatory joins are effective by search under the stated promises.

At the old slot take a front step to enter a fresh child with empty tail. Choose reserved levels for both (0,e) and (1,e) beyond this, on a single descending chain. From Bₑ always expand by fronts through the later of these levels, normalizing the new indices and the front prints. At each step the old payload goes down to the next child. Use this result to define Vₑ in all the surviving positions. No test of e has been made.

From Aᵢ use the same path except at its own reserved level k. There the current root payload is Aᵢ and its tail is still empty. Expand that tail by a back instead. If e ∈ Sᵢ, this gives precisely the front result for the Bₑ path, with root Aᵢ, new child Bₑ and the same terminal. This is [the pair of expansions (1)](finite-without-return.md#2-normal-generators). Continue by fronts. This proves (2). The construction is simultaneous for finitely many contexts by using the same e and taking one target per context.

### A consequence for a finite fixed set

Suppose M(Z₀), M(Z₁) are distinct fixed points of some F with finitely many fixed classes. There is a computable infinite sequence of indices e such that the trajectories of M(Yₑ) under F are pairwise disjoint and never meet any fixed class, modulo β. The finite list may be hardwired. For each new e, use the recursion theorem with parameters. Wait for any iterate including the zeroth to meet the given list or an iterate from an earlier selected trajectory. This test is c.e. If it meets a listed point, output i choosing M(Zᵢ) different from that point. If it meets a previous trajectory output 0. Either event contradicts Yₑ = Zᵢ and fixedness, for the second by induction. Thus the wait never ends. Repeated indices are automatically excluded. This argument only needs the first part of the claim. It supplies **nonfixed** trajectories and gives no contradiction to finite exhaustion.

## 4. How large must short witnesses be?

Say K is a key if for each c.e. β-saturated predicate T on closed terms there is a closed M with M(z) = K iff T(z). It suffices to test equality of two arguments by equality to K, by [the searchable equation construction](joint-images.md#2-one-exceptional-equivalence-class).

Let A be any c.e. set of literal spellings containing every c ≠ K. It may depend on actual syntax.

1. **Descendants.** If K is a key, A meets the common forward reducts of any finite nonempty list of spellings of K. Choose M testing z = Z₀ and use (2) with these spellings and any spelling of M(Z₁). Then Vₑ = K iff e ∈ S₀. Membership of Vₑ in A holds outside S₀ and must hold somewhere inside too, since otherwise the complement of S₀ would be c.e. There Vₑ is an actual common reduct. One may impose finitely many such c.e. conditions by intersection.
2. **Ancestors.** For arbitrary K, A contains a spelling c reducing to any one prescribed spelling K′ of K. Choose B ≠ K. Use the program recursion theorem to generate a waiting term c whose program knows its entire literal syntax. Race enumeration of c in A against a β proof c = K. On the first event release literal K′ and on the second release B, with fixed tie priority. This uses a computable compiler of the [wait](proof-bounds.md#2-a-machine-that-keeps-the-invariant) from an index to closed syntax. The program can construct that syntax on its own index. The second event cannot win, since it would give K = B. If neither happened we would have c ≠ K and hence c in A. Thus the first wins.

Assume now H_c has just b(c) fixed off K, and H_K fixes P ≠ b(K). Use the same positive lengths r,s as in §2. For each literal c = K let l(c) be the smallest size of x with a witness at (r,s) and x ≠ b(c). Use any effective finite syntax with finite computable size balls. The minimum exists by transport, taking the class P.

**Size bound.** For every total computable g on syntax there is an alias c = K with l(c) > g(c). We can require c to reduce to a prescribed K′, or for a key we can instead require c to be a common reduct of prescribed spellings. In particular there is no computable upper bound in the length of c, even on either one of these directed families for the key in the construction.

Indeed enumerate the set A where every x of size at most g(c) with a witness at (r,s) agrees with b(c). The witness test is decidable for given x,c by finite branching at both prescribed lengths. On the finite resulting list wait for all the conversions. This is a c.e. test and holds off K by the assumed uniqueness. Apply the preceding conclusions. We simultaneously exclude all nondefault classes at those lengths, without assuming a finite count at K.

The effect holds even for comparisons supplied with the actual two-step fixedness proof of b(c). The extra data can be computed from c. The bound can depend on that proof. It cannot depend without restriction on a proof naming the unknown x. There is a useful check on the distinction. Any given valid proof for x permits an effective search for **either** a proof c = K **or** a proof x = b(c), assuming the uniqueness hypothesis. Thus a computable search time bound exists as a function of the entire valid proof, by running the search on valid scripts and returning zero on invalid ones. This is consistent with the result about l.

## 5. Every surviving exception would itself be a key

Keep the hypotheses of §4 with K a key. Given any c.e. saturated test T(z), choose a closed r by ordinary self-application satisfying

    r(z) = K    iff    T(z) or ∃n ≥ 0, H_{r(z)}ⁿ(P) = b(r(z)).

First express the right side with a separate argument for r(z), then take a fixed point of the function returning the corresponding tester on z. The second disjunct is impossible. It would give r(z) = K and hence P = b(K). Thus the orbit of P at this parameter never reaches the default. When T fails, it cannot even reach a fixed point by off-key uniqueness. When T holds, it is stationary at P. In particular

    H_{r(z)}(P) = P    iff    T(z).

This proves the assertion. The same r works for a given c.e. list of nondefault points by including the existential over the list. Taking T(z) to be z = Z₀ in §3 gives simultaneous instances of (2) for K versus an off-key parameter and P versus a term never reaching a fixed class in that other row. Only the K side supplies a fixed output of this latter test. The comparison does not give two distinct solutions of one fixed equation.

### What is still missing

The [synchronization test](synchronous-phase.md) gives expensive comparisons on representatives below fixed terms. Here one can minimize over all representatives of the same fixed class and transfer the positive lengths unchanged, at potentially unbounded cost in syntax. The two statements concern different quantifiers.

Freeze approvals based on parallel lengths, minimum sum under the binder hypothesis, or bounded observation of proofs as in §2. For the full script cutoff the decisive missing implication is a separation argument **before** assuming P ≠ b(K). Can a crossing at an approved proof force a smaller crossing using that proof's actual syntax, even when its parameter is recognized as K only later? The size obstruction presupposes separation and cannot supply it. No finite count above one has been proved or excluded.
