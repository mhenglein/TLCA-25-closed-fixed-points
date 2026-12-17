# Feedback on the proposed fixed point

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824529164) · [Recovery](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824626984) · [Labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824821079) · [Review and replay](../reviews/feedback-levels.md)

Can one use the separated points of [One instruction per level](level-proof.md#the-restricted-schedule) to get a finite count by choosing the row on the candidate solution? **No.** Even if on each closed input with no abstraction reduct we can only recognize some nonempty composition of those rows, the operator has countably infinitely many fixed classes. It has countably infinitely many disjoint cycles of **each** positive period. A version with one specified row of an arbitrary family also rules out a finite searchable cover there.

For the full program, which has the desired uniqueness away from K, the obstruction still applies to any word with at least two different letters. The single row at K is outside this conclusion. Whether P differs from the default there, and [TLCA 25](../research/problem.md), remain open. These are ordinary proofs.

## 1. Statement

Use the literal syntax of [One instruction §1](level-proof.md#1-the-two-programs). Equality means pure β-conversion, even under displayed binders. The variables for terms range over closed terms unless given as free. Write

    I = λx.x       Ω = (λx.x x)(λx.x x)       ⟨x,y⟩ = λs.s x y
    J(t,c,v) = L(⟨t,c,v⟩)                      (pairs nested to the right)
    D = λr i p z.J(i,p,r r S(i) p z)
    Rᵢ(c,x) = D D tᵢ c x                      A_c(x) = J(t₀,c,R₁(c,x)).

Here t₀ = λh.h I, S(t) = λh.t h I and tᵢ₊₁ = S(tᵢ). L is the entire inlined list binder, including its old payload. It has exactly one special link at level zero, giving P = A_K(P) for P = J(t₀,K,Ω). An approved trial at a positive level i links the two packets there with literal parameter cᵢ and final calls on uᵢ and b(cᵢ). The term b(c) is the literal default with a one-step reduction to A_c(b(c)). The two trial inputs equal b(cᵢ) in β by the link and the submitted fixedness proof. Thus all links between the **packets** at positive levels are β-trivial. This holds for both schedules. We use a single schedule throughout any one construction.

A word W(x) = A_{d₁}(… A_{dₘ}(x) …) uses arbitrary closed terms as letters. A zero is a closed term with no abstraction reduct. Let f be any closed binary term, Z any zero and F(x) = f Z x. Suppose

    for every zero y, F(y) = W(y) for some nonempty word W.             (1)

Length and letters can both depend on y. No way of computing them is assumed. We get these conclusions.

* For either schedule there are a fixed length m ≥ 1 and closed programs d₁,…,dₘ giving a word Wᵤ at each u, with F(u) = Wᵤ(u) at **all** closed u. We recover a particular occurrence that can be changed independently in §2.
* For the restricted schedule, for every k ≥ 1 there is a closed term Sₖ such that f z iterated k times fixes Sₖ z t for all z,t. At Z the map t ↦ Sₖ Z t reflects β-equality and its image has one representative per selected cycle of exact period k. Distinct labels modulo β give disjoint cycles. Thus F has exactly countably infinitely many fixed classes, taking k = 1. A single operator is covered by taking f independent of z.
* For the full schedule the same conclusion holds if F fixes no b(c). In particular this applies to any constant choice of a word with two inequivalent letters, or if the recovered word at each b(c) contains two inequivalent letters. More precisely, a label on which the cycle proof can fail must give a fixed default, and every letter in all k blocks there equals its parameter.

## 2. Recovering one independent occurrence

First the constructors jointly cancel in **both** schedules. From Rᵢ(c,x) = Rᵢ(d,y), i ≥ 1, expose the first binders. The [exact list kernel](finite-without-return.md#reading-a-finished-forest) gives c=d, since all edges preserve the parameter of such a packet. If x and y differ, apply [One instruction (1)](level-proof.md#2-the-comparison-down-the-recursive-levels) in both orders. Each operand must then equal a trial end in that parameter class. Both are therefore b(c), impossible. For A use the same argument with (3) there. At level zero the only special link also preserves its parameter. No assumption about P versus b(K) occurs in this cancellation.

Consequently a word on a zero, including the empty word, cannot equal **any** one-row fixed point. Cancel against its fixed equation until the zero would equal a binder. Similarly two words on the same zero agree only at equal lengths with equal corresponding letters. The first packet in a word on a zero, and the old packet of any subsequent R level over its remaining suffix, are outside every print component. At level zero the only possible contact would require a binder-producing R₁ call to equal Ω or, by cancellation, its operand to equal P. At positive levels contact requires the operand to equal a trial end. The filler tag differs from all the level numerals.

We prove there is a finite expression T with the following two properties.

    T(z,u,u) = f z u                         openly in z,u
    T(Z,u,p) = Wᵤ(p)                         openly in p for each closed u.       (2)

**One completed comparison.** Join f Z Ω with a literal word on Ω as in (1). Continue to the following form on the word side.

1. Follow the old payload of each A, then the old payloads of finitely many R levels that have been opened. Use a finished [finite forest](finite-without-return.md#cofinal-finite-forests) at each such binder. Its old payload is still a literal triple. Normalize the level numeral. Allow independent reducts of all parameters and new prints.
2. Stop each such descent at a pending D₁ D₂ t c x. Both copies of D can have changed internally. Finish their forests under their four binders too. Their old payloads are the unchanged open normal form ⟨i,p,r r S(i) p z⟩. Their auxiliary payloads are closed and independent of these four names.
3. Continue on x down the remaining word in the same manner. The last x is Ω.

Here is why this form is cofinal. Start on the literal word, normalizing the indices in it. Advance every already exposed forest by the waves of A123, including the forests under the two sets of four binders. Make full developments inside the auxiliary payloads and parameters. At each pending call also finish the four supplies, exposing one more forest and leaving a pending call with two copies of the advanced second generator. The substitution acts on just the open old triple. Normalize any new index. Working from the inner components out, each wave extends development of **every** old redex. In particular the old D₁ D₂ redex is included and neither an old suffix nor an old generator needs to be restored to an earlier spelling. Each result has the stated form. The iterated full development argument of A123 puts some wave beyond the prescribed finite join. Initial normalization of indices is harmless by confluence. The number of opened levels can differ between presentations.

Track the two arguments in the other arm, including all continuations. Each surviving mark is a whole closed zero. It cannot supply a binder. Removing the internal steps gives an open reduction of f z u with the marks replaced by the corresponding free letters. For the analysis at Z we may first advance surviving z marks independently to the actual reducts of Z seen at the endpoint. These choices are made once. The u marks had filling Ω, whose only reduct is itself.

Closed zeros in a finished forest can occur only inside payloads. The exterior is normal code, binders or contains the free observation name after the binder is opened. In an old triple the partial pairs have variable head or are binders. At a pending call all nontrivial prefixes through D₁ D₂ t c x can reach a binder. The open old triples of both generators are normal. Hence changes in their auxiliary payloads still have no dependence on the four local names. No mark can straddle a boundary along the descent.

**Reading the assignments.** At any one completed forest the [A123 score](finite-without-return.md#3-reading-changes-of-the-input) gives, in the free abelian group on packet components,

    sum of classes of the present payloads
      = class of the required old packet + sum of the fixed offsets.      (3)

An offset is one end of the edge at a level of an expansion, counted once per expansion. The same formula works under any new filling for which this forest is convertible to the required binder. The multiset on the right has one more entry than the number of offsets. Each offset class has just one β-class, except possibly the pair of special ends.

Start at the top A. For each zero y the required old packet comes from some word on y. By (3) one slot gives this packet **in β** since the packet misses all print components. All other slots can be assigned to the offsets, choosing a β-class at each. Each fixed assignment is a computably enumerable (c.e.) β-saturated test of y. Quantify existentially over the required letter, remaining finite word and conversions. There are just finitely many assignments, even though there are infinitely many possible words. By [finite zero avoidance](zero-return.md#2-all-zero-arguments) one assignment holds everywhere. In brief, if each of finitely many c.e. saturated tests misses some term, a self-referential search returning a counterexample to the first success, or Ω on seeing its own binder reduct, cannot do either. It gives a common missing zero.

At Ω the selected slot is forced to be the original one. Each auxiliary slot is therefore in its original β-class for every zero y, even when a special end was among the offsets. Project the old triple. This identifies its parameter and gives the obligation R₁(d,Y) for its last field, with Y a word on y, possibly empty. Repeat at every exposed positive level. At each stage use the established obligation on zeros only. There is no ambiguity from a different existential witness, by cancellation of R and uniqueness of words on a zero.

At a pending call expose its first four supplies. This gives exactly the forest under the first generator, with its old packet now using D₂ D₂ for the next call. Apply (3) again. The offsets are unchanged by the supplies, so every auxiliary payload of the first generator has its original β-class **before** those supplies. Its original open triple was untouched. The generator can therefore be restored to D by β-conversion under its four binders. The obligation on the new last field permits the same argument once more, now restoring the second generator. With both restored, cancellation of the original pending R call gives the obligation on x itself. This step accounts for arbitrary internal work in both copies.

At a visible next A the word on a zero cannot be empty, since that A is a binder. At the last Ω no proper subterm can carry a zero mark. If this Ω were independent of u it would have to equal some word on Ω I, impossible even for the empty word. Thus it is exactly one u mark. Replace just that occurrence in the open endpoint by p. This gives the first equation of (2). At each A take the lifted old parameter as dⱼ(u), with Z restored and abstracting u. These are closed programs. Reassembling the binders from the inside out gives the second equation openly in p on zeros. Indeed the auxiliary conversions and the restored generators do not involve this new p. The old position with a free continuation uses precisely the original sequence of forest expansions. We never cancel a context on the basis of agreement at one filling. The second equation is itself one c.e. saturated test on the closed u, with p held free. Avoidance extends it to every u. This proves (2) without an ω-rule.

**Qualification about changing letters.** If on every zero the word has two unequal letters, we know this of the recovered word there by uniqueness. This alone does not exclude a fixed default. By the [key tester](nested-lists.md#1-from-the-proposed-count-to-the-first-obstruction) choose e(y) = K exactly when y has a binder reduct. The word A_K A_{e(y)} has different letters on every zero, yet fixes b(K) on that input.

## 3. Following a single input through arbitrary earlier work

For the price j use the least sum of parallel β rounds to one common reduct, infinity if there is no join. We need the following strengthening of [One instruction (1) and (3)](level-proof.md#2-the-comparison-down-the-recursive-levels). Put C(ξ) = A_c(ξ) or Rᵢ(c,ξ) at i ≥ 1. Let V(ξ) be **any open reduct** of C(ξ). Let C′ use any d instead of c and the same constructor and level. In a join of V(X) and C′(y) of total price n we have

    j(X,y) ≤ n       or       j(X,v) + Wⱼ ≤ n for some approved end v at j.      (4)

Use both ends v = uⱼ,b(cⱼ) with the same Wⱼ. No price for the earlier open reduction is added.

First, ξ occurs exactly once in every such reduct, never as operator of an application. Here are details of the needed one-sided version of [joint projection](ordered-links.md#2-actual-joins-including-unfinished-reductions). Factor to the actual endpoint by weak head steps followed by restricted rounds. At a forest head stop with at least two operands left the old wrapper or a print and the tail are the last two operands, the prefix has no marker. Completed front steps moved the old wrapper into the first child. With one operand left the pending body is another forest with a fresh variable for the final tail, with the old root wrapper in its new first child. Descend into the smaller body or tail. Tail applications stay split at a forest operator. Terminal generators have no marker. An old wrapper retains its variable head. A pair keeps each field once. At an R call before all four supplies the mark is just its last operand. Afterwards it is in the next call of the sole old packet. Induction on endpoint size gives the assertion, including reductions under pending binders. It follows that a subsequent paid parallel round at any filling splits into an exterior open round and at most one interior round on the filling. No redex can straddle the boundary, and parallel substitution follows the single surviving copy.

For (4) retain the stronger invariant of a common endpoint U(X′) with C(ξ) →* U(ξ) openly, X reaching X′ in a rounds and the right literal C′(y) reaching U(X′) in b rounds, n = a+b. This follows by the splitting just proved. Use induction on n and then endpoint size.

* At a pending R endpoint take the last operands. Both head stops still have them. The left one is X′ and the right one comes from y in budget b.
* At a binder use the matched expansions of [Ordered links §2](ordered-links.md#2-actual-joins-including-unfinished-reductions), on the left factoring **openly** before filling X′. The exterior forest stops and the two children of each tail are unchanged by that filling. The left old packet is therefore compared inside the common endpoint with a right old packet or a right raw print, still with budget b on the right. With the two old packets project to the next R level at a strictly smaller endpoint. At A the old packets must meet each other by [the unique address at zero](level-proof.md#2-the-comparison-down-the-recursive-levels). Even a first discrepancy at another address would require a path preserving the level numeral to that address.
* At a positive level against a print the selected left subterm is an open reduct of the old packet filled with X′. Start that token comparison at this very subterm with **zero** further left rounds. The right raw arm costs at most b. Apply [the forced prefix calculation](fixed-endpoint.md#forcing-both-charged-prefixes) there. The advance to a normalized index and the decode after the compulsory raw prefix cost at most 1 plus the decoding bound on the left, whereas the right saves at least the list address plus three. The net saving is at least Wⱼ. Split the added left rounds at the marker again and append the interior work to the a already paid. The packet numeral must agree, so this is a trial at the current positive level. Project the next R fields and apply induction at the reduced total. A direct comparison now gives the second alternative of (4). A later changed opponent gives that alternative with its own saving.

This uses the sum at **one** matched pair. In particular the uncharged exterior on the left does not allow charging a left print.

## 4. A labelled solution in each row

Take k ≥ 1. Define T₁ = T and

    Tⱼ₊₁(z,u,p) = T(z,(f z)ʲ(u),Tⱼ(z,u,p)).

At p=u this gives (f z)ᵏ(u) for j+1 = k. At Z and closed u the independent version with p free is the word of length n=km with blocks

    W_{Fᵏ⁻¹(u)} … W_{F(u)} Wᵤ.                                          (5)

Fix H ≥ B ≥ 2 with B from the restricted test. For the full schedule any H ≥ 2 will do. Put g = nH+6 and let Iᵍ mean g separate operands. Use fresh names and write

    J₀ = λa b c.a b
    Tₜ* = λa d w v.v a (d Iᵍ d w) (Ω t)
    N(M) = λu₁ … u_g d w.w M d w J₀
    X(M,L,t) = N(M) Iᵍ N(L) Tₜ*
    M(z,u) = λp.Tₖ(z,u,p)
    Sₖ z t = Θ(λu.X(M(z,u),M(z,u),t)),

with any fixed-point combinator Θ. The first g binders of N are unused. For identical halves X unfolds to M applied to itself in the sense X(M,M,t) = M(X(M,M,t)). Thus u = Sₖ z t satisfies u = Tₖ(z,u,u) for every closed z,t. At Z first take the actual closed u. By (2) we may use M = λp.(5)(p) literally in both halves. Denote the resulting literal probe by Xₜ. It equals u. Its letters may depend on u, and need not equal those of a different probe.

**The left sources.** Fix this word and t. At phase 0 admit X(M′,M″,t′) with independent reducts of M and with t′ a reduct of t. At phase a, 0 < a < n, take the suffix after removing a letters, reduced arbitrarily with its operand free, then filled by a phase 0 source. All sources at one phase are convertible. Each phase is A of the next phase with the corresponding letter, going round cyclically.

Comparing a source at phase a with literal A_d(y) at price r gives a source at the next phase comparing to y at price ≤ r−gₐ, or to some trial end v at price ≤ r−gₐ−Wᵢ, where

    g₀ = nH,        gₐ = 0 for 0 < a < n.                              (6)

For positive phase, split the open suffix into an outer reduct and an inner suffix reduct by §3, and apply (4). At phase 0 a common binder forces g+2 supplies. Through these supplies the head w is still bound until the last round. The body can work inside M′ and the arguments can work inside M″ and t′, but d is used just once, protected by w. No two successive supplies can be contracted in one parallel round. After the charge the term is

    T_{t″}* M₁ N(M₂) T_{t″}* J₀

for new reducts. Advance by four head steps at the tag, three at J₀ and one at M₁. This gives the open word reduct in M₁ with X(M₂,M₂,t″) substituted. By the [parallel rectangle](join-cost.md#1-what-changes-when-we-apply-f) these eight steps increase the other budget by at most eight. The net deduction is g+2−8 = nH. The remaining calculation is exactly (4) with the first letter exposed. This also covers n=1.

## 5. Why a trial cannot intervene

In the restricted schedule each literal trial end v has a return v = U(v) through some word of length l ≥ 1 at price C with C < Wᵢ and C < lH. For the b end use its one-step return and Wᵢ > 1. For the submitted end use the actual additional certificate. No relation between the letters of U and (5) is needed.

Let p₀=0 and pₐ=(n−a)H at the other phases. Passing from a to its cyclic successor b gives p_b = pₐ+gₐ−H. If any source Y at phase a meets any trial end, minimize

    j(Y,v) + pₐ + Wᵢ

over all phases, variants and trial ends. Append the return of v by triangle inequality. Apply (6) at each letter. The current price plus its phase credit drops by H per letter, with an extra Wⱼ on an exit at trial j. An exit would give a new candidate for the minimum with its Wⱼ already paid, at cost at most j(Y,v)+pₐ+C. This is strictly cheaper. If no exit occurs, after l steps add Wᵢ for the original end. The new candidate is strictly cheaper since C < lH. There are thus no trial hits. In particular a phase 0 source compares with any literal word of length l only at cost at least lH.

The stated schedule requires Wᵢ to exceed both Cᵢ and the submitted fixedness price. That latter price cannot be zero. The finite literal input would then be syntactically its own proper superterm A_{cᵢ}(uᵢ). Thus Wᵢ > 1 without any change to the program.

In the full schedule use cancellation instead whenever possible. A source at any phase equal to a trial end equals b(cᵢ). Cancel the equation at that phase against b(cᵢ) = A_{cᵢ}(b(cᵢ)). This forces equality of its letter with cᵢ and of the next phase with b(cᵢ). Continue round the word. Thus the original u equals b(cᵢ) and every letter equals cᵢ. In particular the final block of (5) gives F(u) = u. This proves the asserted no-hit condition in the absence of such a fixed default.

## 6. Comparing labels and phases

Assume no trial hit on the left. First let t ≠ s. Minimize the price of a comparison of a phase 0 variant on the left with literal Xₛ, supposing there is one. The right word is allowed to be different. Until the last supply on the left the final operand is a tag for t up to reduction. By exact weak head factorization the final operand on the right at any common application comes from one of

    Tₛ*,       J₀,       Ω s,       Xₛ.

Two tags agree only if their arguments agree, by the rigid Ω subterm. The other three possibilities have respectively three, zero and one leading binders available before a body with no abstraction reduct. In the last case use the literal first A binder and its permanently reducing forest. None can match the four binders of the tag. This forces payment of g+2 on the left even when the endpoint is an application.

Advance the left by eight as before. The common endpoint is now a binder. Factor on the right to the literal first binder (5) applied to Xₛ at no extra price. Indeed the four tag steps and three J₀ steps leave the whole Xₛ untouched in argument position until the M step. Project n letters by (4) with no exits. This gives a new phase 0 variant comparing to Xₛ at least nH cheaper, impossible. This proves reflection. Preservation of equality follows from the closed map Sₖ Z.

Finally suppose Xₜ = Fʲ(Xₛ) for 0 < j < k, allowing s=t. Spell the right as the **last** jm letters of its literal (5) around Xₛ. Minimize over the same left variants. The common binder forces the delay. Project jm letters with no exits. The left is still a binder because the suffix is nonempty. Thus the new right Xₛ can be factored to its entire literal word for free. Project the next n−jm letters. On the right this leaves exactly the original last jm letters around Xₛ. On the left we are back at phase 0 at strictly smaller price. This is impossible. Two orbits returning in k steps can intersect only through such an offset or an equality of the initial elements, by applying further iterates. This proves the exact periods and disjointness, including for divergent labels.

## 7. Covers and the remaining question

Suppose a family G(c,x) satisfies (1) in row K for the restricted schedule. Choose a nonconstant e with e(Z) = K, for instance testing equality to Z by the key tester. Use f z x = G(e z,x). Let a c.e. β-saturated relation D(c,x) contain every fixed answer of G outside any specified finite set of parameter classes. For each closed t,

    D(e z,S₁ z t)   or   e z equals one of the finitely many exceptions

covers every z. Each exceptional equality is proper by nonconstancy. Avoidance gives D(K,S₁ Z t) for every t, hence infinitely many different answers. In fact infinitely many other row parameters have infinitely many fixed classes. Use a computable sequence of different normal numerals as labels. Existence of a collision between two different indices in row z is one c.e. saturated test, failing at Z. Avoid it jointly with the finite exceptional equalities and any prior choices. The same consequences hold for the full schedule under the no-hit hypothesis of §5.

The proof rules out the [searchable cover construction](exceptional-row.md) for these actions, including arbitrary feedback through a finite number of restricted layers on each zero. The full single-letter program has the opposite control. By uniqueness off K and zero avoidance, its closed uniform selectors take the default even at K. For example precompose with the same e and use equality with b(e z). Thus label collapse there is real. It tells us nothing about whether the **different** candidate P equals b(K). The next test must use a property of an actual approved proof at a spelling of K, beyond its two prices or the presence of other uniform solutions.
