# Comparing substitution histories on the two arms

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7843651605) · [Interior copies](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7843980093) · [Second reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7844025399) · [Checks](../reviews/ordered-origins.md)

Can one keep the order of origins, discard some of the costs charged in [Release balance](release-balance.md) and admit all required proofs of fixedness? The earlier obstruction read an application and needed a positive price on each occurrence of the tail generator. Here even a history comparison with **no charge on any initial binder or variable** can preclude a finite count.

For either rule in §1 the list has **countably infinitely many closed fixed classes**. A closed term injects the entire closed β quotient into them. This includes rules accepting by ordered deletion as in §2. With the negative certificates the protected call stays separate, but even arbitrary additional approvals satisfying the comparisons do not give a finite count. The price of the application used earlier can stay bounded in every column of a row. Instead read a free head, with the field name passed inside a constant function.

These are ordinary arguments in pure β, including divergent terms. The operator accepting all [Meeting prefix](meeting-prefix.md) certificates has a different program. Its separation and [TLCA 25](../research/problem.md) remain **open**.

## 1. Two projections of histories

Use the single list of [Release balance §§1,4](release-balance.md#1-the-terms-and-the-paths), with the heavily guarded decoder there. Here is the notation. Use I = λx.x, t₀ = λh.h I, s(t) = λh.t h I. Before installing p=f, q=g, write

    Gₐ(t)     = q p q a t
    Hₐ(t,x,v) = p p q a t (a x) v
    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (Gₐ(s(t)))) v)
    g = λp q a t.Hₐ(s(t),U₀(t),Gₐ(s(t))) Gₐ(t)
    B[x]      = λa.a D (Hₐ(t₀,x,Gₐ(t₀))).

The tag D is the literal normal tag there. V and U₀ are the two normal print templates, with no a. Set F = λx.B[x], S = A A I with A = λl v.B[l l v]. The back prints S and the front an approved x or S. At an approval take the actual reductions

    l : x →* T[U] ←* B[x],                 r : x →* U,

where T is finished, U is the old payload and r is the restriction of the right arm. Each other payload has a path from its raw print on the right arm. Every print is fixed and equals S by opposite expansions and the supplied fixedness proofs. This uses no negative tests.

Fix a natural number σ for the program. A root contraction with application price j and binder price b adds **j alone** to the result root. Substituting at a variable of price v adds **v + σ b** at the inserted root. All other prices travel with their sites. Use the following minima on spellings.

1. When σ = 0 give every site at least one.
2. When σ ≥ 1 give every application at least one. Variables and binders may start at zero.

Either minimum persists. In particular a resulting application always retains an application site. For a trial give finite initial prices on x respecting these minima. Require entrywise domination on U from l over r, both starting with these same prices. On each other already supplied payload require domination from l over the actual raw path starting at the minima. Raw terms are taken with their actual index expressions. Use m leading identity guards per node in the code, with m larger than every initial price of the chosen input, including when that input is S at the minima. All checks are finite. Use the same index recursion as in the cited installation. Any subset of the passing instructions with an effective schedule suffices.

## 2. How much order the test can keep

Give each site a word. In a contraction prefix j R[b] at the result and v A[b] at each insertion, using the old words of those sites. R and A are brackets containing a whole word. These are the [ordered rules](splitting-heads.md#getting-an-old-operand-edge). Score a letter by a nonnegative integer, a concatenation by addition, R[b] by zero and A[b] by σ times the score of b. This gives exactly §1. For example with σ = 1 one may count just the original application symbols having **no R bracket** above them.

An ordered test can require the right histories to be obtained from the left by deleting letters and whole brackets, with the same option recursively inside retained brackets. Require initial scores as in §1, using the exact minima for raw comparisons. Every such test implies the inequalities by induction. The same proof applies to any refinement that still implies those inequalities for one fixed σ, even with different history witnesses for different approvals. One cannot infer injectivity on sites from equality of full words. In (λx.x x) (D D) the two inserted roots differ in their prefixes, but **every proper interior history agrees**. Opening both D D copies still gives agreement in every proper interior. The prefix at the self-application travels to the result root.

Use the usual additive labelling separately to identify routes as in [Gate intervals §1](gate-intervals.md#1-noncrossing-without-a-normal-form) and [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound). The new prices need not distinguish reductions. Carry them alongside the old labels. Root increments pass unchanged to the result of a step at that root. For substitution at a redex one may add σ times the binder price to the operand root first, then use ordinary substitution with variable prices. Reductions of the operand respect the increment. Substitutions commute in the usual fresh-variable square, with prefix addition at the replaced root. Thus the parallel squares lift. Also two paths to the same additively labelled endpoint from a common start induce identical new prices. Use the same first weak head exchanges and induction on endpoint size and additive head increase as in Gate intervals. Exchanging a step in the body or the operand is precisely the substitution square above. No strict increase of the **new** price is needed.

## 3. Landing on the repeated choice

A route chooses one wrapper in a finished field, then a wrapper in its payload and so on. A finite reduction transports routes bijectively. Agreement means identifying the same choices in an additively labelled completion. At a trial the route that always returns from U by prepending r after following l is called designated. It is uniquely determined at every finite depth. Use the literal two-step opening and empty r for S.

At each successive tag read the first r of r r in D. Take the lower limit p of these prices. Each reading persists since this tag is in a rigid position. Inheriting prices and removing a finite prefix preserves p. The proof of [Release balance §4](release-balance.md#4-a-finite-condition-that-pays-for-every-exit) applies with the following details.

* Every surviving site keeps at least one old site's contribution with coefficient at least one. An increase of at least one everywhere raises each reading by at least one. Every guard application on the decoder path has price at least one, including those inside the normal code computed by the program. Upon applying the code to I, removal of m guards at a site adds at least m there. Thus the decoded term dominates its prescribed prices strictly everywhere.
* Start at S at the minima. Follow the given comparison to the chosen payload. At the old choice prepend r and at any other supplied choice prepend its raw path. The inequalities ensure p cannot increase. At a newly generated print its actual inherited prices dominate the minima. This uses only complete front and back blocks and the fact that the raw payload can be retained intact. For S the old comparison works since all sites still respect the minima.
* Every passage through a raw print can use its actual decoding by transport. Resetting at the decoded term strictly decreases a finite p. So a route of finite p lands after finitely many changes on a designated route. The finite part used to get there consists of taking payloads and transporting over specified finite reductions in either direction. If negative approvals are used, this also separates P from S as in the cited proof. The canonical P route has bounded tag interiors. Routes reaching literal P and continuing canonically are preserved in the passage, and the negative test excludes them from the designated routes. The count below does not rely on this last assertion.

## 4. Measuring a sibling at every future stage

Number fields on a route from n = 0. At field n bury the chosen wrapper by one front step if necessary. Take the child of the root stage containing the choice. Count k ≥ 1 siblings **to its right** and extend the terminal if needed. In that k-th sibling's entire stage, take the **minimum** price of a wrapper head a over all further finished versions. Call this W(n,k). The minimum exists since the set is nonempty and prices are natural numbers.

A front at the root only prepends a child. A later back only appends. Thus the indicated sibling's stage remains the same one. Each wrapper head, once present, travels intact. Prefixes on inserted wrappers land on their applications. Every candidate for the minimum on one path therefore survives in a common labelled completion with any other exposure of the same choice. This proves well-definedness and exact transport with inherited prices, also when we work inside a payload. It justifies minimizing over **all** further versions, since each individual reading on either side is attainable on the other.

There are three useful comparisons.

1. **Every fixed row diverges.** Finish that field with the selected wrapper buried and K right siblings already present. For k > K, at least k−K further four-step blocks from G give the requested sibling. In one block the third binder, receiving a, has inherited the price of the second application. This is at least one. With positive σ the new occurrences of a therefore obtain at least one more than the supplied a. With σ = 0 the occurrences already have positive price before supply. This applies both inside the new child and in the remaining G. Every future wrapper head in that child comes from its local a, since neither generator nor print provides an independent free a. Carrying the head whole or passing a to new copies preserves the bound. Thus W(n,k) ≥ k−K. Use the previous completion argument to include candidates seen on a different path. K need not be uniform in n.
2. **At a designated route W(n+1,k) ≥ W(n,k).** The two readings take place in U with the prices from l and r respectively, on exactly the same route. Compare the prices after each identical continuation, then take minima. The same applies to the designated route of S.
3. **An upper bound from positive prices transfers up to one factor.** Replace the finite zigzag by two reductions to a common endpoint with the specified route correspondence. This follows by completing each fork with the additive labels, using independence of the correspondence from the initial labelling. On the first source start strictly positive everywhere. Its induced prices at the endpoint remain strictly positive, so a single finite multiple dominates all prices induced there by the second source. All further readings, including p and the minima W, obey the same inequality by homogeneity and transport. We need this direction only. In particular we may start at a suffix in the first source by exposing a fixed finite number of choices and inheriting its positive prices. If a zigzag precedes taking a payload, first use a labelled completion of the two presentations of that choice. Restrict to its whole payload and continue. This replaces any fixed finite interleaving by a zigzag from such a suffix.

## 5. A whole quotient outside the releases

Write

    Lₐ(w) = Hₐ(s(t₀), U₀(t₀), Gₐ(s(t₀))) w
    Y₀ = λu.G_{u I}(t₀)                  Yᵢ₊₁ = λu.L_{u I}(Yᵢ u)
    R = λr y h a.a D (Hₐ(t₀, r r (λu.L_{u I}(y u)) h, y (λv.a)))
    X_h = R R Y₀ h.

Use fresh v. Every Yᵢ equals Y₀, since G_{u I}(t₀) reduces to L_{u I}(G_{u I}(t₀)) **at free u**. Three head steps of R R Yᵢ h give the field with old input R R Yᵢ₊₁ h. Its tail Yᵢ (λv.a) equals Gₐ(t₀). This proves fixedness for every closed h.

Start X_h with unit prices. Always follow the indicated old call, with no early work in the halves. All interior tag prices stay at one. In field n there are n prepared siblings after a front step, given by Yₙ (λv.a). Supply the arguments outside in. At each prepared sibling the head of the initial wrapper is obtained by forcing the suspension at u I. Its application has the original unit price inside the half R. All the charges on u passing through earlier layers go to the **binder** of λv.a. This binder contributes nothing to the result prefix, and v is unused. The a inside is the untouched occurrence under the field binder in R. It follows that

    W(n,k) ≤ 2                    for 1 ≤ k ≤ n.

No bound on the price of the suspension itself is required.

If X_h equalled S, transfer to S. By §4(3) the transported route has finite p and by §3 it lands on a designated route. Use §4(3) again from the corresponding suffix i of X_h to the prescribed prices at that route. Its readings satisfy W(n,k) ≤ C whenever 1 ≤ k ≤ i+n, with a single constant C. By §4(2) this bounds W(0,k) for **all** k. This contradicts §4(1). In particular each X_h is outside all the prints.

**Distinctness.** Suppose h and h′ are β-inequivalent closed terms but X_h and X_h′ have a common reduct. Minimize the size of a common reduct over calls R R Yᵢ h and R R Yⱼ h′ with i,j arbitrary. At an application endpoint the last argument survives on both sides by head factorization, equating the tags. At a binder endpoint factor both paths through their three head steps. Work under the field binder at free a. On each side mark the original wrapper a T with T the corresponding next call, following copies through the two paths.

Here is why this works even at an unfinished endpoint.

* Replace T by a fresh variable z, projecting the reduction and ignoring steps in its payload. The wrapper cannot be inspected, since its head is the free name a. There must be at least one surviving mark. Otherwise this open field has a z-free reduct, impossible by confluence with the presentation having literal Gₐ(t₀) as tail. That presentation has a persistent a z through cofinal finished completions. The same argument applies to every further reduction.
* A coincidence of marks gives a strictly smaller join of the next calls, contradicting minimality. In the absence of coincidence all left and right marks are disjoint, since every marked payload is closed and a is free.
* Only to exclude this latter possibility, complete the right open reading to a finished forest using its equality with the literal field and cofinality. Lift it with the right marked payloads restored, leaving them untouched. The left marks must survive and can only stay disjoint from the right ones. No marked wrapper can accept substitutions inside or acquire another marked wrapper in its payload. These marks stay inside the stage, away from the exterior a D. In the finished stage the only occurrences of a as operator with a closed argument are the wrappers. Outside the marked originals these carry reducts of raw prints. A surviving left mark therefore forces its next call to equal S, which has just been excluded.

The enlargement was not used to obtain the smaller join. This proves that h ↦ X_h injects the closed β quotient. The lower bound ℵ₀ follows, for instance by distinct closed normal tags. Countability of finite syntax gives the upper bound.

## 6. Where the proof stops

Try σ = 0 with only application sites required positive. The guard and landing arguments still apply, but the free head can now stay cheap forever. In fact **the specific X_h passes the entrywise test**. Use price one on applications except for price two on the root of L_{u I}(y u) in each original R. Use zero elsewhere. Take the three head steps, reduce the tail to Gₐ(t₀), and in the old call reduce Y₀ u under its new binder. On the other arm expand the original Y₀ by four head steps under its binder. Both yield the same old payload with state

    λu.L_{u I}(G_{u I}(t₀)).

On the right the four contractions give price two at the L application. Earlier result prefixes landed on binders and have been discarded. Every other site of the new layer retains its minimum since all variable prefixes were zero. On the left the explicit two covers that price, and the supply to Y₀ leaves one extra at the root of the final G. The two R copies and the untouched tag meet their right prices. No auxiliary comparison is required. This verifies the price part only. It says nothing about admitting other fixed classes or resolving the original schedule.

Other tests also failed. Choosing inverse histories site by site loses the shared copies of §2. Requiring ordered deletion with either positive projection encounters §5. Alternating a costly and a cheap head by an ordinary Boolean state changes the state class, so the single-step fixedness proof fails. Retaining the earlier sibling application loses its growth once binder prefixes are discarded. Freeze these whole-term comparisons. The decisive question is whether one can compare **only histories actually used by a route to the protected program**, with one coherent ancestry through the entire sequence of returns. The [finite transition test](labelled-cut.md#5-a-finite-alternative-for-the-upper-price) allowed responses without a corresponding display.
