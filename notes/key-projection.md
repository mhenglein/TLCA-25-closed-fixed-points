# Which return steps reach the keys?

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7780005738) · [Binder test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7780166558) · [Open test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7780370257) · [Review](../reviews/key-projection.md)

[Stored keys](stored-keys.md) leaves an obstruction even if a return step is charged only when it can actually produce the prescribed redexes in the enclosing term. Can the work get to the **right place**? We give two finite tests on a fixedness comparison. The first detects when a repeated expensive step cannot reach the keys. The second allows it to reach them and uses a change in how the index is read.

**Result and limit.** In the modified two-list construction a collapse must use a comparison with a charged cycle reaching a key without the indicated open lift. There is a separated version covering all classes with the new certificates. We do not know how to exclude the remaining comparisons or how to prove they give any further class. Neither the upper bound on the unrestricted version nor the separation of the restricted version determines the [spectrum](../research/problem.md). The following are ordinary arguments with the same earlier gate and display dependencies as [the previous test](../reviews/stored-keys.md).

## 1. Reductions to keep

Keep the notation of [Stored keys §§1–3](stored-keys.md#1-the-price-and-a-serial-test). We recall the use of the price. Charge a parallel round once if any contracted old redex has operator and operand which can simultaneously specialize to I up to β. Put d(s,t) equal to the minimum paid by s to reach a common reduct with t. Let ⟨u,v⟩ = λs.s u v. Write

    F x = ⟨G x,J x⟩,       A = G P,        B = G Ω.

The gate P has recursive call R with R →* P. Every abstraction reduct of R has first key k′ with d(k′,A) ≤ c₀. In the B row J links all its members to the default S. G links the approved fixed inputs and the special S spelling to Ω. A collapse P = S gives h = d(B,A) finite and a trial with index k offering a canonical R route on its output x at price L = h−k−1 ≥ 0. This means an actual join from x to R with that price bound on the x side, using the transported route of [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound). The special S print is excluded by requiring k ≥ c₀ there.

For each other approved trial require the fixedness proof and the two paths

    a : x →* T(U),        b : x →* U.                                     (1)

As there, T shows a pair with a finished J field, a selected old wrapper with payload U, and auxiliary payloads equal to S. Include in a the exposure of every auxiliary as a literal pair. The **sites** are the first fields of those auxiliary pairs and the extra key parameters threaded in every stage and terminal of J. Each site contains a reduct of B. These stronger exposures are available for any fixed term by joining with its literal F layer and completing the exterior. Indeed all new J prints have the bare threaded key in the first field before any decoding. In particular no proof of separation is needed to obtain (1).

Use residual projection. If d and a have a common source, d/a starts at the end of a. Project a parallel round through a step by taking the surviving old contractions in their copies, with coincidences removed. Use the corresponding opposite boundary and compose the squares. No new redexes are chosen just because they have appeared. Carry the additive endpoint weights, and optionally the ordered words of [§92](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#92-one-history-for-all-later-choices-of-proof).

Define paths on x recursively by

    e₀ = identity,        eᵢ₊₁ = b followed by (eᵢ/a) restricted to U.        (2)

This restriction is through the selected old wrapper, even before exterior completion. It stays whole, with the wrapper variable never supplied and the old operand used once. In particular the chosen input can change only internally. Take b in individual steps. Keep projected rounds parallel, retaining the schedule even for an empty round. Thus eᵢ has i successive groups of |b| rounds, one for each generation 0 through i−1. Its price may tend to infinity.

## 2. Which origins can reach a site?

Give every binder of x its own number. A copy retains that number through reduction. Use α and β₀ for the readings on the binders of U via a and b respectively. On the finite set of binder numbers of x draw the edges

    α(p) → β₀(p)             for every binder position p in U.

A seed is the origin in x of the binder of a step on b. Use all seeds unless certified free, for instance by the simple exemptions of [Stored keys §3](stored-keys.md#3-the-negative-trials). For a site s let Dₛ consist of the origins via a of all binders in the site.

**Finite test.** No directed cycle reachable from a retained seed can reach Dₛ, allowing zero-length connections. Test each site separately. Let m be the number of binders in x. For a passing site, let gₛ count the pairs (j,r) with 0 ≤ j < m and r a retained step on b whose seed reaches Dₛ in exactly j edges. Thus gₛ ≤ m |b|. All searches are finite graph computations.

**Claim.** At each generation j the surviving steps from r in (2), as read from x, have origins reachable by exactly j edges from its seed. Indeed old binder numbers are unchanged even on substitution into the redex body. Projecting eᵢ over a therefore preserves the reading. For an event in the restricted path starting at U, its binder has some origin p when U is numbered afresh. The old reading was α(p). On using b to arrive at U it becomes β₀(p), as required. This argument works even if the redex application itself received a new prefix. A certified free step remains free through the change of path to U. Its components at the event there are the same syntax with names kept free.

It follows that in eᵢ/a a charged round inside a surviving copy of a passing site can come only from one of its gₛ pairs. Indeed each of those binders still has origin in Dₛ, and a walk of length at least m has a repetition, hence a cycle. The completion in §4 specifies how to use the estimate when the exterior is only partly expanded.

## 3. Replaying a comparison at a free base

Here is a second way of protecting a site. For this change use

    Nᵢ = λh.h I … I          (i+1 operands, left associated),
    s(t) = λh.t h I,         V(t) = t I C t K,            K = λu v.u.

Use this index in G, leaving J at Scott indices. The literal successor on a free t is normal. At a numeral it normalizes to the next numeral. This is free because Nᵢ is normal and differs from I even when i = 0. Use t I to protect applications in open code, since Nᵢ I →* I. C = λu w.w decoder(u) I as before, with normal open code for either endpoint. The number is recoverable. Apply Nᵢ to a recursive receiver and supply K afterwards. On argument v, v K K I gives the first projection for I and the second for K. Continue a counter on I and return its predecessor on K, with the count started at zero. This supplies an ordinary numeral to the computation inside the decoder.

At Nᵢ the expression V forces i+1 successive I I contractions with K last. The only old redex before release is on that spine. At the end one has I C Nᵢ K. The gate argument excluding a last operand K is unchanged, so the extraction price in §1 holds. The generators and the gate programs are recompiled for this version.

Let B(z) be B with the initial numeral N₀ replaced by a free z in the installed stage and its terminal. Use successor as above at larger levels. With z free the raw payload V at any level j can perform index work but cannot enter C. For example on sʲ(z) the head applications peel to the variable z with I arguments, leaving the last C, index and K pending. After z := N₀ each peeled operator is a positive numeral Nᵣ up to β. This includes peeling done inside the separate copy of the index.

**Open forest fact.** If B(z) →* w then

    d(B, w[N₀/z]) = 0.                                                     (3)

Continue to cofinal forest waves while the base is free, then specialize. This gives a path from B at zero price to that common spelling. To check this, keep a normalized open index at each completed level, either z or λh.z h I … I with positive operand count. The new successor normalization specializes to a contraction with numeral operator. Every raw print starts as this index applied to I, C, the index and K. At a nonzero level it takes at most one head step before it is neutral, and this operator too specializes to a numeral. At zero it is neutral already. There is no reduction inside normal C, its index argument or K at these waves. The old Ω contraction is free and the generator blocks are free as in [Stored keys §1](stored-keys.md#1-the-price-and-a-serial-test). Cofinality here uses the full old development at each wave. In contrast, Scott successor at an open base would permit j guarded steps before reaching z. The use of the **whole spine** in the new numeral matters.

**Lift test.** For the chosen site s supply the following finite data. Replace some occurrences of literal N₀ in x by z. Replay a and b on this open source at their actual addresses, requiring the same common selected child on the two sides before specialization. Keep the exterior of the J field on the a side in the same form with the old choice and sites, allowing changes inside site terms, other payload data and U. Require the term at s to be a supplied reduct of B(z). Specialization z := N₀ must reproduce (1) literally. These are sufficient requirements. There is no assumption that β equality itself can be tested. Put gₛ = 0 for a lifted site.

Every path (2) and its projection over a lifts by the same squares. This follows inductively by ordinary substitution through the residual operation. For a single contraction, old positions disjoint from the body and argument stay put, argument positions are copied into occurrences of the bound variable, body positions move with that body, and a coincident position disappears. Substituting a fixed closed numeral at z changes none of these instructions for old open positions. New redexes involving the inserted numeral are left out. Restriction commutes because the same U is reached openly. This is a test on **both paths**, stronger than lifting one reduct of B.

## 4. Uniform bound on the projected return

Suppose each site passes one of the two tests. Take C₀ the maximum of the lengths of the supplied paths from B to the original site terms, and g the maximum gₛ, using zero for an empty maximum. For any i, the path eᵢ/a can be extended to a finished second field, retaining the exact endpoint in the chosen U, such that

    d(B,c) ≤ C₀ + g                                                       (4)

for every resulting threaded parameter and the first key in every auxiliary payload, including every new print.

Here is the completion in detail.

1. In the start T(U) of eᵢ/a one may make all the indicated site lifts at once, just on the sites. Indeed, in each individual lift the path avoids contracting a marked N₀ as an operator. There are no steps inside that closed normal form. Freeze the specified occurrences just in the starting site, independently for each site. Tracking each set of marks by the residual instructions above proves that the full path survives with these positions frozen. Other lifted parts are not needed once this path out of T(U) is known. On specializing, the originally scheduled contractions and their copies are exactly recovered.
2. Follow its schedule by cofinal waves from this marked source. At each wave develop every old redex except for the following restriction. Inside the copies of a site using the graph test, develop only free redexes unless the scheduled (j,r) is counted for that site. The binder calculation of §2 still applies on projecting the schedule over a wave extension. Residual contractions from the scheduled round still have the same binder origins, and freedom persists. The wave starts at a finished field where every occurrence of the protected terms has only its original binder origins. This holds by induction because the terms are carried whole and the first field of a printed pair is the bare parameter. Other payload work in a second field cannot supply a binder to its first field. Thus this choice of old redexes contains the projected round. Inside open site copies use all old **open** redexes. Those terms remain reducts of B(z).
3. Finish the stage and terminal blocks at every old position in this J exterior. All copies of a parameter use the advanced term of that wave, with no new work inside it. An old wrapper is moved whole and a new print is an exposed pair before decoding. Hence the endpoint is again finished. The development for a subset of old redexes extends the scheduled round with the same additive labels as in [Stored keys §1](stored-keys.md#1-the-price-and-a-serial-test). Iterate by projecting the remaining schedule. At the end every copy on the graph test has used at most gₛ charges on its own path from its original spelling. Each lifted copy satisfies (3). Specialization gives (4).
4. This construction has produced an actual extension of eᵢ/a. In the extension omit all extra reductions inside the old U. The enclosing wrapper travels once, stays under its rigid head and is never consumed. Its contents cannot be used to perform an exterior reduction. The omission changes nothing at the sites. Use this shorter extension for transport, with its actual labels. In particular the restriction of the extended path is precisely the restriction used in (2).

**Application.** Require k ≥ C₀+g+c₀. In the situation of §1 take a route on x witnessed via eᵢ followed by a path of price at most L to a reduct of R. This is true at i = 0. Project over a, extend its initial part as in (4), and project the remaining path over that extension. Complete these last rounds by the usual price schedule from the new finished field. All first keys in the auxiliary slots then have d from B at most C₀+g+L. Choosing any of them on the canonical R route would imply

    h ≤ C₀+g+L+c₀ ≤ k+L = h−1.

Consequently the route must take the selected old U. Its tail pulled back along b now has a witness via eᵢ₊₁ followed by a path of price at most L. The old wrapper restriction preserves precisely that tail by [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound). This argument can be iterated for arbitrary finite depths.

The iterated routes, all read back at x, agree at every finite length. Indeed they all choose the same slot along a and their tails read back along b are the next routes. Induct simultaneously on length for all i. Thus the initial route has exactly the shift property of [Stored keys §2](stored-keys.md#2-the-same-child-at-each-comparison). Apply the three actual projected splits, interval argument and finite root tests of [§3 there](stored-keys.md#3-the-negative-trials). No all-passing trial can supply the collision.

For precision use the previous recursion on indices and negative certificates with these changes. Require the exposures on a and always require the root tests from the actual three-split procedure. For each site include a specific path from B to that site. For the open test require the same path to work from B(z), with the indicated open result. Existence of such a lift of the supplied data is decidable by the finitely many possible replacements in x and replay. Require k ≥ C₀+m |b|+c₀ for every ordinary trial in either version. The separated version accepts only trials passing at all sites. The unrestricted version drops just this requirement. As before the special S trial uses its literal pair. In the unrestricted version every fixed x different from P, including nonnormal x, still supplies all mandatory data and hence equals S. The preceding argument shows that a collapse must come from a comparison failing both tests at some site. Indeed the necessity argument can even discard all semantically free seeds there. The finite trial budget covers the resulting graph bound without computing the semantic test. Failure of the specified lift does not exclude one after a change of paths.

## 5. Controls and remaining problem

**A charged return in the construction.** Use H,T,e,dⱼ from [Stored keys §5](stored-keys.md#5-a-closed-obstruction-for-every-choice-of-guard), with T here denoting the second half of the universal turn. Use the *actual* new G,J. Put

    Y = λy r.⟨G(y y r), J[y y e(r)]⟩,              X(r) = Y Y r,

where J[u] denotes the installed field. Since e(d₀) →* d₁ ←* d₀, X(d₀) is fixed. Expose the pair and the installed field and take the two data applications to give the selected child X(d₁). On the right take the six-step turn under X from d₀ to d₁. Its first step specializes to every pair of closed abstractions. The comparison fails the previous price-zero condition.

The graph test succeeds. The binders from d₀ occurring in the child come only from the data argument there. On the b side every binder at such a position also comes from d₀. Thus the reachable origins of these steps stay in the original d₀. None occurs among the key parameters, which are in the first Y copy. There are no old auxiliaries. This separates the two tests on actual comparisons, without claiming a new class. Indeed every indicated early descent opens X(r) at an argument reducing to a dⱼ. That argument has no normal form by the unique turn, so neither pending head stop can have last operand the closed normal E of P. The pair binder also excludes P. As in the register calculation of [§4 there](stored-keys.md#4-a-register-that-advances-the-stored-keys), the negative trials identify this example with S.

**Where a cycle actually lands.** For a simpler comparison define

    R = λr c.⟨c,r r e(c)⟩,          v = R R d₀.

Then v is fixed by p(u) = ⟨d₀,u⟩. Take the same two applications under the new pair and the turn on the right. The path eᵢ here advances the initial datum to dᵢ, and eᵢ/a advances the stored d₀ in the first field to dᵢ too. Indeed passing the turn through the two applications of e inserts it in the hole of the extra frame C. These are ordinary substitutions for f and g by the corresponding fresh names. The variable at the hole is used once. Induction gives the stated paths, with no new steps in the restriction. Every turn has a charged start. This is a real cycle reaching a stored term. The stored term is not an installed B.

**Open register.** The register of [Stored keys §4](stored-keys.md#4-a-register-that-advances-the-stored-keys) with the new indices still works, keeping indices unnormalized inside the register. In the auxiliary key λa.r₀ a N₀ replace the argument N₀ by z throughout the comparison, including in the two Y copies and the common child. This lifts the key at that site. Its successive projected advances grow the open forest. The new index test allows those advances even without first classifying the individual right steps. With this same replay a second register could not force a positive directed cost there. Mere creation of a new redex upon installing a numeral is insufficient.

**Next question.** Is there a fixed class outside P and S for the separated program which forces both a relevant cycle and failure to lift at a common site in every presentation? We have no example. In particular none of these computations advances unboundedly many guards in a single new print at an actual B key. An arbitrary fixed term can use the same syntax to supply a numeral base at one place and apply it as an operator elsewhere. Replacing that source by a variable can then destroy a necessary step. The graph and lift argument gives no general way to separate those uses. Freeze this local test pending a mechanism that addresses that issue on every fixed class.
