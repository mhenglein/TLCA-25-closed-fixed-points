# Comparing all the shifted displays at one join

19 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7867748688) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7867904807) · [Earlier splits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7868089697) · [Checks](../reviews/route-discrepancy.md)

Suppose the fixed terms of the one-list construction merge. A comparison carrying the protected route to a shortest display at a minimizing instruction has a large cost on the input side. Many routes require that cost on the **same** comparison. If it already exposes their different choices, it needs quadratically many positions in the padding at fixed return cost. A second test with heights finds opposite discrepancies on the two readings of a single finite term. It does not need the choices to be exposed.

These necessary conditions still allow a merger. The unrestricted upper bound remains two. The exact count and [TLCA 25](../research/problem.md) are **open**. The λ-calculus arguments are ordinary proofs in pure β.

## 1. Which comparisons?

Use the single tagged list of [Meeting prefix §§1–2](meeting-prefix.md#1-a-tag-with-a-known-origin). For the height test use the [serial preparation and guarded default](carried-activations.md#3-a-variant-with-measurable-costs) throughout. They work for the depth test too. The notation is

    B[x] = λa.a D (f f g a t₀ (a x) (g f g a t₀)),     F = λx.B[x],
    D = λr q.q J I I I (q J C K I r (r r q)),          P = D D Q.

Here I is identity, J = λu v.u v, C = λu v w.u w (v w), K = λu v.u and Q is the normal two-pass code there. The occurrence a x is called the old wrapper. The normal generators f,g grow a finite ordered tree of wrappers in a field. At a front step the root entry moves to a new first child, and a fresh entry takes its place. A back step appends a child. Every old wrapper persists exactly once with independent work inside. Each new entry comes from a particular raw print R. Use all actual indices, including iterated successors before normalization. A print reduces as follows, where x is the default S or a certified input.

    R = B¹⁰[M I] →* B¹⁰[Bᴺ[x]].

Both P and S have prescribed openings to B on themselves. Only D D can fire initially at P. In an opening the tag D and both halves of the new P come from the operand D. Every certified input is fixed. The comparisons supplied for it have form

    a : x →* E[U] ←* B[x] : c,            b : x →* U,

where E is finished and b is the actual restriction of c at the old wrapper. Use B₀ for the number of parallel rounds of b. Take padding N ≥ B₀ as well as the original bounds. This is a finite test. Keep the full negative trial and enumerate all finite submissions.

The [coverage argument](meeting-prefix.md#2-finite-data-and-repeated-choices) uses the positive certificates and opposite expansions at the same address to equate every printed x with S. Indeed the link gives B[front] =β B[back], and both prints reduce to powers on their fixed inputs. Every closed fixed point outside P supplies a negative trial. The repeated tests terminate on the promise of spelling a fixed point, and a hit on that trial would imply equality to P. The serial preparation changes neither the prescribed reductions of a print nor the argument on this promise. Thus all closed fixed points, including those without normal forms, belong to P or S. In the rest of the note assume P =β S. In particular every payload in a finished presentation of a fixed input represents this class, with the enclosing names free. This follows by joining to the presentation B on that input and using persistence of wrappers.

Use [routes and transport](release-balance.md#1-the-terms-and-the-paths). An infinite route chooses one wrapper at each level. Agreement is read by the additive labelled completion, separately from any prices. A specified reduction transports routes bijectively, preserving common prefix lengths. Different paths need not give the same map. A display follows a finite number of choices by reduction to literal P, then continues by the old route o of P. Write E(X) for these routes at X and d_X for the least display depth on each. In a reduction of u parallel rounds d increases by between zero and u. Prepending proves the first inequality. Projecting the given rounds over the display opens at most one new terminal per round. The [marked completion](meeting-prefix.md#3-proof-of-the-prefix-bound) retains the old choice. Thus transport restricts to E in both directions.

**Realizing a route.** For every r in E(x) there is a join

    P →* Z ←* x                                                               (1)

whose transport φ from P to x takes o to r. Take a display of r. Build its same nested finished shapes from P, sending the old choices to the selected entries. At a stage whose selected entry is the root, build all children by backs. If it lies in child j, counted from one, take j fronts first and append the remaining children by backs. Continue recursively at child j and build the other shapes independently. Normalize indices. At each chosen wrapper use the next opening of P, stopping at the final P. Join corresponding unchosen payloads separately, which is possible by the preceding class assertion. These joins need no work on the terminal. The transport has the claimed value by the actual two paths. There is no cost bound on joining the unchosen payloads.

Define L on E(x) by transporting along b, putting the result in the indicated wrapper of E, and transporting back along a. On infinite routes it adds one to every finite common prefix length and fixes a unique route α determined prefix by prefix. The negative certificate implies α is outside E(x), even before separation. For a given r in E(x) put

    k = lcp(r,α),             rₘ = Lᵐr                (m ≥ 0).

Thus k is finite. For i < j we have lcp(rᵢ,rⱼ) = k+i, since Lʲ⁻ⁱr agrees with α strictly longer than r. Also d_x(rₘ) ≤ d_x(r)+m(B₀+1) by prepending a and using the transport bound on b.

## 2. One comparison pays on every shifted route

Let h be the minimum display depth over all raw prints. It is finite under a merger. In (1) let the two arms take u,v parallel rounds respectively, let φ(o)=r, and write d=d_x(r). Compare all the routes by this one φ. For s in E(x) put

    e(s) = d_P(φ⁻¹s) − d_x(s).

By the transport bounds, −u ≤ e(s) ≤ v. We have e(r)=−d. For m ≥ 1 the preimage of rₘ disagrees with o after k choices. The [two-route bound](release-balance.md#2-what-happens-after-a-shared-prefix) at P applies since d_P(o)=0. Consequently

    d_P(φ⁻¹rₘ) ≥ h+k−2,
    e(rₘ) ≥ h+k−2−d−m(B₀+1).                                              (2)

In particular u+v ≥ h+k−B₀−3. Also d_Z on the transported rₘ exceeds or equals d_x(rₘ) plus the last lower bound in (2). This concerns actual advances of those routes and does not just count rounds.

For the size estimates take an instruction and display minimizing N+d over all instructions and displays. The [threshold estimate](meeting-prefix.md#4-the-first-exit-of-an-approved-input) gives h ≥ N+d+5. The default cannot attain this minimum since its least depth is 1+h. Thus x is certified. As h > B₀+3, [the same two-route argument](release-balance.md#2-what-happens-after-a-shared-prefix) gives lcp(s,α) < d_x(s) for every s in E(x) by comparing s with Ls.

**When the choices are exposed.** Fix any M ≥ 1. Suppose the endpoint Z in (1) literally contains the choices of rₘ through ℓₘ = k+m+1 levels for 1 ≤ m ≤ M, in nested finished fields. Let Zₘ be the last payload on that prefix. These payloads are disjoint by their common prefix lengths. Writing z₊=max(z,0),

    |Z| ≥ ∑_{m=1}^M ( h+k−6−d−m(B₀+1) )₊.                                (3)

Indeed following the P arm and ℓₘ choices before any display in Zₘ gives a display from P. Its route disagrees with o after k choices. Thus the ordinary least depth δ(Zₘ) is at least h+k−2−ℓₘ. On the x arm the [early descent](meeting-prefix.md#2-finite-data-and-repeated-choices) through these ℓₘ choices loses no depth. It gives Wₘ →* Zₘ with

    δ(Wₘ) ≤ d_x(rₘ)−ℓₘ ≤ d+m(B₀+1)−ℓₘ.

This uses d_x(rₘ) > k+m. The [terminal fork estimate](terminal-forks.md#4-charging-different-tags) gives δ(Zₘ) ≤ δ(Wₘ)+|Zₘ|+4, proving (3). For the join constructed in §1 through the depth-d display, k<d and the first different choice comes from a raw print on the P arm, after further exterior work if necessary. Thus δ(Zₘ) ≥ h−m and the 6 improves to 3. Every finite family can be exposed in a common extension by labelled completion. This argument only bounds the size **after** that extension.

## 3. Earlier splits force their own witnesses

There is a way round part of the exposure problem. Use r₋ₘ=L⁻ᵐr for 1 ≤ m ≤ k. The inverse is defined precisely on routes taking the indicated choice, since the two transports are bijective. After i such inverses the common prefix length with α drops by i. Let A ≥ 1 bound the parallel rounds of a. Projecting over a adds at most A to depth. The indicated wrapper at the result spends one choice. Prepending b is free. Thus

    lcp(r₋ₘ,r) = k−m,                 d_x(r₋ₘ) ≤ d+m(A−1).                (4)

Take **any** q from x to a term with the first k choices of r exposed. For m as in (4), set i=k−m. If

    mA < h+k−2−d,                                                         (5)

the competing choice of r₋ₘ at level i, counting from zero, is already there.

Indeed descend through i common choices on q. A missing choice in this next field would give a raw display of depth ≤ d_x(r₋ₘ)−i+2 by the [single-field missing choice estimate](return-across-prints.md#two-projection-details). This contradicts (4) and (5). A present choice gives an actual payload Vᵢ and an early payload Wᵢ with

    Wᵢ →* Vᵢ,                     δ(Wᵢ) ≤ d−k−1+mA.

Here d_x(r₋ₘ) > i as above. All these Vᵢ lie outside one another. If q is the x arm of (1), prepend the P arm and i+1 choices to any display from Vᵢ. The result differs from o after i choices. Therefore δ(Vᵢ) ≥ h−3. By the endpoint estimate,

    |Z| ≥ ∑_{m=1}^k ( h+k−6−d−mA )₊.                                    (6)

Every positive summand satisfies (5). For (6) one need only expose the k choices of r. On the join made from the original shortest display, the 6 improves to 3. Each alternative at these k levels already comes from a raw print on the P arm. No further extension is needed.

**One repeated comparison suffices.** Take q to expose n successive choices of α by the [repeated squares](meeting-prefix.md#2-finite-data-and-repeated-choices). Thus at each of these choices every alternative already present comes from a raw print. This is true in E by c, and is preserved when completing a square since the other alternatives are fresh. For each 0 ≤ i < n put

    tᵢ = (k−i)₊ A + (i−k)₊ B₀.

The route of index i−k in the two-sided family agrees with α for exactly i choices, and its depth is at most d−k+i+tᵢ by (4) and the forward estimate. Hence if tᵢ < h+k−2−d the alternative it chooses is present, with δ(Wᵢ) ≤ d−k−1+tᵢ by the same missing choice and descent argument. Here δ(Vᵢ) ≥ h directly. Thus on the endpoint Z of q,

    |Z| ≥ ∑_{i=0}^{n−1} ( h+k−3−d−tᵢ )₊.                                (7)

No comparison with P needs to be performed in this test. For each positive summand it suffices to count only the sites with nonempty histories on Wᵢ →* Vᵢ, by the stronger form of the terminal fork estimate. At i=k the bound recovers the one-alternative bound. Taking n ≥ k+1+⌊N/(2(B₀+1))⌋ gives at least 1+⌊N/(2(B₀+1))⌋ separate contributions of at least N/2. In the other direction, [the first-exit estimate](meeting-prefix.md#4-the-first-exit-of-an-approved-input) gives (k+1)(A−1) ≥ N+5. For (6), at least ⌊N/(2A)⌋ terms are available and each of those first terms is at least N/2 since k≥1 whenever N ≥ 2A.

## 4. A signed test at actual positions

Return to arbitrary joins (1), without requiring any exposure at Z. Use the serial preparation. A different instruction may minimize the following test. At a β step use [the maximum rule](repeated-residuals.md#2-a-price-carried-by-actual-residuals) with unit charge everywhere. Keep labels on surviving nodes. For application label u and binder label v, take the maximum on the result root with u and v+1. On each inserted root take the maximum with v+1 and the replaced variable's label. Apply both rules where they meet.

Read the first r of r r in the rigid tag D at each successive field. As in [the interior tag observation](release-balance.md#3-an-interior-tag-and-the-cost-of-repeated-exits) it persists. Common residual squares respect these labels by the maximum substitution calculation. We still use the additive labels to identify routes. For clarity, given a display and an arbitrary observation on that same route, complete them together retaining the two labels. If agreement was witnessed using just the additive labels, the forced head exchanges also preserve the maxima. At a common additively labelled endpoint the maximum labels from the same start agree by the [head exchange induction](ordered-origins.md#2-how-much-order-the-test-can-keep), which uses the strictly increasing additive head label. On a displayed route the readings are eventually constant. The prescribed openings take the whole interior of each new D from the old right half, and root substitutions do not alter that interior. Write p_X(s) for the eventual value starting at zero on X.

Two elementary properties will be useful.

* On a fixed continuation each reading is a maximum of a nonempty finite set of expressions wⱼ+cⱼ for initial node values wⱼ and nonnegative offsets. The set of indices and offsets can be chosen independently of the start values. This follows directly by induction on contractions. Thus the signed difference of two readings is at most the greatest signed difference at the initial sites. In particular if a reading is zero on one side, some site with zero there has exactly the other reading on the other side. Take an index maximizing the other reading. Its offset must be zero.
* If every redex binder starts at least at level l then the bound persists. Old redexes keep their binder on every surviving copy. A new redex binder is at a result root or an inserted root. Hence truncation w ↦ max(w−l,0) commutes with all updates, including the increment at each contracted binder. The actual reading is at least the zero-start reading plus l whenever the zero-start reading is positive. For a zero reading one needs a separate reason for the floor. One such reason is that every immediate operator child of an application starts at least at l. That stronger condition persists as well. A surviving application keeps its child, or the root label of that child passes to a replacement or result there. Copied applications keep their interiors. Our observed variable is such an operator child.

**Minimum on raw prints.** Let τ be the minimum of p_R(s) on all raw prints and routes in E(R). A merger makes this a finite nonnegative integer. At each index and side choose a positive computable guard length H as in the serial preparation. For some approved input x and r in E(x),

    τ ≥ H+3+p_x(r).                                                         (8)

Choose a minimizer with least display depth among minimizers. In the ten literal fields take the old choices until the decoder. A fresh choice before then would go to a raw with no greater height by monotonicity and a strictly shorter display by the [finished forest reading](repeated-residuals.md#3-two-ways-to-finish-a-field). Here one can read the actual display to its finished target, with the path from the raw retaining its index reductions. This justifies the choice of the minimizer even before proving positivity.

At the decoder expose

    M I →* ((λv₁ … v_H.I) I … I A_Y) I,          A_Y = λi.Ŷ,      Y = Bᴺ[x].

There are H arguments I preceding A_Y. After erasing them the I in I A_Y has binder label at least H. Thus A_Y receives at least H+1, and supplying the last I gives every inserted I at least H+2. Each application u v in Y was encoded as i û v̂. Contracting the administrative identities gives at least H+3 at every immediate operator child in Y, including under binders. By truncation and the separate floor just proved, the reading is at least H+3 plus the reading restarted at zero on Y.

The transported route at Y is still a display. A fresh choice during its N old layers would already cost at least τ. The default S would cost at least τ too. Its prescribed opening can be put first, and its old moves spend display depth, so every display at S eventually chooses a fresh print. Thus the route goes through all N old choices to an approved x, proving (8).

**A slope at P.** We have p_P(o)=0. For s in E(P) agreeing with o for exactly j choices,

    p_P(s) ≥ τ+j+1.                                                         (9)

Use j+1 prescribed openings and follow the selected fresh wrapper at the last field. Initially P has just the redex D D. At each opening its contraction raises the level of all redex binders in the opened term by at least one above the previous lower bound on the single binder at the start of that opening. Indeed immediately after the contraction all redexes are new. Then apply persistence, restricting the next opening to its untouched P. In the last field all subsequent expansions keep the floor j+1 on redex binders. In particular it holds on the selected raw at its birth. The zero-start reading on this raw is at least τ > 0. Truncation now suffices, with no assumption on labels inside a dormant normal subterm.

**Two directions of a shift.** Give U its labels aⱼ and bⱼ from a and b respectively on the same zero start at x. Define

    C₊ = max({0} ∪ {aⱼ−bⱼ}),           C₋ = max({0} ∪ {bⱼ−aⱼ}).

If s transports by b to ρ, p_x(Ls) is the reading on ρ starting from the a labels, whereas p_x(s) uses the b labels. In particular

    −C₋ ≤ p_x(Ls) − p_x(s) ≤ C₊.                                           (10)

The direction differs from the parallel-depth estimate. A forward insertion uses the discrepancy from a over b. A bound on b alone would control the wrong side.

Fix x,r as in (8) and put T=p_x(r), k=lcp(r,α). For each i ≥ 0 take sᵢ to be the shift of r by i−k (negative means inverse). Set

    cᵢ = (k−i)₊ C₋ + (i−k)₊ C₊.                                          (11)

Then p_x(sᵢ) ≤ T+cᵢ. On **any** join (1) with φ(o)=r label Z from P by λ and from x by μ. There is a site with

    λ = 0,                 μ = T.

For each i ≠ k there is also a site with

    λ−μ ≥ H+4+min(i,k)−cᵢ.                                                (12)

Indeed sᵢ disagrees with r after min(i,k) choices. Use (9) on its preimage and (8) on x. Apply the first elementary property to the common continuation at Z, far enough for both eventual readings. On r use the zero case. Positive right sides of (12) force a different site from the one giving (0,T), even if T=0. They need not force different sites from one another in an unexposed join.

**Where the differences must occur.** For i<k with cᵢ < H+3, any endpoint of a path out of x that exposes r through i+1 choices already has the alternative of sᵢ. If absent, further expansions give a fresh raw with nonnegative labels and hence reading at least τ. But T+cᵢ < τ. This uses no size assumption and no depth minimality. Thus if (1) exposes r through k choices, the corresponding sites of (12) for these i can be required in disjoint alternative payloads. After a wrapper is present the continuation can be taken entirely in its payload with the enclosing names free.

More directly take a path from x exposing n choices of α by the repeated squares. For **every** 0 ≤ i < n with cᵢ < H+3 the alternative of sᵢ must already be present, by the same fresh-raw argument. Compare its labels μ from x with ν from the actual path starting at the corresponding raw with zero labels. At some site in that payload,

    ν−μ ≥ τ−T−cᵢ ≥ H+3−cᵢ.                                               (13)

The sites in (13) are disjoint. If C is the greatest label from any auxiliary raw on the supplied c arm, or zero when there are none, take n=1 with its literal E. Then

    k C₋ + C ≥ H+3.                                                        (14)

In particular choosing H>C requires C₋>0 on the minimizing instruction. This is a test on the actual two label vectors at U. The index of the minimizing instruction is unknown.

## 5. Can one comparison supply arbitrarily many large differences?

Yes, if given the [single unfiltered instruction](meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed). In fact in that control one fixed comparison supplies arbitrarily many disjoint positions with arbitrarily large ν−μ. These are positions in the actual alternative payloads. The comparison does not have to know in advance how many repetitions will be requested.

Use the notation of that example. Write ⟨u,v⟩=λc.c u v with c fresh. The unfiltered print at zero reaches Y(z) before the deferred read, where

    A₀ = λb y.⟨y,⟨B[y],b b (B²[y])⟩⟩,
    Z(y) = (λy′.⟨y′,⟨B[y′],A₀ A₀ (B²[y′])⟩⟩) y,       z = Z(P),
    J₀(y) = ⟨P,y⟩,                                      Y(y) = B²⁰[read(y)].

In the negative input T(z) two controller steps expose the front Y(z) and the old T(J₀²(z)). The second spelling of the old register is W₂. Here W₂ᵢ has entries P,B[P],…,B²ⁱ⁻¹[P] followed by Z(B²ⁱ[P]). Both z and J₀²(z) reduce to W₂. At level i starting from zero, the repeated squares expose Y(W₂ᵢ) in the alternative. On the raw side unroll the stream from z. On the input side the register at the next level goes from J₀²(W₂ᵢ) to W₂ᵢ₊₂ by advancing old entries and the final argument two openings and the new second P one opening. These are the actual projections in the cited proof. Leave read alone.

Fix 1 ≤ j < i and consider the root of entry 2j, counted from zero. Its term is B²ʲ[P].

* From the raw, ν is at least j+1. Start even at zero on z. Each A₀ A₀ contraction supplies the next operator b and the binder of the next y with at least the previous operator's value plus one. At pair number j, starting with pair zero in z, the y binder has value at least j. Its supply puts at least j+1 on the entire even entry. The inside-first order at Z gives the same calculation.
* From T(z), μ is a constant c independent of i,j. The entry came from a literal P in J₀² in the controller. Such a P starts untouched inside a pair, and copying the controller and supplying the argument do not affect it. Its first opening to B[P] gives a fixed value c at the root of B. Later openings are inside the old payload. Substitutions of the entire stream add only at its root, outside this entry.

Thus in a single run to 2l+1 levels, the levels i=l+1,…,2l contain in aggregate at least l(l+1)/2 disjoint sites with ν−μ ≥ l+1−c, by using j=l,…,i−1. This is true even when the deferred read would select just one particular entry. It tests a bound on **available sites**. It does not show that every such site supplies a prescribed eventual reading. In particular (13) is stronger than an unlocated height budget.

The unfiltered instruction bypasses the negative test at its own index. The example shows why limiting the total number, size or height of alternatives in repetitions of one comparison needs a further hypothesis. The unresolved question is whether the high differences can keep contributing to the **same transported display** across infinitely many actual decodings when every nondefault instruction is checked. Counting disjoint positions at one comparison leaves that question open.
