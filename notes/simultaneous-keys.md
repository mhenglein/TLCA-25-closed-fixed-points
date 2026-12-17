# What a sequence of guarded keys cannot hide

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7807063603) · [First estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7807275532) · [Projection and default](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7807486897) · [Review](../reviews/simultaneous-keys.md)

Can a single program K give sufficiently many separate tests to prevent a merger in [Key feedback](key-feedback.md) while still identifying all the unwanted solutions? At each proposed price h one could project onto a list where it takes more than h rounds to print anything except defaults. This would force a merger to pay an arbitrarily high price. **It also forces a closed injection into the full fixed set.** The second field of the operator can be arbitrary. Even allowing finitely many different defaults at each h and changing them with h does not fix the construction.

A different failure occurs if the tests give all the desired identifications individually. In §4 even the family of **all closed arguments** to the key misses a closed injection of extra solutions despite the singleton default row. These are ordinary proofs in finite untyped λβ, including nonnormal operators and inputs. The [original count](../research/problem.md) stays open.

## 1. Comparing two advancing arguments

Use [parallel rounds](join-cost.md#1-what-changes-when-we-apply-f) of β, contracting any subset of initially present redexes inside first. Write d(M,N) for the least number of such rounds to a common reduct, counting the M path only and allowing infinity. Let ∂ denote one complete development. Use

    d(M,N) ≤ h   iff   N →* ∂ʰ M.

This is the [triangle property](replication-rate.md#4-comparison-costs). Advancing M by arbitrary reduction preserves an upper bound. For a literal template F with just one possible input write F[x] for substitution. Assume for now that every positive iterate Fⁿ[z] at fresh z has no reduct losing z. In particular this holds if there are two fixed classes.

At a closed tag t put Ω = (λa.a a)(λa.a a) and form the [growing inputs](growing-inputs.md#1-the-terms)

    O(b) = Ω t b,          D = λd.O(d d),          Aᵢ = Oⁱ(D D),
    V = λv b.F[v v (O(b))],                       Xᵢ(t) = V V Aᵢ.

The power on O means nested insertion. Then Xᵢ(t) reduces to Xᵢ₊₁(t) by one advance of D D and to F[Xᵢ₊₁(t)] by two head steps. Thus each tag gives one fixed class. No separation between tags is assumed.

**Uniform estimate.** For fixed h and t there is an effective C depending just on h,t,F such that

    d(Xᵢ(t), Xⱼ(u)) ≤ h   implies   j ≤ C + (i if t =β u, else 0).       (1)

In particular for inequivalent tags the cost tends to infinity with j uniformly in i. This assertion holds even when the **fixed classes coincide**.

**Retention.** Every reduct of V V z retains the fresh z. Use the [wave proof](guarded-arguments.md#2-a-general-erasure-lemma) with a changing final argument. Mark the initial call. Develop all old redexes in parallel, then finish the exposed argument binders in all surviving marks. In a half of a call the occurrences of v v (Ω t b) have rigid head v. Reductions in a half preserve the description with surviving copies of this expression, up to reductions of t. They can copy or delete it. Replacing the tracked copies by a single free input projects the body to a reduct of F on that input. A complete development in a call contracts its two halves at the root of their application and leaves the b binder waiting. External steps therefore move, copy or erase that pending call whole. Finishing the b steps leaves new marked calls using the second developed half twice. Each new final argument still contains z by the rigid Ω heads.

After n waves, cutting all calls to one fresh variable gives Fⁿ on it up to β, by substitution at each wave. At least one call survives by hypothesis. The waves extend complete developments, so every n-round reduct can continue to the n-th wave. This proves retention. Since Aⱼ has no binder reduct, exterior steps replay with the argument free. Thus **every** reduct of Xⱼ(u) contains a reduct of its Aⱼ, with all j successive frames Ω u′, u′ =β u, along right operands. In particular its size is at least j.

**Upper bound on chains.** On the left the h-fold development is literally

    (∂ʰ(V V z))[z := O′ⁱ(∂ʰ(D D))],           O′(b) = Ω (∂ʰ t) b.

Indeed no substitution for z at any development can create a new initial redex across the boundary since the inserted term never reaches a binder. A single downward chain can enter at most one substituted copy. The exterior and the base of that copy have fixed finite sizes, as does each side branch Ω (∂ʰ t). A chain can enter such a side branch at most once. Take for C the sum of those three sizes. Along the i added layers, a frame on the continuing chain can count towards the j required frames only if t =β u. Apply the triangle property to conclude (1).

## 2. A criterion for unrestricted infinitude

Use Church pairs ⟨u,v⟩ = λs.s u v and the literal operator

    F[x] = ⟨K[x],R[x]⟩.

We call K the key. Both templates are arbitrary except for the following tests on K.

For **each** h ≥ 0 take some [A123 list](finite-without-return.md#2-normal-generators) L, with the initial old argument installed, satisfying

    d(L[x],L[y]) ≤ d(K[x],K[y])              for all closed x,y.          (2)

Use a finite set of default terms bⱼ at this test and write Bⱼ = K[bⱼ]. Allow the empty set. Each bⱼ either has no binder reduct or reduces to ⟨Bₗ,v⟩ for some default in the same set and some v. We require literal reductions.

Use h complete forest waves starting from L[x], with complete development of old payloads and new prints left untouched at birth. For **each** print born in wave r, 1 ≤ r ≤ h, with raw program p, require either

* p cannot reach a binder within h−r+2 parallel rounds, or
* p reduces to a pair ⟨Bⱼ,v⟩ with one of these literal keys.

This includes both ends of each link that occurs. There is no condition on later prints. For instance it suffices to have a sequence of lists satisfying (2) in which the first possible binder of each fixed nondefault print tends to infinity with the list index, with the same property simultaneously for both ends and every fixed finite set of addresses. The old input must remain installed. Merely delaying a wrapper around an entire output need not give (2).

**Conclusion.** The closed program t ↦ X₀(t) of §1 injects all closed β-classes into the fixed points of F. The fixed count is countably infinite whatever the other component R is. No X₀(t) has one of the default keys, even if the family of defaults changes with h.

### Two facts about (2)

In these lists a mark on the original a y inside the binder with fresh name a survives in at least one copy in every reduct. Exterior steps never fire a y. They replay at a free y, where loss is impossible by cofinality of finished forests and the old input in each wave. The surviving mark still contains a reduct of y. Thus a single list with (2) implies

    if M(z) cannot lose z then K[M(z)] cannot lose z.

Indeed a path losing z gives a uniform bound from K[M(q₁)] to K[M(qₙ)] for qₙ = Ωⁿ I, I = λv.v, n ≥ 1. Each qₙ reduces only to itself and cannot supply a binder. Every reduct of M(qₙ) contains qₙ since exterior steps replay with z. By (2) the one fixed source L[M(q₁)] would have reducts of unbounded size at a fixed budget, impossible by finite branching. It follows inductively from the rigid pair that Fⁿ[z] never loses z. Hence §1 applies.

Next suppose d(L[x],L[y]) ≤ h with y unable to normalize. Complete to the h waves on the left. By the triangle property the right side reaches this same forest. A surviving right old a y′ in it is a structural slot. Indeed it uses the free a of the opened body, so cannot occur inside any closed payload, and it is nonnormalizable, so cannot lie in the normal generators or indices. The only other applications with head a are the designated wrappers. Consequently either

    d(x,y) ≤ h,          or          d(p,y) ≤ h−r                          (3)

for some print born in wave r. In the first case the old slot on the left contains ∂ʰ x and in the other case the slot contains ∂^{h−r} p. This is the [one-arm extraction](key-feedback.md#3-what-a-collapse-would-cost) applied before classifying any fixed inputs. We will use only y = Xᵢ(u), which cannot normalize by §1, since it advances to all later Xⱼ(u) with unbounded minimum size.

### Propagation

A comparison of any source Z to Xᵢ(u) at budget h, when Z reduces to a literal pair ⟨a,b⟩, gives

    d(a,K[Xᵢ₊₁(u)]) ≤ h.                                                  (4)

Advance the charged source freely to the pair. By [exact weak-head factorization](../formal/FrontierResearch/WeakHead.lean) the opposite binder reduct comes from the first pair F[Xᵢ₊₁(u)]. Now strip the pairs. A source without a binder reduct cannot meet Xᵢ(u) at all.

Fix h and its witnesses. If d(Bⱼ,K[Xᵢ(u)]) ≤ h, use (2) at bⱼ and Xᵢ(u), then (3). An old match gives the same bound at i+1 and some Bₗ by (4) and the default condition. For a print match the raw print can reach a binder within h−r+2. In fact the common endpoint is a reduct of Xᵢ(u), and every such reduct can reach a binder in at most two more rounds. Project the two head steps across the reduction to that endpoint by a parallel rectangle. This explains the extra two in the test. The second print alternative must therefore apply. Use (4) on that literal pair, again obtaining the bound at i+1. No extra rounds are charged in this propagation.

This would continue indefinitely at the same h. But by (2) the finitely many sources L[bⱼ] at budget h would have to meet L[Xₖ(u)] for unbounded k. The old input survives with minimum size at least k. This is impossible. The same argument rules out equality to **any** default key from **any** test. For a claimed equality start at its actual finite budget, use that budget's list and adjoin the original finite set of defaults to the current one. The default condition persists.

Finally if X₀(t) and X₀(u) agree take a finite h bounding their comparison. From a comparison at indices i,i advance the charged source to F[Xᵢ₊₁(t)] and apply (4). Project the key comparison by (2) and use (3). Any print match would force a default comparison at the next index, just ruled out. Thus d(Xᵢ₊₁(t),Xᵢ₊₁(u)) ≤ h. Induction and (1) give t =β u. The reverse implication is substitution. This argument uses no restriction on R, its action on a named family, or its own fixed points.

## 3. Applying the test to actual guards

The test is not vacuous. Take **any** computable table of pairs of closed terms for a list. Write its two endpoint programs as E(n),D(n), normal at a free Church index n, with any parameters to be installed already included in the guarded code as in [A123](finite-without-return.md#2-normal-generators). In both generators change each such program Z(n) to

    n I I i (λp q.q (p Z(n)))

with a fresh external letter i. Let K[x] abstract this i around the installed list. Specialize i to the following normal term for each m ≥ 1, with m arguments I in Qₘ.

    Pₘ = λa b₁…bₘ.a,       Qₘ = λv.v I … I,       iₘ = ⟨Pₘ,Qₘ⟩.

The generators remain normal since the head n is bound locally and the new parameter is filled by a normal term. Open the binder and substitute iₘ in a comparison to get (2). Substituting the same term without reducing it in two paths preserves their parallel bounds. At a numeral the new print reduces to Z at that numeral. Thus each coordinate has the **full original kernel**, by the list theorem.

Yet it takes at least m rounds to expose any binder of a raw print. Advance that print to

    (λb₁…bₘ.Z(n̄)) I … I.

There are m consecutive dummy contractions, each exposing the next, and the result has no outer binder before all m. Internal work in the body cannot change this. A path to a binder at lower price would still work from the advanced term by a rectangle. Choose m > h+2 at each h. No defaults are needed, so the fixed set contains the injection for arbitrary R. In particular the table may link **every** closed term to I. Then all the indicated coordinates are constant on closed inputs, even on every member of the injection. They are only designated coordinates, since i can take other closed values too.

The same price inequality (2) is available when reading literal fields along a succession of deterministic pair exposures. If two sources reach their first pairs by weak-head evaluation, advance the charged side to its literal pair. Factor the uncharged arm at the outer binder. Its endpoint comes from the other literal pair. Stripping costs nothing on each field. Repeat to any fixed finite depth. A merely β-correct decoder with no control of these exposures need not give (2).

## 4. Even all closed arguments can miss a whole family

There is a second obstruction. Use three [normal-generator lists](finite-without-return.md#2-normal-generators) L,G,J, with literal installation indicated by brackets. Define

    K[x] = λi.G[⟨i,L[x]⟩],      F[x] = ⟨K[x],J[x]⟩,     B = K[Ω],
    S = Y (λx.⟨B,J[x]⟩),        S₀ = ⟨B,J[S]⟩,

with Y any fixed-point combinator. Use these instructions.

* In L print just S₀ against Ω. Require actual reduction to these two literal terms. For instance guard each application in those finite texts by the local n I I, with n the index variable. Supplying a numeral permits stripping all guards under binders without firing the restored redexes. This description of literal recovery needs a qualification for self-reference, given below.
* In J link every closed q with q =β ⟨B,J[q]⟩ to S, using finite certificates. Invalid requests can just pair S with itself.
* G may for now have any computable table. Each old packet has form ⟨i,L[x]⟩. All additional G prints are closed, even with i free under K.

All programs can be chosen together. Here is one way to implement the first instruction without assuming that L literally contains its own text. Generate the ordinary finite syntax of L,G,J from a numerical index for their table algorithms, with standard interpreters guarded by the local index as above. For the L front use the [literal endpoint implementation](anchor-rows.md#literal-endpoints) or the following equivalent syntax method. For a given closed term use a computable bracket translation to an application tree over a fixed finite basis which **reduces** to the original term. Bracket abstraction of v at an application uses the usual S rule and at leaves uses K and I. Applying the abstraction to a fresh variable reduces to the original body by induction. For a binder itself use the literal outer λ of the abstraction combinator in its reduction, retaining all redexes of the restored body. More explicitly, for abstraction of a variable at an application M N use S ([v]M) ([v]N), reducing to λv.([v]M v)([v]N v) and continuing under the binder. At an independent leaf use K applied to that leaf and at v use I. Processing innermost binders first therefore gives reduction to the intended syntax. Evaluate a code of the finite application tree by returning its leaves and putting the two recursively evaluated children in application, without contracting that application. These operations give a literal reduction by tree induction. The numerical algorithm can compute the desired code of S₀ from the three syntaxes. The ordinary recursion theorem on indices installs the same index in them, as in [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound). No execution of the installed lists is required to compute their syntax. The other tables need only their indicated β-values.

**The whole key.** For any x,y a finite comparison of K[x] to K[y] gives (2) for this L. Open at fresh i. Complete the charged G side to its h waves. The old packet on the other side survives as in (3), since L[y] has no normal form by the perpetually pending list body. Its first field is the free i. It cannot match any closed print. Hence it matches the original packet. Strip the pair to get the L comparison at the same price. In particular K[x] =β K[y] iff L[x] =β L[y], the converse by congruence.

The single default b = Ω suffices in §2 with this same L at all budgets. The Ω print never reaches a binder, and S₀ has literal key B. Therefore all the X₀(t) are fixed, separated by their tags, and outside the B row. The row itself has exactly one class S by J and pair substitution. Also S =β S₀ gives L[S] =β L[Ω], so S really is F-fixed. These conclusions use no property of the closed G table.

**The projected answers.** Set

    P = X₀(I),            U(t) = X₀(⟨I,t⟩).

In G link ⟨i,L[U(t)]⟩ to ⟨i,L[S]⟩ for every closed i,t. This is a computable table using the same recursion on indices. The syntax of X₀ is computed from the installed programs. Then for **every** closed i and t,

    K[U(t)] i =β B i,          K[P] i ≠β B i.

The first statement follows by the prescribed links and the second by the exact kernel. Indeed the tags I and ⟨I,t⟩ differ by their rigid bodies, so L[P] differs from every L[U(t)] and from L[S] by the whole-key result (or by the exact kernel of L and the injection). Pair cancellation excludes the packet of P from every linked class. Thus P is distinguished at every projection. Yet U is a closed injection of additional solutions, all agreeing at every closed argument with the unique default. One can instead link all closed inputs in G. Then every coordinate is constant on all inputs to K and the whole-key calculation is unchanged.

**Limit.** This gives a failure of exhaustion for these programmed keys. It supplies no upper bound of two for a modified printer. In order to escape §2 while keeping (2) and two intended answers, some finite budget must admit no projected list satisfying the default test. In particular a trial mechanism must deal with affordable outputs whose first fields cannot be redirected to the permitted default keys. The next test is whether a repeated such output can use its own fixedness proof to supply that redirection before knowing which class it belongs to.
