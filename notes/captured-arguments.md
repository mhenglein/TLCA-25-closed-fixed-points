# Distinct captured arguments at a single return

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7811767210) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7811963510) · [Two bindings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7812228842) · [One binding](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7812675453) · [Review](../reviews/captured-arguments.md)

Take one deep visit with a frame pending. Suppose the frame eventually pops at a much shallower level. If the fixed count is finite, that **very pop** must receive more than any fixed exponential number of incomparable suppliers as the level difference grows. One binding gives the function at all the selected suppliers. Open that binding and one other as x and z. The arguments captured by their pushes have distinct β-normal forms

    x (x (… (x z))), …, x (x z), x z, z.

One pair of allocations works throughout a list. A second list uses just x and ends in I = λv.v in place of z. It supplies one actual pop even when the original computation diverges. One closed substitution produces distinct normal forms, another gives distinct unsolvable terms. These are ordinary operands in the unrolling. Restoring x alone collapses each list. Thus even a long list of genuine open differences does not give a list of inequivalent closed fixed points by restoration.

This strengthens the [return test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md) in a different direction from duplicating copies of a prescribed start. We obtain extra suppliers of one specified type with large **open** diversity. We do not increase the bound on copies of the original start's exact type. Violation for one base gives a closed injection of all closed β-classes into the actual fixed set. [§7](#7-how-much-width-is-possible-in-one-closed-calculation) gives a matching tower scale for dynamic duplication as a function of graph rank in a single finite program. [§8](#8-a-different-cost-for-genuine-returns) bounds how much rank a genuine drop must cost. The proofs about λ-calculus executions are ordinary proofs. [Problem 25](../research/problem.md) remains open.

## 1. Statement in the undecorated calculation

Terms are finite untyped λ-terms up to bound names. All equalities of classes use pure β. Fix a closed F. Give the application and F in Uᵢ = F Uᵢ₊₁ level i. Start from one or more occurrences of U₀ in a finite context at level −1. Allocate finite syntax as needed. A saved closure means syntax and a finite environment. Copying preserves syntax levels.

Use the call-by-name machine. An application pushes its operand with the current environment, then enters the operator. A lambda pops a frame if available, binds its variable to the saved closure and enters its body. A bound variable looks up this **dynamic allocation** and enters its closure. Each dispatch counts once. Height is the number of frames just before dispatch. With no frame a lambda displays. A free head also displays. Each segment starts empty. One can descend under a displayed binder with a fresh rigid name, into any operand of a displayed free head, or into the operand of any push never popped on an infinite segment, using the saved environment. We consider any one such path. We do not need to decide permanence.

At a pop take the next pending frame after that pop. At each lookup of its allocated binding take the top frame at that lookup. Their eventual pops, if any, are respectively its **result** and **insertion** recipients. Use both when they coincide. Reachability includes the starting pop. Rank is the maximum length in edges of an incoming path. Equivalently take zero with no suppliers, otherwise one plus the largest supplier rank. See §2 for the correspondence with the token definition.

**Opening.** To read a captured operand, inline its saved environment recursively. For two named earlier allocations X and Z, use fresh free variables x and z in place of their values whenever the inlining reaches these allocations. This distinguishes different calls of the same syntactic binder. Environments refer only to earlier bindings. All the reductions asserted below hold on any sufficiently long finite unrolling with an arbitrary fresh tail. They inspect no missing levels. Use the same unrolling for the finite list.

### What must occur

Fix any integer b ≥ 2. Either there is a closed injection as in §3 or there is a constant c ≥ 1 with the following property. Choose any cut p ≥ 0. Write j = n−p. At **each visit** of level n with j ≥ c+2 and height H, for each

    c < i < j,                 m = b^(j−i),

there is a list of m pops **before** the visit and another **after** it, in the same segment. The two lists may use different witnesses. Here are the requirements for either list, in execution order.

1. There is an outer pop Z at height H+1. Its single lookup is at H. Between them all visits, including the two ends, have levels in [p,p+c). The H frames below Z are untouched throughout. The whole interval lies on the specified side of the visit. There is no intervening exterior visit (level below p) separating the interval from the original visit.
2. An earlier pop X, also in [p,p+c), has exactly m lookups inside that interval, all at H+1. X can be in an earlier segment. At the r-th such lookup mark the top frame. It is consumed by the r-th selected pop Rᵣ. This pop has exactly one lookup in the whole calculation, at H, before the next lookup of X in the interval or, at the end, before the lookup of Z.
3. Each Rᵣ has rank between i+3−c and i+3+c. Its only possible direct recipient is the pop of the top of the common H frames. If that pop exists, both kinds of edge go to it. The Rᵣ are incomparable. The common H frames in this description are those of **this list**. Any exterior frames pending at the original visit are the very same frames at the corresponding positions.
4. The saved value of X reduces to I = λv.v. The first binder reached from its value is literally the same up to bound names at every Rᵣ after inlining. Open X,Z in the actual operands Aᵣ of Rᵣ. We have

       Aᵣ →* x Aᵣ₊₁   (1 ≤ r < m),              Aₘ →* z.

   Thus Aᵣ has normal form x^(m−r) z, with right nesting. Restoring the value of X while leaving Z open gives z at every position. No other earlier allocations have to be distinguished by new names.

**One opened name.** On each side, before this list, there is a second list of the same length with **the same X** and its own outer pop Z⁺. Use H+1 instead of H. The extra frame definitely pops at a common recipient T⁺ before Z. The same conclusions hold. In addition, opening just X, leaving the rest of the environment intact, gives normal forms x^(m−r) I in this second list. Filling x with λu v.u yields pairwise distinct closed normal forms up to reduction after any closing of the other free names. Filling it with Ω yields m−1 pairwise distinct classes without any abstraction reduct.

The height from Z through its lookup is at most H+2+c, and from Z⁺ through its lookup at most H+3+c. We give the implications for returns and for first queries in §6.

## 2. Projection and an independent reconstruction of the return argument

Here are the details of the starting argument we use. They also explain which kind of provenance can be read through a comparison.

**Why the stack gives the supplies.** On inlining, mark each inserted root with its pop's insertion token and the contracted root with its result token. Unite with the marks of the replaced variable and old application respectively. Discard marks of a consumed binder. In the machine defer each insertion mark to lookup. An application suspends all active root marks on its frame and starts the operator with none. A pop reads the binder's marks and restores the frame's marks with its result token. A lookup adds its insertion token. These three statements follow directly by substituting the stored closures, with their own earlier environments, in both children of an application and in a newly entered body. A root token thus reaches precisely the binder consuming the then top frame, if any. At a descent keep stored closures but discard the abandoned spine. This proves the two rules in §1. Any lower frame that pops is reached by successive result edges. A fixed pop has only finitely many ancestors. Across a previous infinite segment only the prefix through the permanent push chosen for descent can contribute, since it stores its environment then.

**Projection.** Perform one initial β-step, possibly at the same position in several disjoint copies. In the run delete the visits to the selected application, its operator binder and the lookups of that binding. All other visits remain in order with their heights. Indeed that push and pop are adjacent. Substituting the operand replaces each such lookup by entry to its captured closure. Extra bindings at the copied occurrence are immaterial by capture avoidance. This gives the simulation also with nested binders, aliases and arbitrary duplication or erasure. The two adjacent visits and at most one deleted lookup can precede the next surviving visit for one step. No infinite tail disappears. Displays and descents correspond, since the chosen permanent frame cannot be one of those adjacent peaks. The simulation can first be run through the push that supplies a saved operand.

For a retained pop the paired push and **all** its lookups correspond, with no new ones. At any kept visit each pending frame survives, since a deleted pair had to be adjacent. The two stack rules therefore give exactly the same outgoing edges at a kept pop in both calculations. This works in either direction, including lists of uses extending over future descents. The binder and each pending operand after inlining separately reduce to their new versions. This follows by carrying out the selected substitution inside the saved syntax and recursively in the values of the earlier bindings. It does not assert that a deleted binding can be reopened.

**Rank from adjacency.** In one projection a recipient cannot be deleted even if its immediate supplier is deleted. The recipient's push and pop have the supplier pop or its lookup strictly between them in the source. Consequently on an incoming path only the first vertex can be deleted. All surviving edges remain. Conversely a path of the target lifts along the same lookup and pending-frame incidences. At a kept pop the ordinary graph rank can only decrease, by at most one per initial step. This supplies a proof of the needed rank budget without a convention on inherited labels in the common term.

**Matching.** At each cut the two source traces used below are identical in visit positions, pairing and incidence, since different tags are never examined. Project to a common reduct on the two sides. Matching means surviving to the same position there. It is an increasing partial bijection on source positions. It matches exactly the forward graph at matched pops, including paired pushes, ordered lookups, heights, frame positions and sharing. A match to oneself is called alignment. All visits exterior to the cut align, by marking the unchanged exterior in both projections and reading the same ordered list in the common calculation. All paired pushes, lookups and recipients of an aligned pop align, by equality of the ordered lists. An aligned lookup conversely identifies its own allocator. A recipient by itself does **not** identify a supplier.

**Reconstructing the earlier count.** For the plain gate of [continuing query](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0caa4ce2ed850cfc139fa261488de00e2ebe564d/notes/continuing-query.md) use G(M) = h a M and omit w and its update in §3 below. Its setup has two binders instead of three. Along one ancestry the successive d pops supply one another by lookup. After c steps the d pop at relative level c and all later ones survive. Its closed half has no redex outside ignored tags, so all ordinary binders it delivers still begin their bodies with the gate headed by the bound h. A high ordinary pop survives and matches only an ordinary pop in the preceding band. The gate K and its last binder have a lambda or variable body, setup d has a lambda body, setup h uses its own bound head directly, and opposite high ordinary bodies disagree on the tag. For the h case the high ordinary body uses the **outer** h, never its own bound variable. A first K gate cannot match the opposite K by its tag operand. No high visit aligns, by that first gate just before it.

For a high start both the match and its inverse are defined, with one value earlier and the other later since the partial bijection is strictly increasing. Their minimum and maximum separately increase strictly. Suppose the start reaches an exterior pop B. Each image has the same cone of future uses, fixing B itself. For k = ⌊(n−p)/c⌋ take the cuts p+(k−1)c down to p in steps of c. At each cut adjoin the earlier images of the current starts. They are distinct and lie in a new lower band. This doubles the set at each step. Repeat separately with later images. The sets meet only at the start. Within each cone count the vertices reaching B. This finite count is preserved and would strictly decrease along a nontrivial path between starts. Hence the 2^(k+1)−1 starts are incomparable. In a finite segment with no specified B, count instead the vertices of the cone in that segment. Taking p one greater than the level of any exterior starting pop gives the uniform forward level bound by propagation of alignment. No backward alignment is used. See the [five-step test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly).

## 3. Delaying every node with a captured argument

Use fresh names and a possibly divergent closed label a. Write wᵇ t for b right-nested uses of w. Write [M] for a decoration, not a β-class, in this section.

    K = λq v.v,                    G(M) = h a ((w I) (w M)),
    [x] = G(x),                    [λx.M] = G(λx.[M]),
    [M N] = G([M] [N]),            T = λt.h a (wᵇ t),
    Dₐ = λd h w.G([F] (d d h T)),   Xₐ = Dₐ Dₐ K I.

Three setup steps, removal of the gates at h = K, w = I, and reducing T to I in the pending call give F Xₐ. Indeed T with these arguments reduces under its binder to λt.t. Thus Xₐ is fixed for every a. Unless the closed map λa.Xₐ is injective on closed β-classes, choose Xₐ =β Xᵤ for a ≠β u and paths to one common reduct. Fix c ≥ 1 bounding **single steps** on each path. This c works in all contexts, at every cut and on every path. Finite fixed count implies such a collision even on closed normal labels.

Keep levels below p literal. At each occurrence of the remaining unrolling install Xₐ on one side and Xᵤ on the other. Apply the two fixed comparisons there. For several copies use the corresponding step in the disjoint copies at once. We describe the **source** calculations before these comparisons.

At entry to each relative level k the setup pops d, h, w. For a given visit use the actual line of setups that produced its syntax. Denote their allocations by dₖ,hₖ,wₖ. This is well defined even when many copies enter the same level. Each installed continuation contains the d and h references and the update closure from its own preceding setup. The value at hₖ goes through earlier h bindings to K. The value at w₀ is I. The later values are the finite closures

    Wₖ₊₁ = λt.hₖ a (wₖᵇ t)          with the saved environment of setup k.

Here hₖ and wₖ denote references to actual allocations. Wₖ applied to M dispatches M with its original stack. Inductively its outer lambda binds t to M, its two K steps expose wₖ₋₁ᵇ t, and b successive applications of the preceding value return to the sole lookup of t. This is finite, even when M diverges. Every interior ordinary visit has the guard G in front of it. This includes variables, and the initial application of F to the next call. There is no extra ordinary variable at that next call.

Setup and these guards never examine the label or use any original frame. Delete this administrative work to recover exactly the ordinary calculation. In particular at an ordinary push, pop or lookup all pending frames are ordinary. An ordinary binding has exactly its ordinary lookups and ordinary paired push. This follows by entering each child with its original environment extended by the fresh setup names. It applies to saved operands and to arbitrary earlier descents. The graph on ordinary pops induced by the augmented calculation has the original edges, by the two stack rules. In particular removing administrative work cannot increase rank.

### Surviving setup means surviving syntax

At dₖ the immediately pending operand is the other half. For k positive the operator lookup of the preceding d supplies this pop. Consequently dₖ has rank at least k and survives whenever k ≥ c. Equivalently, the presence of the preceding d binding before a projection step puts a lookup strictly between this push and pop, preventing deletion that step.

The code at such a surviving dₖ is the literal closed D of that side up to reduction inside the labels. This stronger syntactic fact is useful. Initially the two halves are closed. No redex of a half lies outside a label, since every decorated operator starts with a variable head and d d h T has head d. A step outside a half can move or copy it intact. A step at its application to its first operand would delete this d event. By induction through the comparison, the copy entered at a surviving d has its whole body and its lexical binders still present, with at most changes inside labels. No argument is inserted under these binders by the **initial** comparison. The same applies when control leaves and returns to a closure created from this body. Concretely, for one initial contraction the only possible lost visits are its own application, binder and bound variables. None of the internal syntax controlled by a surviving d belongs to such a triple, except within labels, which are never entered. In particular every ordinary visit delivered at that level, and the new update lambda in that body, keep their syntax. This observation does not require matching the earlier initial d₀ or h₀.

At a high setup dₖ, k ≥ c, its match is an ordinary pop in [p,p+c). Here and below the band is in **absolute** levels.

* Another first d on the opposite side has an incompatible label. The two halves have three leading lambdas and a rigid h head with the label as first argument. A common reduct of these halves would give a common reduct of the two labels.
* The setup h binder has two leading lambdas and a rigid head. The w binder after supplying the previous arguments reduces to a one-binder term headed under that binder by w applied to two operands. Neither can have the class of Dₐ. The gate binders are K and I. Every update binder after inlining has class I. These exclusions hold even if some initial reductions have already been made, by the component comparison in §2.
* An ordinary high binder on the opposite side has body headed syntactically by the outer h with its two operands. The body is an application in the common syntax, whereas the first d body is a lambda. Exterior events align and cannot be partners.

At a matched pop, if the counterpart is ordinary, all of the counterpart's paired push, lookups, and pops of frames pending there are ordinary. By §2 this propagates in the forward direction. In particular hₖ,wₖ have ordinary matches, since their frames were pending at dₖ. They are in the same band: their static binders are part of a surviving setup, and the opposite high ordinary lambda has an intact outer gate. For hₖ compare the number of initial lambdas. For wₖ its body has the tag a, inconsistent with the opposite intact gate with tag u. Equivalently in the static w body the head is the retained outer h, so the different closed tag arguments would have to agree. This reasoning for w uses syntax at the surviving setup, not a claim that an arbitrary low w has a protected gate.

## 4. One interval, two names

At the visit in the theorem, consider the dispatch of Wⱼ at height H+1 just after the first application w I has delivered I to its pending argument w M. Let Z₀ be its t pop. Its single lookup is at H. For any i with c < i < j the interval between them has precisely b^(j−i) lookups of the **same wᵢ binding**. Indeed one Wₖ₊₁ runs b calls to Wₖ. Each of the b calls starts by looking up the stored wₖ in the one update closure of that line of descent. Each of these lookups is at H+1 with one argument above the untouched H frames. The top frame pops at that call's t binder. Its sole t lookup occurs at H before the next selected wᵢ use, or before the outer Z₀ lookup at the end. Every visit between Z₀ and its lookup has height in [H,H+2]. In particular all the work completes before the original node is dispatched.

The specified wᵢ lookups, the outer and selected t pops and their lookups all survive and match ordinary positions. For Z₀ follow the wⱼ binding to its lookup and the frame consumed there. For the selected calls use wᵢ in the same way. Each corresponding t lookup follows from its own retained binding. The t binder of Wₖ for k > c is the update from surviving setup k−1, with body h a (wᵇ t). It cannot match a high ordinary binder with the opposite tag at the corresponding argument. Thus the partners of these t pops are in the lower band. Name the partners of wᵢ and Z₀ in the other **ordinary** calculation X and Z. The wᵢ binding was allocated before Z₀. Each has exactly the ordered lookup correspondence asserted in §1, since every lookup of a retained binding is kept in both directions.

The same proof applies to the preceding w I with **one more frame** holding w M. The same wᵢ binding is used because both occurrences of w come from the same setup body. The first outer t pop gives Z⁺ in the ordinary partner. Its original sole lookup goes to the literal I, which takes that extra frame and has exactly one lookup with H frames left. Its partner T⁺ is ordinary by the pending-frame rule. The two resulting intervals are ordered and disjoint, with T⁺ between them. The first and second sets of m selected pops thus also use the same ordinary X.

### Why the whole interval is low, before or after

The first K pop in the guard before the two Wⱼ calls survives. Its h lookup and top frame come from the high setup. This K pop cannot match any administrative event of the opposite side. In particular another K would have the opposite closed first argument. The other possible binders are excluded by their classes as in §3 (D, its setup suffixes and identity binders). The same applies to the first K of every high ordinary visit.

Compare these two first K positions in the common segment. They are different. The later cannot fall anywhere through the earlier side's two Wⱼ intervals, since throughout that interval there are only administrative events. Consequently the earlier side's entire selected interval has ordinary partners for its two endpoints strictly before the other side's designated visit. In reverse, the later interval's ordinary endpoints must be after the earlier interval. They cannot be the designated high visit since they are low. There is no ordinary visit between the final t lookup and that dispatch. This gives both sides of the assertion.

From the first ordinary Z⁺ to the final ordinary Z lookup there can be no exterior visits, by exterior alignment. There is also no high ordinary visit. Its preceding first K would occur between the endpoints and match an administrative event inside the original interval. This was excluded above. The same exterior alignment excludes an exterior visit between a list and the designated visit. Any exterior frame pending there is present throughout the list. Indeed its push and, if applicable, its pop align when the respective event is exterior. More directly, at each selected lookup every original pending frame corresponds position by position. If either its push or its eventual pop is exterior, the frame itself aligns. We need in particular the case of an exterior recipient even if its push is interior.

A single initial step deletes only adjacent push-pop peaks and lookups, so the maximum height between retained endpoints drops by at most one. The reverse comparison adds at most c. Removing the extra work at the other side's ordinary visits does not increase height. The H original frames in the corresponding stack remain untouched. Otherwise a frame pending at a kept endpoint would pop before the next endpoint in one reading only.

### Rank and recipient

The source rank of the first d at depth k is exactly k. Its paired push has only the d alias lookups before the pop, with earlier d bindings as suppliers, and at depth zero the pop follows its push immediately. The h and w setup pops have ranks k+1 and k+2 by consecutive result deliveries. For each selected call from wᵢ its push is followed by the wᵢ lookup and the t pop. Its only incoming edge is the insertion from wᵢ. Thus the rank is i+3. Projection cannot increase this, and reversing the other comparison adds at most c. Removing administrative work from that side gives the upper bound. For the lower bound keep the chain from d_c through the d's up to dᵢ, then hᵢ, wᵢ and the selected t. All the partners on that chain are ordinary, with those very edges.

Both the selected pop and its sole lookup have the same underlying H frames. Hence each Rᵣ supplies the same next pending pop by both kinds of edge, or no one if no such pop exists. No Rᵣ can reach another, since that first recipient, when present, comes after them all. This is the direction in which the stack calculation is essential. A mark on an entire application does not mark the binder reached inside its operator.

## 5. Reading the actual captured operands

Work now in the **ordinary** calculation. No substitution of an Xₐ program for an unrolling is needed. Inline a long enough finite prefix, opening only X and Z as x and z. The following argument uses which lookups actually occur. It does not require a general backward simulation of incoming suppliers.

At a selected lookup of X the top frame holds Aᵣ. The value of X runs until it consumes that frame at Rᵣ. It cannot use the operand before this pop. Thus at each of these uses it supplies the identical first weak head binder, with environments inlined. Between Rᵣ and its only lookup the H outside frames are untouched. Replacing this binding by a fresh variable v gives a computation of that binder's body to v with no arguments. Before the lookup no step could have consulted v. This proves that the value of X reduces to I, by head steps and reduction under a binder.

At the sole lookup of Rᵣ the machine enters its captured operand, with the H frames below. Up to the next selected X lookup, or the final Z lookup, none of those frames is consumed. Thus we can delete the H-frame suffix from this part of the run. No earlier lookup of X or Z in that part intervenes, by the exact list in §4. Stop at the next such lookup. With the two names opened we obtain precisely

    Aᵣ →* x Aᵣ₊₁,                     Aₘ →* z.

For clarity, an operand may have passed through other allocations. Inlining the old environment at the start and at the stop commutes with these intermediate machine steps. A push or lookup leaves the inlined spine unchanged and a pop makes one capture-avoiding head step. The extra frame at an x stop is the frame consumed by the **next** selected pop, so its saved term is exactly the next A. This also proves the equations in the presence of nested binders. Substitution and confluence give the normal forms and their distinctness. The value of X is independent of Z by time of allocation. With that value restored every power returns z.

### One name for the list with the extra frame

Open X only. When the operand stored at Z⁺ is entered at its unique lookup, it reaches T⁺, a binder consuming the extra frame. The body reaches its own bound variable with no extra arguments. Indeed in the decorated source the extra pop is the literal I applied to w M, and the next visit is its bound lookup. The projection retains the Z⁺ lookup, the pop and this lookup. In the opposite calculation there can be inserted steps between them, but **no lookup of X** can be inserted. Such a lookup would have its own partner since X is retained. No outside frame is consumed. Thus even with X open the operand stored at Z⁺ reduces to I. Substituting it back for the second name gives exactly x^(m−r) I. Filling x with λu v.u adds one fresh ignored binder per step. Filling it with Ω gives Ω^(m−r) I. Here Ω = (λv.v v)(λv.v v). These terms are rigid under reduction and different for different exponents. For positive exponents no reduct is an abstraction. They remain different even though none of those positive powers has a weak head form.

### One changed allocation for the direct return as well

Suppose the common top frame pops, or the segment ends in a display. Now change **only X**, leaving the captured operand of Z in place. Let P(x) be that operand with X opened. The resulting Aᵣ reduce to x^(m−r) P(x). After filling x by I, P(I) has a weak head form. Indeed the actual run at the lookup of Z enters that operand. Until the first consumption of an outside frame it runs on its own. Such a consumption requires a binder, and a display before consumption also gives a weak head form. The actual X value reduces to I. Use confluence and weak head factorization.

We can even fill x by the single closed term Ω = (λv.v v)(λv.v v). All m results are pairwise β-inequivalent. Close any remaining free names first, if desired, by a substitution preserving the weak head form at I. For example, after reaching a rigid variable with q arguments, assign it a constant function with q+1 binders. Use one substitution throughout, avoiding x and bound names.

Here is the argument. Ω has only itself as a reduct, so Ω M =β Ω N implies M =β N. Equality of different powers would give

    P(Ω) =β Ωᵈ P(Ω)                       for some d > 0.

Thus P(Ω) has arbitrarily long prefixes of single Ω applications on the right, up to β. This is impossible for any Q(x) with Q(I) weak head normalizing. Induct on the number of deterministic weak head steps of Q(I). First run Q(x) with x free. This must reach a display, since otherwise filling I would follow the same divergence. A lambda or another rigid head is incompatible with even one such prefix at Ω. At a head x with q operands, the rigid Ω spine at Ω forces q = 1. Indeed a reduct of Ω with q operands has just that number of operands after Ω, with no contraction across their boundary. For q=0 a contraction gives Ω itself. Inductively adding an operand cannot create a root contraction since the operator has no abstraction reduct. Distinct arities cannot meet because stripping the common trailing applications would leave Ω against Ω with at least one operand. The left child of the former is a lambda, that of the latter an application. If the operand is L(x), cancellation gives the same unbounded-prefix property for L(Ω), whereas Q(I) uses a further identity step to L(I). This contradicts induction. This proof uses no rule identifying observationally equal terms.

In particular one common closed replacement separates the operands, including m−1 without a weak head form. It changes a local allocation. It does **not** show that any of the changed terms are fixed by F.

## 6. Consequences and limits

**Direct return.** Let a level-n pop e supply a level-l pop B with l < n. Set p = l+1. For a result edge use the first visit in the body of e. For an insertion edge use a lookup of e with B's frame on top. Both are level n, since the body and bound occurrences are syntax of the same F. The calculation can be in a later segment for a lookup. The first visit in the body need not itself be a pop. The top frame aligns by its exterior pop. Thus the lists of §1 supply the very same B by both edges. All these suppliers occur before B. Before and after refer to the chosen visit. The one-name conclusion applies.

**Longer return.** For a path e → r → … → B, use the same visit for the first edge. The frame of r is pending throughout the selected interval in the decorated calculation. Its pop survives, with an ordinary counterpart r′ because it is pending at a matched ordinary event. The whole remaining path matches from r to r′ in the sense of §2: its image starts at r′ and ends at the same B, with all subsequent edge types preserved. Hence every selected pop has a path to B of the original length and specified types. The single changed allocation still suffices since r′ pops. To keep the lists in the segment of e even for a later lookup, apply §1 directly to the visit at e. Its own frame is pending during the delay and its ordinary partner reaches B. This alternative adds one edge.

**First query.** In a context on Fⁿ y, stop at the first head y, y fresh, following descents at displayed binders or rigid heads other than y. The same prefix on the unrolling reaches the application of Uₙ. The earlier list with p = 0 is entirely in the original open prefix. Its relay lookups have all completed. The equations with x,z therefore hold on the literal open terms with tail y. This needs no hypothesis on a later response. For descents at permanent frames one must ensure they remain permanent in the unrolling. No such extra condition is needed for §1 on an actual infinite segment.

**Growth.** Taking i = c+1 gives m = b^(n−p−c−1). Under finite fixed count this holds for **each** integer b ≥ 2 with its own c. For direct returns, or paths to a specified B, if the difference n−l is unbounded, the required number of distinct captures grows faster than A^(n−l) for every fixed A > 1. Take an integer b > A. The factor b^(−c−2) is then fixed. This holds already for a single pair of opened allocations per list, and the ranks of the selected suppliers are at most 2c+4. The coefficient in the exponent is not claimed uniform in the cost c. For a finite segment with maximum visited level n use p = 0. Its width w satisfies n = o(log w) as n tends to infinity, uniformly along such segments. The same lower bound on finite antichains applies to a specified visit of a divergent segment.

Consequently even an exponential upper bound along an unbounded subsequence, for the stated lists or merely the containing width, would give the closed injection for a sufficiently large fixed base. This uses the hypotheses of the return problem. There is no assumption of a bound on all dynamic duplication.

### A finite count with arbitrary open diversity at a shallow return

Here is why a bound must use more than finite fixed count, fixed code size and the number of opened names. For a fixed b ≥ 2 set

    L = λd h w s.s (w I) (d d h (λt.h Ω (wᵇ t))),
    F₀ = λu.L L K I.

F₀ ignores its input and has just one closed fixed class, that of L L K I. Apply U₀ to j copies of λa r.r, then λa r.a, then a final operand. After these selections the w of stage j executes on I with the final frame pending. Its outer t pop supplies Z and the initial w binding supplies X. There are exactly bʲ uses of that binding between Z and its lookup. Their pops are all identity calls at height two. Each supplies the same final I consuming the final frame. Opening both allocations gives the powers on z in §1. Opening only X gives the powers on I. Restoring X gives just z. Replacing X by Ω instead gives distinct closed operands with I as tail, yet F₀ still has just one fixed class. The relay ranks are bounded independently of j, since the initial w is allocated just once.

All the internal syntax of this example is at level **zero**. The control rules out a bound at fixed level independent of context, and any automatic passage from these open or closed differences to fixedness. It does not exhibit the required unbounded returns for a finite-count operator.

### What fails when the input is never demanded?

Here is a sharp control using earlier results. Even one fixed class and **no head demand at depth one**, including descents at permanent pushes in arbitrary contexts, allow a closed injection on the entire domain. There can be infinitely many disjoint complete histories with all their future iterates distinct. Thus the hoped-for collapse of concealed differences fails even on inputs with predecessors at every depth.

Take the [exact list classifier](../research/claims/C021.md) J with its own code used in the following searchable rule. Print (P,Q) whenever P,Q are closed and there are β certificates of J P = P and J Q = Q. Use (I,I) on failed tests. To avoid an assumption of self-quotation, use the [enumerator construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/congruence-feedback.md#3-self-reference-and-exactness). A program applied to its own syntax numeral builds the code of the list with that very enumerator. A test index encodes both terms and the two certificates. The two endpoints are printed on separate indices with one endpoint bit. The equality test is finite checking of given certificates, never a decision about general convertibility.

Now J has a fixed point by ordinary recursion. Any two fixed points are linked and therefore equal as outputs, hence equal as inputs by fixedness. Every printed link is consequently β-trivial. By exactness J is injective. Its literal output after one step supplying the input has an outer binder λa, then a stage with its input in the box a P. The recurring head block moves that box into a tail, never entering the box or the tail. It repeatedly consumes its own new frames. This follows from the [stage calculation](../research/claims/C020.md), also directly from the [five-argument form](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/finite-without-return.md#2-normal-generators), which can be used throughout instead. Entering this output with any argument in place of a changes nothing in that loop. Any extra pending frames left permanently in place came from the context. Descending to them just restarts the same argument. Thus no input occurrence in a marked J y can be queried on any such path. No iterate erases even a single pair of distinct closed inputs.

For completeness, J misses I since the stage cannot reach its argument variable. Here is the short [history diagonal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/complete-orbits.md#1-extending-an-action-on-names) specialized to J. Prepare closed names Z(i,j) by program self-reference. Test in bounded stages all certificates of

    Jᵖ Z(i,0) = Jᵘ Z(r,0),             (i,p) ≠ (r,u),      p,u ≥ 0.

Until a certificate at stage s, each name at j returns J Z(i,j+1) after checking through stage j. The names are the literal applications of a single program to its own code and the indices, so the tests can build the terms without running them. On a first certificate at stage s, choose cutoffs dᵢ ≥ s. Names at j ≥ s now return J^(max(dᵢ−j,0)) I. If i = r use dᵢ = s. Otherwise use dᵢ = s+u and dᵣ = s+p+1, with s elsewhere. This forces the two sides of the certificate to be different iterates of the missed I, impossible by injectivity. Thus there is no certificate. The names give actual complete histories and the claimed disjoint forward iterates. None of these names is a second fixed point.

**What would bridge the gap?** One sufficient statement is interpolation on the fixed part alone. For any two fixed classes P,Q of a finite-count F with bounded demand, find a total computable operation on written closed terms, respecting β, returning F-fixed classes on every input and hitting P and Q. It need not be a closed λ-program or a retraction on all fixed points. Search for equality to representatives of the finite fixed set. This gives a total computable β-invariant label on all closed terms. If it had two values a term waiting on its own code could return a representative input with a different label, a contradiction. This is the [two-anchor decoder obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/complete-orbits.md#exact-criterion-at-finitely-many-anchors). In §5 the changed arguments are not certified fixed, and the control here shows why complete histories alone cannot replace that requirement. Finite fixed count gives the label on the fixed promise. It supplies no known extension of the required kind.

**First question.** Can the family of lower-level computations, with a common pair of opened allocations inside each and with all the indicated lookups, occur at every cut of a genuinely deep return? The shallow control implements an arbitrarily long list at one cut. It supplies no recurrence across cuts.

## 7. How much width is possible in one closed calculation?

[The proposed rank bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7813723953) fails by a large margin. Measured by the receiver's graph rank R, the optimal general scale for one fixed finite input is a **tower of exponentials with height proportional to R**. This holds even at bounded stack height, in a single segment with no varying context. We prove both bounds. Then §8 gives a different obstruction for genuine recursive returns.

### What direct delivery already tells us

For a direct insertion edge e → B in an actual finite-term run, the operand captured at e reduces to the inlined binder at B. At the supplying lookup that operand is entered with B's frame on top. Strip B's frame and everything below it. The run up to the first consumption of that frame is a weak head reduction to the binder. This works even when the original operand was captured on an earlier segment. Hence **all** direct insertion suppliers to one B capture the same β-class. The same proof applies to any sufficiently long finite realization of a finite history on an unrolling.

For a result edge the corresponding equality is for the application of the sender's binder to its operand. If all those binders are β-equal to one function injective on the relevant inputs, the operands again agree. Without injectivity even the actual closed values can be different, as below.

Opening gives more information than recording those closed values. For any finite collection of corresponding **retained** allocations one may open them simultaneously on both sides of a projection, each pair with its own fresh name. At every corresponding push the inlined operands still agree up to β with these names free. Indeed in the substitution proof of §2, when inlining reaches an opened allocation, stop on both sides with the same name. A deleted binding is never a stop. Its operand uses its earlier environment on both sides. Substitution for that binder therefore commutes with the stopped inlining, exactly as before. This compares records at the original visits and does not claim that the opened computation runs through those visits. The five-step row still prevents choosing a source backwards from a common recipient.

### An upper bound for a fixed initial term

Let T be any one finite initial term of size s, counting one per node. Set S₀=s, Sᵢ₊₁=2^(Sᵢ). The completed interval ending at a rank-R pop has length at most

    2                                  if R = 0,
    2 · 4^(2 S_{R−1})                  if R ≥ 1.                    (5)

In particular this also bounds the number of distinct direct suppliers to this pop. Count result suppliers by their pop inside the interval and insertion suppliers by one of their lookups there. A visit used for one kind cannot be used for the other. The bound is independent of how late we are in the calculation, with no termination or height hypothesis.

Here is the [complete development observation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/open-acceleration.md#2-comparing-adjacent-layers) in this machine. A pop has rank zero exactly when the push and pop are adjacent. Otherwise some intervening lookup with this frame on top, or the last pop of an inner frame above it, is a supplier. The adjacent pairs are precisely the visits to syntactic redexes in the static term. Reduce all original redexes inside out, each once, never a newly created one. Each selected application and its own operator lambda persist as that redex until selected. The projection of §2 deletes exactly their dynamic pairs and uses. In particular a newly adjacent pair which was not an original syntactic redex is not selected. All rank-zero pops disappear. The graph on the remaining pops has exactly the original edges between them. Every positive rank decreases by exactly one, by deleting the first vertex of a longest incoming path. No other vertex of that path can have rank zero.

After R such developments the given pop survives at rank zero, with interval length two. One parallel round on a term of size u gives size ≤ 2ᵘ. For a contracted root the substituted size is at most the product of the two developed sizes. The abstraction and application estimates follow by addition. The inside-out realization uses at most u single contractions. The total number of single steps is therefore at most S₀+…+S_{R−1} ≤ 2 S_{R−1}. Each costs at most a factor four on a retained interval, proving (5). This argument does not assign one fixed size s to arbitrarily deep finite expansions of an unrolling.

### Lower bound in a single fixed run

Use a second pass through a numeral. The first pass stores the next numeral, the second makes the large family of calls above one and the same pending frame. Here all letters are fresh at their binders.

    N = λf k.f k,                    D = λd f k.d f (d f k),
    B = λp k.k p,                    H₀ = λg p k.g (D p) k,
    Hₑ = λg p k.e (g (D p) k),       I = λq.q,
    C = λc n.n H₀ B N (λs.(λe.n Hₑ B N (λu.I) (c c s)) I),
    T = C C N.

Take the closed operator λx.T. It has one fixed class. Run its value T with the empty stack. Round j starts with n representing mⱼ, where

    m₀ = 1,                     mⱼ₊₁ = 2^(mⱼ).

More precisely the state closure is N at first. Thereafter it is a chain of mⱼ₋₁ actual D applications ending in N, with the earlier p bindings between them. Each update stores D p as a whole argument under a new p binding. Both passes look up the same n allocation, and every Hₑ closure of the second pass refers to that round's single e assignment. A call to D makes two consecutive passes through its input, with the second supplied as the continuation of the first. A call to N produces one use of the supplied step. Thus n H B N K makes mⱼ step calls, each replacing p by D p, and ends at K (D^(mⱼ) N). This follows inductively from D P H B →* P H (P H B). No prior normalization of the numeral takes place. The extra identity in Hₑ is called once per step, before entering the continuation. The first pass uses H₀ and captures the enlarged numeral at s. The second uses Hₑ and discards the second copy, delivering I to the frame holding c c s. Call the pop taking that frame Zⱼ. Its lookup resumes the next round.

The single e binding has rank zero. Each one of its mⱼ uses at height two immediately causes a distinct rank-one identity pop. Both that pop and its sole lookup have Zⱼ's frame next. They therefore all supply Zⱼ by **both** edges, with no other direct recipients, and are incomparable. Open that round's e binding in their operands. The last reduces to I and each earlier one reaches x applied to the next. The proof of §5 gives all mⱼ distinct normal forms and their common collapse on restoration.

### Rank audit

The height throughout the calculation is ≤ 6. Through Zⱼ the maximum rank is ≤ 5j+7. We give the details since bounding only the heights of these numerals would not prove the claim.

Use M = 5j+1. The c pop has rank j via the c aliases alone, and n has rank j+1 by result. At the start of the round every stored state alias from the preceding round, including s and the earlier p bindings from both H₀ and B, has rank ≤ M. This is initially vacuous. The table gives bounds in both passes. Height here omits the extra bottom frame of the second pass.

| Binder | Height | Possible incoming suppliers | Rank at most |
| --- | ---: | --- | ---: |
| d of D | 5 | none, literal D applied to its operand | 0 |
| f of D,N | 4 | state lookups via n, old s, old p or current d, and the d pop if present | M+1 |
| k of D,N | 3 | its f pop | M+2 |
| g of H | 3 | lookups of f | M+2 |
| p of H,B | 2 | pops or lookups of numeral k or g | M+3 |
| k of H,B | 1 | its p pop | M+4 |
| s or u | 1 | lookups of k of H,B | M+5 |

For the table, keep the two pending parameters p,k below every numeral traversal. On encountering D p, the push for d is immediately consumed. The lookup of d in the next traversal can follow an old p back to another piece of that same stored numeral. It never looks up a newly built state of this pass. At D the right call d f k is suspended as the new continuation. At N the f lookup delivers H to that continuation frame. Following the g or numeral-k aliases to resume a suspended call takes place with the next p,k already pending. Hence those lookups supply a **p** pop, not a new g or numeral-k pop. This is why the rank does not accumulate per numerical iteration. The last such chain reaches B. The pending k in the step bodies is passed by alias. Only B enters that k, with the enlarged numeral pending. This accounts for every case in the table. The Hₑ identity calls add just one temporary frame each time. The final I consumes the bottom frame with rank ≤ M+6. Its lookup is on the empty stack. The new c lookup is under its own new push, and the stored state bindings for the next round are bounded by M+5.

Consequently the number of directly supplied different open powers in one return grows faster than any fixed-height tower in its receiver rank. For a tower of fixed height h, taking h base-two logarithms of mⱼ gives mⱼ₋ₕ, still eventually greater than any polynomial in j. Together with (5) this gives the stated scale up to constants in tower height.

### Different closed operands, with no change to the surrounding run

Here is a variant at the same scale on **result** edges. Replace the value I of e and the step in the second pass respectively by

    E = λq.q (λa t.(λv.t) (Ω a)),
    Hₑ = λg p k.e (λb.b p (g (D p) k)).

The value of p after i updates is Dⁱ N. These terms have distinct normal forms, the positive Church numerals 2ⁱ. Each q pop now captures a pair. Its first projection returns this very p. Thus the actual closed captured arguments are pairwise inequivalent. They share one e allocation and one literal E binder. Each q pop supplies Zⱼ directly by result. Its sole lookup supplies the pair binder b at the frame holding the displayed selector. The b pop supplies Zⱼ by result, and its lookup supplies a. That pop supplies t by result. The t pop and its lookup both supply Zⱼ. These forward cones agree in order, incidence and sharing, including the common Zⱼ. This does **not** claim identical operand records, which would contradict the separation just proved. Nor is q a direct insertion supplier to Zⱼ.

There are also mⱼ ignored v pops with pairwise different **closed arguments without any abstraction reduct**, namely Ω (Dⁱ N). Equality would cancel the inert Ω and identify the distinct numerals. Each v pop supplies Zⱼ by result alone. Their lexical binder has different environments but always has class λv.I since the continuation reaches I. These examples distinguish equality of binder classes, identity of an allocation, agreement of outgoing graphs and equality of the entire record.

The extra q,b,a,t pops have ranks 1,2,3,4 respectively and v has rank zero. They occur with at most three frames, do not increase the table entries, and end at the same next continuation. This gives the same height and rank bounds. In both variants all the internal syntax in the unrolling of the constant operator is still at level zero. No inference about an actual deep level difference follows from the large counts alone.

## 8. A different cost for genuine returns

Let a level-n pop e reach an actual level-l pop B by a specified path of length d ≥ 1, with n > l. Under finite fixed count, for every positive integer r there is a constant Cᵣ depending only on r and F such that

    rank(B) ≥ d + r(n−l) − Cᵣ.                                      (6)

Thus even the part of the longest incoming path **in excess of the specified path length** must grow faster than any fixed linear multiple of the level drop. This applies to insertion paths, result paths and mixtures across segments.

Use the [tall gate](slot-arguments.md#height-and-a-prescribed-slot) with left depth r, no extra dummies, and cut p=l+1 at the visit of e itself. At relative level j=n−p sufficiently large, its P push matches an ordinary completed interval of relative height rj+O(1). The frame about to be consumed at e is pending immediately below that P frame in the source. Its matched pop e′ is ordinary by the retained lookup and pending-frame rule. The full path from e matches a path from e′ of the same length and edge kinds reaching the very same B, since B is exterior. Every frame simultaneously above e′ in the matched interval will be consumed before e′. Successive consumptions of the frames present at maximum height give successive result edges into e′. There are at least rj−O(1) such edges. Append the original path's image to B. This proves (6), increasing the constant to cover small j. We have not inferred that e′ is e or that any incoming source of an aligned event must align.

In particular, if the exact rank slack rank(B)−d is at most a fixed linear function of n−l on a sequence of unbounded drops, finite count is impossible. The shallow tower shows why a counting bound based just on rank would lose this information. The remaining question is whether the same operator can meet (6) and the open-operand tests at every genuinely deep return.
