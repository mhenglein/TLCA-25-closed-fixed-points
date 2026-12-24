# Removing the obstruction from nested arguments

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820672687) · [Branching after a delay](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820697150) · [Control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7821215620) · [Review and reproduction](../reviews/nested-arguments.md)

The [previous depth argument](finite-sites.md) placed arbitrarily many openings for one application in the same finite term. An opening could be nested in an earlier one. Even on a single path one could have room for all the required positions. Here we get **arbitrarily many disjoint single positions**, each reading one application after an outer delay. The delay can be absorbed over repeated use. This removes the need to assume that the gaps between nested openings reduce to the identity.

## 1. Result

Work in finite untyped λβ, with = for β equality, also at free variables. Let F be closed. Assume F z has no weak head normal form and needs the free z, so no reduct loses z. These follow under finite fixed count above one when F gives at least one zero value, as in [Finite sites](finite-sites.md). A zero has no abstraction reduct. Use exactly the [delayed fixed points Wₖ](finite-sites.md#1-a-literal-restart-after-a-chosen-delay) with K=k+3 forced steps before release.

Take any finite P(x,y) satisfying

    P(z,z) = F z,     P needs x,     every reduct of P has just one live x.

An occurrence is live when renaming that occurrence alone to a new variable makes the new variable needed. Thus one can have any number of dead copies. There is no restriction on live y's. One can take P(x,y)=F x under the corresponding hypothesis. More generally, if the live count of z is bounded on reducts of F z, choose a reduct attaining its maximum, name one live z by x and all other z's by y. No two live descendants of the selected position are possible since every other live position always keeps a live descendant.

**Theorem.** Suppose Wₖ belongs to a class A for unbounded k. Use A also for a fixed closed representative and write E(z)=P(z,A). For every m≥1 there is a finite T with exactly one occurrence of each of m free names and no other free names. For some r≥0,

    T(A,…,A) = A,                      Eʳ(Tⱼ(z)) = E^(r+1) z                  (1)

at every j, where Tⱼ fills all other names by A. Exponents denote repeated substitution. No bound on depth or computation time is assumed. There is no uniform bound claimed on r as m varies.

Thus for this A, for every fixed base b, one eventually needs **more than bⁿ** positions to find the input at depth n in the experiment of [Zero tests §1](zero-tests.md#1-a-simultaneous-comparison-with-costs), taking E for the operator. Even an observer who can inspect the whole closed syntax, knows the filler and can use noncomputable predicates faces this ambiguity. The same conclusion holds if an entire path can be named for one choice. The proof gives linear parallel time in n for each fixed base. More precisely, choose an integer m>max(b,1). For all n≥r the lower bound is m^(n−r). As in that experiment, in actual reducts we keep disjoint **groups** to certify membership in any prescribed open cone. If only the β equations are required, a single live position from each group suffices.

Conversely, a fixed exponential upper bound on an unbounded subsequence for **each candidate A** excludes every class from recurring infinitely often in Wₖ. This gives infinitely many distinct closed fixed points. We also give an effective selection criterion in §5. These conditions do not rule out an arbitrary F. In particular a split with one live x may not exist, and the ambiguity could have no exponential upper bound. [TLCA 25](../research/problem.md) remains open.

## 2. Two laws for an opening

Fix A and E as in §1. A context C has one input z and C(A)=A. We allow repeated occurrences for algebraic manipulations. Write CD for composition in the order C(D(z)). All laws below are **open**. Call C neutral or positive, respectively, when for some integer r≥0

    Eʳ C = Eʳ,                      Eʳ C = E^(r+1).                       (2)

Here E⁰ is the identity. We may always increase r. For a position in a closed term of class A, require the subterm there also to have class A. Replacing it by z gives a context with exactly one syntactic occurrence of z. A neutral or positive position is one whose context has that property. Positions are disjoint when neither contains the other. Positions may be below any number of binders.

### Liveness

E has no weak head normal form, needs z and has just one live z in every reduct. To see this for P, identifying the two free names preserves every weak head result, so there is none. Inserting a closed zero for y cannot supply a binder or make a variable disappear by a step across its boundary. Project any reduction back to P, keeping the y insertions separate. Conversely exterior steps at the open term work with all the current insertions. These two directions give the claims about need and liveness. Also E(A)=A, a closed zero. See [the projection and liveness proof](background-calls.md#2-three-facts-about-live-occurrences).

Every power Eⁱ needs z, has no abstraction reduct and retains just one live z in every reduct. This follows by the product rule from the same proof. After projecting a reduction to the exterior, each remaining insertion is a reduct of the inner zero. A free position inside is live exactly when the exterior site and that position inside are both live. In particular it cannot be erased by an intervention from the exterior that uses the inside as a binder. The rule includes the identity at i=0.

Each C in (2) needs z, since losing it would lose z in the power on the right. It cannot expose a binder, since then C(A) could. It has **just one live z in every reduct**. Two such sites would give two live sites in Eʳ C by the product rule. These stay distinct in a join to the power on the right, impossible. Renaming every dead occurrence separately permits all of them to be erased together, by confluence, since an erasure is unaffected by renaming other variable leaves. Thus a needed name has at least one live occurrence. Restoring any closed fillings at all the dead positions preserves the open equation by that joint erasure.

It follows that a finite list of disjoint positions of the indicated types persists on **every** further reduct. Follow all copies of each boundary through the concrete steps. Interior work changes a filling to a reduct, exterior work moves, copies or erases entire boundaries, since a closed zero cannot supply a binder. For each opening the full group of copies is a reduct of the old opening with its variable free. Keep its unique live position and restore all other copies to their current actual fillings. This preserves the equation, and positions coming from different groups are still disjoint. We only infer conversion after this restoration.

### Algebra at nested positions

Use a common sufficiently large exponent when comparing two laws. A neutral context followed by another neutral is neutral. A positive context with a neutral put before or after it is positive. For example Eʳ HN = E^(r+1) N = E^(r+1) when H is positive and N is neutral, using the neutral law at r+1. Only substitution into an open equation and addition of outer E's are used. We do **not** replace neutral words by identities under arbitrary surrounding contexts.

Suppose an outer marked subterm contains an inner one. The part in between, with the inner term replaced by z, is a context J. Indeed both ends are closed, so no free name of the part comes from a binder above it. Putting A in place of the inner one restores the class A. If the exterior of the outer position is C, that of the inner is CJ. We have the following possibilities.

| C | CJ | Consequence |
| --- | --- | --- |
| neutral | neutral | J neutral |
| neutral | positive | J positive |
| positive | positive | J neutral |
| positive | neutral | E^(r+1) J = Eʳ for some r |

For the last two lines use Eʳ CJ = E^(r+1) J and apply the law at CJ. A positive position outside another positive one thus gives a neutral gap, even when the gap does not reduce to z. This table also covers coincident positions by taking J to be the identity. No cancellation of E is made.

## 3. What would already give unbounded branching

Assume towards a contradiction that there is a finite maximum m of the number of disjoint positive positions in a single representative of A. There is at least one, from E(A) after retaining its live input. This maximum is over **all** representatives of A. In particular one can choose another equal spelling at any given position of class A when testing maximality.

There can be no disjoint neutral and positive pair. Insert another copy of the term at the neutral position. All outer positives outside the insertion still have their old equations since the inserted term has class A. Inside the insertion, the new positive has a neutral exterior before it, so is positive by §2. The same applies to the new neutral. For the next insertion use the new copy’s own neutral position, disjoint from its own positive and from all previously retained positives. Each insertion therefore increases the disjoint count by one. Nor can there be two disjoint neutral positions. Insert at either one a term having a positive position. That gives the excluded pair.

### Two disjoint power readings at this same A

We will use this fact only to exclude the last row of the table. Take two indices i≠j with Wᵢ=Wⱼ=A. Use actual paths to a common reduct. As in [Finite sites §6](finite-sites.md#6-literal-calls-from-another-history), on each arm start with the entire pending call marked. Exterior work moves, copies or erases whole marks. A pending mark has a unique redex. At each forced step through the penultimate one keep the next pending form marked. At the last step we get **literally** G(W) with G(z)=F z openly. Mark only its fresh child W and increase the generation by one. On the same arm all positions stay disjoint. Across arms they are disjoint at the end, since different pending types are distinct and no pending form has a proper closed zero.

Choose p≥1 at least the largest generation used. At each final mark of generation g on the first arm put F^(p−g) x and on the second F^(p−g) y. Calling this M gives

    M(x,A) = Fᵖ x,                 M(A,y) = Fᵖ y.

In each reading the other substitutions restore the marks up to β. The marked release preserves the reading since G(F^(p−g−1) x) = F^(p−g) x. Before release, changing a pending stage does not change the generation.

To obtain Eᵖ instead, form expressions B₀(x,y)=x and

    Bₗ₊₁(x,y) = P(Bₗ(x,y), Fˡ y).

Thus Bₚ(z,z)=Fᵖ z and Bₚ(z,A)=Eᵖ z, by induction using F A=A. For clarity, the side at level l in the definition is Fˡ y. Just keeping y unchanged at every level would not give the open diagonal.

Start with M(A,A) and the two sets of marked A's at the former x and y positions. Join its first opening at free z to Bₚ(z,z). Lift the path of the opening to the closed term, and on the other arm distinguish the two names of Bₚ along the path to that join. This lift is possible since identifying free names changes no redex or binder. Keep as the new first group just the positions that came from the first name in Bₚ. Its opening now gives Bₚ(z,A) by restoring all others at their actual class A. The second group is disjoint from these positions. Its entire opening has only advanced by reduction. Do the same for it with its variable free. This argument uses projection through closed zeros on the **same** concrete steps, as in [Finite sites §3](finite-sites.md#3-simultaneous-readings-including-nested-sites). It is valid even when the path for one group reduces every filling of the other.

We now have two disjoint groups reading Eᵖ z. By §2 each can be reduced to a single position with that open equation. This gives the required two positions for this A.

### No backwards step

Suppose E^(r+1) J = Eʳ for a context J fixing A. Then E^(r+p) Jᵖ=Eʳ by iteration. In the two positions just found insert Jᵖ(A). Each still restores A. In each reading replacing the A's at the input of that Jᵖ by z gives a context C with

    Eʳ C = E^(r+p) Jᵖ = Eʳ.

There are two disjoint groups, each neutral, hence by single live selection two disjoint neutral positions. This contradicts maximality. In particular the last row of the table is impossible even when J is the identity. We used the **whole exterior equation** at each of two disjoint positions. A right inverse equation need not be available inside an arbitrary context.

## 4. The price argument with free neutral layers

Fix a representative R with m disjoint positive positions. If the subterm at such a position is Y, choose a finite join with R. Let c be the largest number of parallel rounds needed from any Y in these joins. Every residual copy Y′ in any future reduct still has a path of at most c parallel rounds to some reduct of R. Indeed Y′ is a reduct of Y and we can push the original rounds through that path by the [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean#L45). It is enough to apply this separately to each retained live position.

Choose k with W=Wₖ=A and K=k+3>c. Here is the change from the earlier price. A closed T of class A is priced at q if it has one of the following two **literal** forms at that price.

1. T=N(wᵢ) with N neutral, wᵢ the pending form of this W after i forced steps, 0≤i<K and i≤q.
2. T=H(V) with H positive, q≥K and V priced at q−K.

In both clauses the wrapper N or H has exactly **one** input occurrence. Identity is allowed in clause 1. These are certificates of a spelling with one distinguished path, not a bound on the cost of computing the whole spelling from W. There is no assumption T is even a reduct of W. Other branches may have done arbitrary work. The definition terminates by decrease of q in clause 2. Price may be increased.

### Adding or removing a neutral exterior is free

If D is neutral with one occurrence, change N(wᵢ) to (DN)(wᵢ) or H(V) to (DH)(V). This keeps the same certificate price by §2. For the converse suppose T=D(Y) is priced and Y has class A. Compare that distinguished Y to the pending wᵢ or child V in the certificate, considering their positions in T itself.

* In clause 1 they cannot be disjoint, by the prohibition of two disjoint neutrals. Y cannot be properly inside wᵢ since wᵢ has no proper closed zero. If Y contains wᵢ, allowing equality, then Y=J(wᵢ) with J neutral by the first row of the table. This is a certificate at the same price.
* In clause 2 disjointness would give a neutral and positive pair. Y cannot be inside V, even at equality, by the excluded last row. Thus Y contains V, and Y=J(V) with J positive by the second row. This again is a certificate at the same price.

Only the pending form itself is required to have no proper closed zero. The surrounding neutral term may have many.

### One round up to further reduction

If T is priced at q and T⇒T′ is one parallel β round, some **further reduct** of T′ is priced at q+1. Here are details of that direction.

First consider a pending wᵢ by itself. If the round is idle, or there is another pending stage, the claim follows from the forced steps. At release we have G(W). Use a join at free z between G(z) and P(z,z). Lift the latter path with names distinguished and the former with W inserted. At the join the positions corresponding to x in P give an opening equal to E(z) on restoring the y positions at W=A. Keep just one live x. We have reached H(W) with H positive. W itself has price zero, so this has price K≤q+1. The work joining the open layer may be long. It is done **after** the paid round.

Now use a certificate with wrapper N or H. Project the round through its distinguished closed zero using [the one-round boundary calculation](finite-sites.md#2-paying-only-for-restarts). A parallel round may advance a filling and then copy it. Every resulting copy is a one-round reduct, allowing idle steps. It cannot supply a binder to a root contraction. More explicitly the application and binder cases project their premises. A contracted exterior redex first advances its argument and body, then substitutes. This copies closed fillings as wholes with the steps already spent. It does not reduce them again after copying. The resulting opening is an exterior reduct, so it has the wrapper's equation and one live input. Keep that live occurrence, restoring all other copies at their literal current values. This just gives a new decomposition of T′. In the next use of this argument start with a fresh label on that single selected position. The equation just proved for the restored wrapper ensures its labelled occurrence is needed. The choice of a live residual is made again at each step. At the retained child use the pending argument in clause 1, or induction at q−K in clause 2. Continue only inside this child. For N the resulting certificate can be prefixed freely by the new neutral wrapper. For H use clause 2 again. This proves the claim.

For a path of j rounds one obtains a further reduct priced at q+j. After the first use of the claim we may have moved past the prescribed intermediate term. Push the remaining rounds through this further reduction by the rectangle and use induction. No bound on the extra path is needed.

### Least price at R

There exists a reduct of R with some price. Join W to R, start with W at price zero, and use the preceding result on the path from W. Let q be the least such price and T a reduct witnessing it. The m old positions each still admit one live selection at T. The selected Y's are disjoint, positive and have the comparisons from the start of this section.

Clause 1 is impossible at T. The wᵢ in its certificate is literally pending by definition, regardless of the reduction reaching T. Compare the pending position with any one of the old positives. Disjointness is excluded. A positive inside the literal pending form is impossible at a proper position, and a positive outside or equal to that neutral position would give the excluded last row of the table.

In clause 2 the new positive position V must meet at least one old positive Y by maximality of m. If Y contains V, the gap is neutral, so prefix it to the certificate already given for V at q−K. This prices Y at q−K. If V contains Y, the gap is again neutral, so Y is priced at q−K by free removal. This includes equality. From Y reach a reduct of R in at most c rounds. The propagation result gives a further reduct priced at most q−K+c<q, a contradiction.

This proves unbounded disjoint positive counts. For each m take m such positions in one tree, replace those subterms by distinct variables and use the largest of the m exponents in (2). This gives (1).

## 5. From an upper bound to an effective sequence

For a class A occurring in the W family write m(A) for the supremum over all representatives of the number of disjoint positive single positions for E=P(−,A). It is independent of the spelling of A. Even without a second occurrence of A, any finite witness of size m gives (1) and hence the bound m^(n−r) by [Zero tests](zero-tests.md). Thus an upper bound bⁿ on an unbounded subsequence implies m(A)≤b. The bound could be established by any method that always locates some site from the given filling in the entire chosen open cone at those n. For example any family of routes hitting the input in every open reduct works, since in a common filled spelling the corresponding site is on that same route. This uses the disjoint *groups* with the common literal B.

If m(A) is finite, take R witnessing the maximum, with c as in §4. For any i with Wᵢ=A we have

    j≠i and j+3>c     imply     Wⱼ≠A.

Indeed a contrary equality would give the pair required in §3, and §4 only uses that pair and one chosen delay larger than c. This sharpens the conclusion that no class can recur infinitely often.

If m(A) has a common finite bound over the family, there is a **computable sequence of pairwise inequivalent fixed points**, nonuniform in F. Take the largest value of m([Wᵢ]) reached at infinitely many indices. Call it t. Choose i₀ beyond the last larger exception. Dovetail searches over i≥i₀ for t positions, with proofs of the equations, on arbitrary finite representatives of [Wᵢ]. These are finite β proofs with an existential exponent, so the search terminates. Such a witness is maximal by choice of the constants. Find joins to that representative from the t marked subterms, and hence a c. Output Wᵢ. Continue with indices above i and c. The displayed implication excludes all earlier outputs. This uses only existence of t and i₀. It gives no decision procedure for their values.

The [rightmost-path example](background-calls.md#noncoincident-but-not-disjoint) admits unbounded nesting, but the disjoint count is bounded. The [binary swap](zero-tests.md#4-exact-bounds-and-a-counterexample) has a disjoint pair and no subexponential bound, but has upper bound 2ⁿ in its exposed cone. These controls separate the cost of neutral nesting, binary branching and the present obstruction.

## 6. A genuinely nested binary example

Here is a case where neither a bound on depth at one application nor **any** finite list of routes fixed before seeing a term works. The proof above still gives a computable infinite sequence. Use R from [the guarded swap](zero-tests.md#4-exact-bounds-and-a-counterexample). Put

    D = λs z.s s (s s z),     Q = D D,       L(x,y)=Q(R(Q x,Q y)),
    G = λd.L(d d,d d),        A = G G,       F = λz.L(z,A).

Q z takes two head steps to Q(Q z) and A contracts to L(A,A). Hence F A=A, Q A=A and F(Q z)=F z openly. Every fixed X satisfies Q X=X for the same reason. The neutral gap Q is not transparent. It never reduces to its argument.

**Every reduction.** A reduct of Q u consists of a nonempty chain of applications ending at a reduct of u. The operators in the chain are Q or λw followed by a nonempty such chain on w. These descriptions are inductive. The only step in Q gives the binder with two links. Firing a binder splices its nonempty chain in place of its own link. Internal steps preserve the grammar also beneath binders. This proves the assertion and shows that an existing length of the exterior chain never decreases. Repeated head expansion can make it arbitrarily long. In particular all these applications are zeros with arbitrary u.

When u is a closed zero, every chain link applied to a closed zero has **one** maximal proper closed zero subterm, the immediate argument. The operator is closed and has a binder reduct. Inside Q the proper closed pieces of D are normal. Inside an operator λw.chain(w) any application suffix actually using w is open in isolation. Other closed pieces are in one of its operators, to which the same reasoning applies. Thus no closed zero occurs inside an operator. For R on two closed zeros the [exhausted graph](zero-tests.md#4-exact-bounds-and-a-counterexample) gives precisely two maximal proper closed zeros, the two arguments up to order and reduction. In all 54 open states the unique path to each of the two inputs uses a left choice somewhere. The [check](../experiments/captured-arguments/nested_check.py) verifies this last fact as well.

Take the cone with the n applications of F exposed as nested L terms on z, with second argument A. In all further reducts there is just one z. Indeed the same projection works with z free and with each surrounding Q application a zero. Only one copy survives, even syntactically, at every layer. Every reduct of F z joins this cone, hence has just one live z. At any positive power, advance to this cone or a common reduct with it. Expand the leading Q chain beyond any chosen depth. All paths to z must go right at each of those links, then eventually go left in the first R. This defeats any fixed finite list of routes by exceeding the first left choice of each route which has one. This also shows the failure of a bound on shallowest depth in any cone.

**After seeing the syntax.** Fill the exposed open reduct at its z by any given closed zero B. At each term traverse its tree of maximal proper closed zeros. Follow single holes, branch on two holes and stop other branches. After n binary choices continue through single holes only. On each path so obtained retain any occurrence of the exact B after the n choices, before stopping or continuing. There is at most one such occurrence on a path by the strict decrease of subterm size. The correct occurrence is included, by the preceding decomposition. This gives at most 2ⁿ positions. At n=0 one may take just the root. The method uses B but does not need to decide β equality.

Conversely expand A to the full binary L tree of height n with literal A's at all leaves. Opening any one of the leaves gives a reduct in the stated cone, by transposing at the appropriate R nodes under Q and unfolding the other A branches. Arbitrarily many additional leading Q links at each internal node can be prescribed on all these paths together. Thus 2ⁿ is exact. In the terminology of §5, m(A)=2 and m(X)≤2 for every candidate X in the W family, since the upper bound works at **any** filler and E=F independently of X. Therefore the W family contains a computable sequence of pairwise inequivalent fixed points. The term can have unboundedly many nested positive readings on each arm, for instance by inserting copies of Q at the selected A. The disjoint bound is essential here.

## 7. Remaining question

The proof upgrades the lower bound to every fixed exponential when just one split has an indivisible live input. The change is to charge only the path to one live child, and make adding and stripping neutral exterior layers free. Two places depend on this choice. After a parallel step two distinct live children may both be required for the equation of a wrapper. A family of disjoint groups can also meet another group by different kinds of nesting at different positions. There need be no single gap with the equations of §2. The theorem gives no general bound in either case. Even for a single live input the remaining question is whether a finite fixed count can coexist with the required **unbounded disjoint branching**. A change at one input site after a delay need not itself be fixed.
