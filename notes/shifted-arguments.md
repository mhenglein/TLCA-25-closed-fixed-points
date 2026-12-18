# Moving whole rows from shared β expansions

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840633060) · [Two combs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840921033) · [Carrier count](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840983935) · [Single steps](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7841503338) · [Review](../reviews/shifted-arguments.md)

Two rows can put the same call at four positions. With three rows it has eight positions. Both the setup for the call and its pending arguments move. Yet a frame carrying the actual call can wait through an entire earlier row. This remains possible with bounded deletion, the actual variable lookups and uses, arbitrarily long insertion chains, and a common final pop.

Here is a λ example replacing the abstract array in the [carrier proof §7](forwarded-arguments.md#7-how-much-sharing-is-still-possible). With m nested rows, n input identities and a chosen level i from 0 to n it gives

* at least 2^m distinct setup positions, with isomorphic forward cones reaching **the same actual pop** in one finite segment,
* height 2m+n+2−i just before the corresponding ordinary activation,
* exactly 2i + m(3n+7) + 6m(m−1) actual carriers in its ordinary prefix,
* one comparison per row, each from its **own shared β expansions** of the same two raw programs, with at most 99 single β steps from an expansion to the common reduct.

Thus m=n and i near n/2 give exponential multiplicity and quadratic carrier count. The positions belong to one actual raw machine run. The shifts compose as partial maps of that run, with no single conversion path assumed to do all the shifts. They can be repeated at any row. The calculation keeps every retained push and pop pair, lookup owner and ordered list of uses. There is no bound on the *number* of deleted visits, only their consecutive run length.

**Scope.** This is a test of what one can infer just from those projection and counting data. The comparisons use larger contexts that consume the two different terms, with literal copies on both sides of the selected occurrence. They allow a different initial factoring for each row. They do not arise from a single comparison between the closed solutions, localized at successively deeper unrollings. The operator here has infinitely many fixed classes. No conclusion of [the finite-count test](forwarded-arguments.md#2-the-quantitative-test) is contradicted.

## 1. A computation that returns I

Use pure λβ. Work under a binder for a fresh name e, or equivalently in its body with e free. Write

    I = λv.v,     J = λu x.u x,     S = λv.I,      F = λz f.f z.

Use the [guarded terms](forwarded-arguments.md#3-a-comparison-that-can-be-repeated) with two closed normal labels a=I and b=λx.x x (called u in the code). For completeness, K=λa m.m, G(V)=h t V for label t, and [V] guards **each** syntax node of V by G, including variables. Set

    Dₜ = λd h.G([F] (d d h)),             Xₜ = Dₜ Dₜ K.

A setup means the first binder pop of this application. Inlining the two arguments and the operator there gives Dₜ,Dₜ,K. Opening the two binders and clearing the guards gives F Xₜ. In particular Xₜ I reduces to Xₜ and Xₜ S reduces to I. With ordinary head evaluation the former goes on to the child and the latter stops. In the first computation the child closure may use aliases of d and h. Its inlining is still Xₜ. For n successive I arguments and then S, there are n+1 setups, numbered from 0. There is an insertion edge from each to the next. The lookup of the previous d is under the new frame for d. At a first setup there is no incoming edge, since the two pushes lead directly to that binder. At later ones only the lookups in the operator alias chain can supply incoming edges there. They all come from earlier setups on the same leaf. The longest incoming path length is therefore the setup number.

In fact the Xₜ inject closed β classes for this F by the [height-zero test](forwarded-arguments.md#2-the-quantitative-test). In the ordinary infinite expansion F U₁, descend under the f binder in λf.f U₁, then into the displayed argument of f. Repeat. Every activation has height zero, violating part 3 at arbitrary depths if any two inequivalent labels collide. Only the elementary reductions on I and S are needed below.

## 2. Building the two programs

Use a finite grammar of three kinds of closed terms with specified bases. These are bookkeeping sorts. All calculations use untyped terms.

| Kind | Terminal | Other productions |
| --- | --- | --- |
| A | I | P(A)=A I, H(L,A,R)=L (B(A) (R I)), Zₜ S |
| continuation | J | B(A)=λu x.(A u) x, C(L,R)=λu.L (R u) |
| stream of colour t | Xₜ | Zₜ I |

Here L,R have continuation kind. The symbol H counts as one production even though its expansion contains a B. Every term reduces to the indicated terminal by induction. In particular B(I) and C(J,J) reduce to J without η. Write ht for production height, zero at a terminal and one plus the maximum child height otherwise. The truncation [T]ᵣ keeps r productions on each branch and uses the base of the appropriate kind and colour below that. This notation has a subscript, unlike guarding. The result is T for r≥ht(T).

Each [T]ᵣ₊₁ reduces to [T]ᵣ. At depth r reduce each still present nonterminal, now with terminal children, to its terminal. There are **eight** possible closed expressions there, counting both colours twice. They occur disjointly, including when inside lambdas. A shorter branch is left alone.

Start T₀ᵗ with Xₜ applied to n successive I's, then S. Write hⱼ for ht(Tⱼᵗ) and suppress n throughout. Given both Tⱼ's, make two combs, for 0≤r≤hⱼ.

    L₀ = R₀ = J
    Lᵣ₊₁ = C(Lᵣ, B([Tⱼᵃ]ᵣ))
    Rᵣ₊₁ = C(B([Tⱼᵇ]ᵣ), Rᵣ)
    Tⱼ₊₁ᵗ = P(H(L_{hⱼ+1}, Tⱼᵗ, R_{hⱼ+1})).

Each comb has one full copy of its child next to the centre. The two combs have height r+1 at length r>0. Indeed the new B has height r+1 at the (r+1)-st step. Thus h₀=n+1 and hⱼ₊₁=hⱼ+4. The two opposite associations are important. Putting the longest cell deepest in a comb can double height at successive rows.

The raw programs are Tₘᵃ e and Tₘᵇ e. They differ only at **one** central X. No guard ever uses the label. Their runs, including the order of visits at syntax addresses, height, push indices, pops and binding lookups, are identical after ignoring unvisited code. Both end at e. For example C(L,R) u x enters L (R u) x. A continuation passes control to its first argument with one value, possibly deferred. An A on a fresh variable returns that variable with no other arguments, by head normalization and A →* I. The variable can be replaced by a closure, leaving all lower frames alone until that access. For a stream leaf the preceding direct reduction specifies the same behavior. In particular the original frame for e is consumed exactly once.

## 3. One row at a time

Choose row j, counting the innermost as 0. Use the occurrence on the central path and put h=hⱼ. Its two H subterms have the same outer context and combs. In the a arm shorten all positive-depth profiles in the left comb by one. At the empty end reduce C(J,B(I)) to J. This makes L_{h+1} into L_h **literally**. In the b arm do the mirror operation on R, reducing C(B(I),J) at the end. The other comb in each arm is unchanged. Now write L=L_h, R=R_h, x=Tⱼᵃ, y=Tⱼᵇ. One ordinary contraction in each arm suffices.

    L (B(x) (C(B(y),R) I))    →    L (B(x) (B(y) (R I)))
    C(L,B(x)) (B(y) (R I))    →    L (B(x) (B(y) (R I)))

This uses only C(P,Q) V → P (Q V). In particular no change in cell order or η conversion is being used.

### Uniform bound in ordinary single steps

Directly reducing all the selected cells can take unboundedly many steps. The following factoring is part of the construction.

On **both** raw programs mark the same disjoint sites in the **two** combs. On each side these are the bottom productions used to shorten all its profiles and its one empty-end expression. Collect occurrences of each closed template separately by side. Replace each group by one fresh variable and abstract the resulting list of variables over the entire program, applying the abstraction to the original closed templates in order. The resulting two sources still have the identical machine history apart from the unread labels. They have at most 2(8+1)=18 parameters.

1. Discharge these parameters in order to recover the raw program.
2. Alternatively reduce each template argument on the chosen side to its base **before** discharging the parameters. Discharge all of them and make the one displayed boundary contraction.

For the bottom instances H, P, C, B the costs are respectively 7, 1, 3, 1 single steps. For the two S applications they are 15 each and the two stream advances 17 each. Either empty end takes 4. These numbers use the first redex in prefix order, stopping at the literal base, as in the [script](../experiments/captured-arguments/shifted_check.py). They can also be obtained by reducing the application of K to each encountered label and payload in two steps. In a stream advance clear exactly the outer guarded F, stopping at the next X. Thus the second path takes at most 18+76+4+1=99 steps per source. Missing arguments only reduce the bound. All placements are capture avoiding. This is an ordinary β diagram, with a different pair of initial expansions allowed for each j.

### Identifying the histories

The raw program also reduces to the displayed common term by the direct steps on every copy. The order correspondence from this longer path is the one induced through the bounded diagram. To see this, give each constructor and variable visit its source index. The parameter setups consume their own initial pushes and introduce a lookup on entering each selected copy. Inlining that lookup supplies the closed argument, with the exact pending stack of that visit. A step in the closed argument can be made first there or separately at its inserted copies. In both cases a visit enters the same argument body after deleting that extra lookup, with the same contraction in it. No contraction crosses a site boundary during the shortening. The last displayed contraction is then identical. This proves, on either arm, that the indices retained by path 2 are a subset of those retained by path 1 and that the induced raw projection is the direct one. No matching of incoming suppliers from opposite arms is used.

For clarity, one initial single contraction deletes the visited adjacent push and pop, and the lookups using that pop. A consecutive run of deleted visits is bounded uniformly for a fixed number of **single** steps here. For one step a deleted push and pop can lead to a deleted variable in the body, and that variable jumps to the argument closure. The standard inverse address words for a single initial redex have length at most four. At an inserted argument root the word adds the variable address to that root and possibly the two redex addresses. Outside the insertion the only added addresses are the two redex addresses. Composition multiplies the bounds. Thus even 4^99 suffices as a length bound on inverse words for path 2 and hence on the intervening deletions after removing the setups of path 1. Termination here is at the retained free name e.

Use the resulting increasing partial bijection on the raw histories, with the two histories identified by visit index. Retained pushes, pops, slots, and the complete uses of retained bindings match, by direct substitution as in the [projection proof](forwarded-arguments.md#3-a-comparison-that-can-be-repeated). No pending frame at a retained visit can be deleted. All result and insertion edges **out of** a retained pop are retained and reflected. In detail, a result goes to the eventual consumption of the next pending frame. At a lookup the insertion goes to consumption of the then top frame. Each relevant push is pending across that visit and its pop is paired with it. Uses of the retained pop correspond in order. This gives the whole forward cone on both sides, with any multiple uses distinguished. The original push of e is untouched by all the direct reductions. Its pop is matched to itself.

## 4. Following the shifted calls

At the boundary the entire central x on the a side corresponds to the full left cell x on the b side, which is earlier in the run. This follows from the two displayed contractions. A cell on the left with positive profile depth corresponds to the next earlier cell, via the reduction of its profile. A cell on the right has the reverse correspondence. Within a cell it is the projection of the specified syntax reductions, so one can follow copies **inside** a child. Evaluation order also follows directly from C(P,Q) u x → P (Q u) x and B(A) u x →* A u x. The work of A runs before u takes over with the forwarded value. In particular the left comb is visited from its empty end towards its full cell, then the centre, then the right comb from its full cell outwards.

Start at setup i of the central leaf. Use the a-to-b correspondence at row 0 some r₀≥0 times, then at row 1 some r₁≥0 times, and so on. Reuse the **visit index** in the a history after each move. All these histories are those of the one raw pair. We claim the moves are defined and give distinct positions for every vector satisfying

    Σⱼ max(0,rⱼ−1) ≤ i.                                                  (1)

Here are the addresses and the check that a chosen setup survives. At a row digit 0 means the central child. Positive r means the r-th left cell counted outwards from the full one. To read the resulting address, descend from the **outermost** row inwards. If the current row of height h+4 has lost s levels by truncation, then

* at 0 the path to the child costs two productions, so its loss from h is max(0,s−2),
* at r>0 the path costs r+3 productions, through P, H, r comb links and B. The cell already has depth h+1−r. Thus its loss from h is s+r−1.

These are exact by composition of truncations. Start at s=0. All the losses encountered, also at intermediate moves, are ≤i by (1). The child height is at least n+1 at the innermost row, so the cell and all the required productions exist. The final leaf is literally X applied to n−s identities then S, with the label of its location.

Induct over the moves. A first move at the next row inserts the whole previous address in its full left copy. A further move truncates one more level from that profile. Along the chosen address this either changes nothing at the leaf or removes its innermost X I by X I →* X. In that reduction the new literal X is the recursive child after substitution. Its two pushes and setup are those of the child, with any operator aliases in the contracted prefix removed. All later setups follow exactly as before. The first setup can be lost only when the remaining target number is positive before the loss, by (1). Other shortening sites are disjoint from this leaf. Hence the image is setup **i−s** there, with n−i identities still pending. The same calculation applies even when other earlier digits inside the profile are positive.

Distinct vectors make distinct visits since at the first different address choice they select disjoint subterms. In particular digits 0,1 always work. With k extra moves at each of l specified rows one can use digits 0 through k+1 there if lk≤i. Each selected setup has a chain of length at least i minus the total extra moves into it. Their whole forward cones are isomorphic by §3. All contain the same pop of e, directly by following successive result edges down the pending stack, one per slot. The segment is finite and edges go strictly forward, so equal-size cones preclude a path from one distinct selected setup to another. This proves incomparability. The visits need not have different inlined triples.

The reversed correspondence gives moves into the right comb. For the count we use only earlier moves. These comparisons do not assign the levels of a single recursive unrolling to the surrounding rows.

## 5. Counting frames for the one chosen activation

At **just the central leaf** replace X by the ordinary unrolling, stopping when the chosen level i is first demanded. This prefix is computed by putting Fⁱ y in that occurrence with fresh y and running up to y. There are n identities to consume, so the access is genuine. One could keep unrolling instead and choose the level-n descendant. Everything else in the surrounding context, including all other X's, stays literal. The calculation is linear on the marked y. Track each push whose argument contains y after inlining the environment. Each such carrier is consumed before the access to y. No two overlap.

First consider a clipped or whole T used **on** an external marked argument v. Include its initial frame for v and count up to entry into v. The count is exactly one.

* I consumes the frame directly. A leaf with its S present finishes by returning I. A truncated stream simply has fewer I arguments.
* For a row with its P present, its operator before that last I is a closed term reducing to I. On a fresh name it reaches that name with no extra pending arguments, by head normalization and confluence. On I it therefore enters the literal I before touching any external frame. This I consumes the frame for v. All previous work was disjoint from the one mark.

The P is important. The fact that A reduces to I would by itself allow many transfers of v after its first consumption.

Now use a continuation L on a marked continuation v and an unmarked value x. Include the initial frame for v, stop at entry into v with a value pending and count only frames carrying the mark. Denote this count by t(L). For the L's in a full left comb,

    t(J)=1,       t(B(A))=2,       t(C(P,Q))=1+t(P)+t(Q).

Indeed J consumes v and x and then pushes only x. B consumes v and x and pushes x and v. Its A on v costs one including that push, by the preceding argument. Finally C consumes v and pushes Q v as the marked argument for P. At entry to Q v the value is unmarked. It now pushes v for Q. These counts concatenate actual disjoint frame intervals, even when v is read through a chain of environment lookups. The left comb of length h+1 costs 1+3(h+1).

To reach the centre of a row, P supplies the unmarked I. The left comb forwards the marked expression B(A) (R I). When this expression is entered it pushes R I, then B consumes the two unmarked arguments and pushes them again. The marked A is now the operator. Hence there are exactly the left comb's carriers and **two** extra pending frames on entry to the next row. The leaf supplies n+1 frames and e contributes one at the bottom. Each ordinary F step costs two carriers, the recursive child in F's application and its transfer to the I consumed by λf.f z. This removes one of the n pending identities. Thus the height at access and the total count are

    2m+n+2−i,             2i + Σ_{j=0}^{m−1} (1+3(n+2+4j)).

Restoring the chosen X at the centre gives the same outer history and, at the i-th setup, two extra pending frames. They are pending at the endpoint, so neither counts as a carrier of its operator. In the guarded trace we can also mark the actual operator half at that setup. The total then has **7i** in place of 2i. In each preceding level it travels in the argument for d (the right half, possibly through aliases), in the two ordinary arguments for z and the consumed I, and in exactly four gate payloads. Those are the outer application gate, the gate on the f abstraction, the gate on f z and the gate on z. The λz guard precedes substitution of the marked operand, and the f guard does not contain it. Tag operands do not contain the chosen copy. The final chain of d lookups adds no pushes. At i=0 the initial operator is the left half and needs none of those transfers. An ambient frame transferring the marked continuation can remain pending while a whole earlier cell runs. The many moving positions of §4 therefore do not each pay for a new transfer of the chosen activation.

## 6. What remains

The comparison at a row uses *both* flanks. If the only conversion had to take place at the central X, no such diagram would exist for this F. A proof forcing much more transfer must use additional information, for example that the **same local** comparison works inside every disjoint occurrence at a cut, independently of the surrounding terms. The example also leaves open bounds that use a uniform bound on the size of the initial context. It grows here. No bound from finite syntax alone is inferred.

[The experiment](../experiments/captured-arguments/shifted_check.py) checks literal β reductions, histories, positions and counts. [The Lean test](../experiments/captured-arguments/shifted_lean.py) checks the two rotations, the common reduct given descending profiles at arbitrary height and the cost rule for abstracting one shared template. The history and general counting arguments above are informal. See the [review and evidence](../reviews/shifted-arguments.md).
