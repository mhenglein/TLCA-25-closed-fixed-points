# How many times must one later call travel in an argument?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839570460) · [First frame](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839686011) · [Sharing](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839971814) · [Two cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840195370) · [Review and checks](../reviews/forwarded-arguments.md)

Suppose a closed F has only finitely many closed fixed classes for β. Choose **one actual call** at depth n in the ordinary unrolling of F. Mark just its own ancestry. Before even reaching its ancestor halfway down, the computation must have carried the mark in at least a constant times n² **different pending arguments**. These frames have disjoint lifetimes. All occur in the segment of that halfway call. The estimate allows arbitrary stack heights, duplication, erasure and divergence.

If the height at that ancestor is sublinear in n, the count grows faster than every polynomial. Bounded height requires exponential growth. In the other direction, any polynomial bound forces linearly many different slots on the stack of the ancestor, with pops in specified intervals of recursive levels *after* the ancestor. We give a quantitative alternative for each interval.

This concerns the actual copy, even among many calls to exactly the same code. The [return argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/returning-supplies.md) counts isomorphic forward computations going to the same event. A frame below all of them can stay in place throughout. We use its actual birth and consumption and the part of the calculation from which the chosen copy can come. Failure of the estimates for every choice of constants gives a closed injection of **all** closed β-classes into the fixed classes. These are ordinary proofs. We have no general upper bound, or implication from a bound on observable recursion alone to uniqueness in [TLCA 25](../research/problem.md).

## 1. Following a particular copy

Use pure λβ up to renaming binders. Run the unshared head machine on any finite context with any number of holes filled by

    Uⱼ = F Uⱼ₊₁

starting at level 0. Give the displayed application and F level j. The surrounding context has level −1. Expose a suspended Uⱼ on demand at its **activation**, the visit to this application. Push an operand with its environment at an application, pop at a binder, follow a bound variable to its saved closure at lookup. Height is the number of pending frames just before the visit. Number slots from 0 at the bottom. Display a bare binder or a rigid variable. One can start another segment with empty stack under that binder with a fresh name, in a displayed argument, or in the operand of a permanent push in a divergent segment. Take any such path. For the history leading through a permanent push keep only the prefix through that push, with its saved operand. The whole segment is still used to determine permanence.

Fix an actual activation w of level n. Inspect its finite history, inlining the saved environments without sharing. Each ordinary configuration consists of an operator and the list of operand terms. Use a distinct mark on each suspended call occurrence. At a push separate the two children. At a pop follow copies by ordinary capture-avoiding substitution. An inlined lookup just reads the substituted value. A descent selects a body or an operand, and an activation makes the one new suspension inside its application. Thus a particular later suspension comes from a **unique occurrence** at any earlier instant, counting the new suspension as coming from the activated one. Many later occurrences can come from one earlier occurrence. This rule is just inverse bookkeeping for a specified copy in a single execution. Even two uses of the same environment field in different pending operands give two different occurrences after inlining. No identification of suppliers on different reduction paths is used.

On this history there is exactly one ancestor activation at each level i between 0 and n, including w. Call the chosen level-i one v, with h frames there. At any time before v in its segment the mark of w is on a single suspended U_g with g≤i. At v it is on the very operator Uᵢ. A **carrier** is a frame pending before v whose inlined operand holds this mark. A frame that stays pending keeps its operand unchanged. Thus if it is a carrier at any instant it is one throughout its pending interval, up to consumption. It must be consumed before v. Distinct carriers cannot overlap, since at an overlap the marked occurrence would have to be in both. This also shows why one frame seen at many visits must be counted only once.

Let N be the number of these different frames in the segment of v before v. Use the whole unrolling to give each of the h frames at v its eventual pop level. Use −∞ for no pop. For a first fresh query at level n take w to be the activation at that query, continuing by the ordinary unrolling for the later pop levels. The preceding prefix must be a path in that unrolling, as is automatic for binder and rigid-head descents. If descending at divergence, require the chosen push to remain permanent there.

## 2. The quantitative test

There are integers c≥1 and B≥1 depending only on F. Take any i≤n and any m≥1 with

    i ≥ 4cm,             n−i ≥ 2Bm.

Divide [0,mc) into m bands of c levels each. For **any L consecutive bands**, 1≤L≤m, put k=⌊m/L⌋. Write J for their union. Count as D only those carriers in slots whose frame **at v** has pop level in J. This tests the slot number. The earlier carrier and the later frame there are different allocations. Then

    N + ((k+1)^(L−1) − 1) D  ≥  (k+1)^L − 1.                         (1)

All the carriers needed on the left can be witnessed at ordinary pops of height h+2. At each witness the operator through its first two arguments represents a closed fixed class when unfinished calls are read at one common fixed point. The carriers need not have inequivalent values.

1. For m≥2 take disjoint pairs of bands. Put b=⌊m/2⌋. By (1) with L=2 we have N+bD≥b²+2b at each of the b pairs. The D's sum to at most N since the sets of slots are disjoint. Summing and cancelling b gives **2N≥b²+2b**. Take i=⌊n/2⌋ and m the greatest allowed integer. This gives the quadratic bound for large n.
2. Suppose N=O(n^d) for some fixed integer d≥0 and that choice of i,m. Take L=d+1. For all large n **every** such interval must have D≥k/2, since otherwise (1) gives growth of order at least n^(d+1). Thus h=Ω(n). Along any family with h=o(n), N/n^d tends to infinity for every d, by applying this to subsequences. For bounded h, some consecutive empty run has length at least ⌈(m−h)/(h+1)⌉, giving the exponential assertion by D=0 and k≥1.
3. There is also a single-frame conclusion without any reserve n−i. At a level-i activation, for any p≥0 with i≥p+c, there is an ordinary pop of height h+2 earlier in the segment at a level in [p,p+c), with no intervening level below p. Its bottom h frames include an actual carrier for this activation. The height falls below h between the pop and v.

The [five-step projection example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly) permits movement even at arbitrarily high rank. We will use the movement itself.

## 3. A comparison that can be repeated

Take the [plain gates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/continuing-query.md#3-marking-all-the-visits). Use fresh names and an arbitrary closed label t.

    K = λa m.m,                   G(M) = h t M,
    [x] = G(x),       [λx.M] = G(λx.[M]),       [M N] = G([M] [N]),
    Dₜ = λd h.G([F] (d d h)),     Xₜ = Dₜ Dₜ K.

Two setup steps and clearing the gates reduce Xₜ to F Xₜ. This takes at most four parallel rounds. A round contracts any subset of the redexes already present, inside first. The two contractions per gate take two rounds across the whole syntax, since h has value K and nested gates can be treated in parallel.

Suppose Xₐ =β Xᵤ for β-inequivalent closed a,u. Take S=Xₐ and c≥1 bounding the two lengths of paths to a common reduct in single steps. Finite count supplies such a collision even on normal labels. We allow arbitrary labels so failure of every bound gives the closed injection λt.Xₜ. There is no reduction inside a half Dₜ except in copies of t. In particular no application of F in the code makes a redex since even its operator is guarded. Any triple of reducts of

    Dₜ, Dₜ, K                                                         (2)

will be called a record of type t. Its application represents the closed fixed class Xₜ. An ordinary pop has three components given by its inlined binder and first two operands, when available. We read suspended calls as specified in §4.

### What is matched

Cut at p≥0. Keep earlier levels literal. Put Xₐ or Xᵤ at level p and install the comparison in all disjoint copies, doing corresponding steps simultaneously. The two source traces have the same positions, including the extra work. Each interior activation at level j≥p starts with setup pops dⱼ,hⱼ, followed by the gate for its application. Each original interior visit has one gate. None examines the label or consumes an ambient frame. At dⱼ the inlined triple is exactly (2) with its source label, and the bottom frames below the two setup arguments are the original ordinary stack. At ordinary pops all frames are ordinary. These descriptions follow by induction using the bindings for d and h. In particular the recursive child d d h has precisely a whole Xₜ after inlining.

Here are the projection details used from [the return proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/returning-supplies.md#3-matching-a-whole-cone) and [its reconstruction](captured-arguments.md#2-projection-and-an-independent-reconstruction-of-the-return-argument).

* One initial contraction deletes the selected adjacent push and pop whenever visited and the lookups of that binding. Substitution with the saved environment gives the same remaining visits in order, at equal heights, with matching pairs and binding uses. Inlining at any kept pop gives one parallel round on each component to the corresponding component. For a pop use the parallel substitution rule on body and operand. A deleted binding has already been substituted. For descents use the saved closure or a common fresh name. The deletions have bounded runs for each initial step, so an infinite computation cannot disappear. Permanent frames survive. The same proof applies to corresponding steps in disjoint initial copies.
* On identifying the two source orders this gives one strictly increasing partial bijection between them, by equality of projected positions at the common term. Exterior visits of levels below p align, since the exterior syntax has the same marks in the common calculation from either side. A matched pop compares the pending frames in order, **including their own pushes, eventual pops and ordered uses of those bindings**. A frame pending across a retained event cannot have been deleted by an adjacent pair deletion. An unconsumed frame aligns by permanence in its slot or by position at the final display. One with exterior pop aligns by that pop. The same holds for an exterior push.
* There is a result edge to the pop of the next frame below a pop when consumed. At each lookup of that binding there is an insertion edge to the pop of the then top frame when consumed. The push and pop of any recipient enclose the supplying pop or lookup. In a single projection, even the direct recipient of a deleted pop therefore survives. On any path only its first vertex can disappear. Outgoing edges from retained vertices match by the frame and lookup rule, on both sides. A path of length r edges into a pop guarantees its survival for r≥c and a path of length at least r−c after matching. This applies separately at each new cut. No incoming alignment is assumed.

### The protected visits

Call levels ≥p+c high. Along the ancestry from the cut to v the d pops give an insertion path of length i−p. Indeed the operator occurrence of d at each new setup reads through the preceding binding with the new d argument on top. This holds even if later calls occur after descents. Hence each high d survives. So does the h pop with its frame pending there, all the h lookups, and the first gate pop at such a lookup. The second gate pop follows by result. The gate returns its guarded child. In particular a high ordinary abstraction pop survives by that same pending-frame rule.

The surviving d retains the code under its lambdas up to reductions of labels. Its application is never a deleted step. Before a high ordinary pop can lose the outer gate in the body of its binder, the first K of that gate must be contracted. This K comes from the surviving setup. Equivalently, on the static path through the comparison, a surviving setup abstraction keeps its whole body, where only labels can reduce. Opening the setup during machine execution substitutes for its parameters on both sides, with the fresh gate redex unselected. This argument applies through each step and covers unused bodies too.

It follows that a high ordinary pop has an ordinary partner at a level in [p,p+c). Its body begins with an intact application of K to the tag and payload. Neither a setup nor gate binder has that form, and the opposite high ordinary body has the other tag. A high d also has an ordinary partner in this band. An opposite d conflicts at the tag under the two binders, the h suffix has only one binder with bound head, and K and its suffix have different bodies. An opposite high ordinary binder starts its body with an application instead of a lambda. Exterior alignment excludes the remaining lower levels. In both tests compare actual projected syntax. The tags can have reducts but cannot have a common one.

Both orientations of the match exist at a high d or high ordinary pop. Neither fixes it. One goes earlier, the other later by strict order. For later uses, **on an ordinary pop of type t up to β** the opposite partner can only be ordinary or a d of that same type. This uses just the three components. The h binder, K and its suffix cannot be β-equal to Dₜ, and a d on the wrong side has the incompatible label. For a d as source the partner must be ordinary by the same exclusions. In all these cases the h bottom positions for a pop of height h+2 are ordinary frames. Here and below h as a number refers to the height at v.

## 4. The place the chosen occurrence must come from

At a cut p read a suspended U_g as F^max(p−g,0) S. Write R_p for this reading of the three ordinary components. A cost r means that these components reduce to a record of one type in at most r parallel rounds, independently in each component. At a decorated d the record is literal in its own source, of cost zero.

### A bound on the cost

Passing from a decorated ordinary pop to the ordinary reading with its source's Xₜ in place of S takes at most two rounds. Indeed in a raw, inlined component all guards have h=K. Each still marked recursive pair lies in a **whole** suspended call Dₜ Dₜ K, including possible aliases after inlining. This is true at installation. A setup makes just that child. An ordinary push takes a whole child, a pop saves that argument and a lookup or descent retrieves an ordinary closure. The administrative frames that could save partial setups are consumed before an ordinary position. The initial exterior layers up to p are already literal. Clear only the guards outside the suspended calls, also under binders.

Replacing all the Xᵤ readings there by S gives a join with at most c rounds each way by the installed comparison. We use the parallel diamond in the following form. If A normalizes to a record in r rounds, in the sense above, a reduct of A does so in at most r, allowing reducts of that record. Push the record path past the other path, one square at a time. For an ancestor add the length of the path to A. In particular across a join only the path from the new side need be added.

Thus for a match of ordinary pops at p we can go from the old R_p to the old augmented triple at cost increase ≤c+2, then across the component join at increase ≤c, and to the new R_p at increase ≤c. For a d as source omit the first increase. For a d as image use its literal record. If the next move starts at that d in the **other** source order its type changes to that source's own label. It still costs zero. For a decrease from p to q one can reduce R_q to R_p in ≤4(p−q) rounds, unfolding S just the extra number of times needed at each occurrence. This accounts also for earlier outstanding suspensions below the cut.

Take B=8c+4. For up to 2m moves in nonincreasing cuts in [0,mc), starting at the setup of v, the cost at every ordinary image is at most

    2m(3c+2) + 4mc ≤ 2Bm.                                             (3)

No machine time or stack size is charged. The same computation works for paths of setup pops carried along with the distinguished pop.

### Opening one actual occurrence

Let e be an ordinary pop of height h+2 before v in the same segment, with reading R_p of cost r at p≤i. Suppose n−i≥r. We claim the marked occurrence for w has to be in one of the **bottom h frames** of e. Assume it is in the operator or either of the other two operands, whose application we denote by P. The occurrence is U_g with g≤i, by §1. In this occurrence only replace the S in its reading by

    F^(n−max(g,p)) y

with y fresh. The occurrence now reads F^(n−g) y. Leave the entire rest of the configuration as read at p, including all other occurrences from the same environment allocation.

Here is why a cost bound on the separate components suffices. Mark only the installed pair Dₐ Dₐ of that S at generation zero. Its contraction produces one successor pair in d d from two copies of the right half. Allow reductions inside the label independently. Other steps preserve the marks on copies until erased, since whole pairs are closed and a half cannot reduce elsewhere. A parallel round cannot contract a successor created in that round. In r rounds all selected marked pairs have generation <r.

Use the [finite expansion argument](interval-arguments.md#4-reading-a-record-before-the-tail-is-filled) with budget n−max(g,p) at generation zero. At budget zero translate a pair by λh.y. At positive budget translate it by

    λh.G([F] (E h))

using the current left half's code, where E expands the right half paired with itself with one less budget. Each contraction at a marked pair has positive budget and is already performed in the translation. Changes inside labels copy to all used occurrences. Other steps commute with translation by substitution, using fresh names. A translated installed call clears to the required power on y. Hence the three components with the new reading still reduce to (2), allowing changes **inside labels only**. Indeed an endpoint of the old reduction can contain a marked pair only there, as there is no other redex. For the clearing step use the parallel diamond, or confluence, against the translated component paths. Further work under the two binder skeletons is still confined to the labels.

With normal labels these are full reductions to the original closed triple. In particular **P has a y-free reduct**. The same conclusion about head access holds with arbitrary labels. The only y's in the resulting two halves are inside labels, independent of the parameters of the halves. On applying them to each other and K, every label is an ignored first argument of a gate. This holds also for the distinct labels inherited in successor halves. No segment, even with allowed descents, can visit y. The gates complete and consume their arguments before any display or permanent descent. The rest of the stack was y-free.

On the other hand the marked calculation must reach the fresh head y. Follow the actual prefix to w from the inlined state of e. Every unchanged call agrees with the ordinary computation by the setup and guard simulation, and the changed occurrence agrees to the indicated depth. The first consultation of the new tail, possibly by a different copy of that occurrence, suffices. If there was none earlier, the designated copy reaches it. At a descent through a permanent push, if the marked filling first changes the rest of the infinite segment, that change already requires a head y there. Otherwise permanence persists, with the indicated saved occurrence for continuing. Binder and rigid-head descents are preserved up to any first consultation. This argument uses all copies after colouring and does not require the chosen copy to be the first.

Such access persists under the full component reduction of P. One can project each single initial contraction as in §3. A head y is rigid and cannot be a deleted lookup. The selected displayed or permanent argument survives in its position, even if its saved closure is reduced. In particular in the normal-label case one could just use confluence for a rigid answer in one segment. This contradicts the preceding paragraph and proves the claim. At e the carrier must be consumed before v. Hence the height drops below h. Notice the difference between normalizing **the three components** and merely recognizing a binder at the head of P.

### The last activation without spare levels

Take just the first earlier image of dᵢ at p with i≥p+c. It is ordinary. There is no intervening exterior visit, since such visits align, and no ordinary visit between setup and the activation it decorates. Here it is possible to open the designated U_g just to i, even for g close to i. Do this in the opposite **decorated** record before clearing any of its gates. It compares to the surviving dᵢ triple in ≤c rounds.

In the original comparison mark all initial pairs at the cut, counting generations from p. Single step number j can select only pairs of generation <j. This restriction on **selected** pairs persists on its component projection. In detail, copy a selection mark with each residual in inlining and substitution. A pair contracted by the machine on both sides makes a successor with no selection mark. At a deleted step the new successor in the long execution agrees with the one already in the short syntax, with the same generation. A selection inside a half changes only a label. Thus ordinary matched steps, deleted steps, saved closures and descents all preserve the bound on the contraction premises of the projected round. This is the single-step marking proof of [the interval comparison](interval-arguments.md#4-reading-a-record-before-the-tail-is-filled). It allows the calculation itself to enter arbitrarily high generations.

The marked full call in the designated occurrence starts at absolute level max(g,p). Expand just it and its copies with remaining budget i−max(g,p). Even a pair of budget zero is safe, since any selected pair descending from it would have absolute level ≥i≥p+c. The same component proof therefore applies with y at level i. Other marked occurrences need not be expanded. Running to v gives the same contradiction if the occurrence was in P. This proves conclusion 3 of §2.

## 5. Iterating one match at one cut

At cut p start at dᵢ, or at an ordinary triple of one type carried from a higher band. Keep a path of insertion edges ending there, initially the consecutive d's from level p up to i on our ancestry. All have the same type in a given source. We need the following precise iteration rule.

**Rule.** If each vertex of the path is an ordinary triple of the same type up to β, or all are d setups, and the path has at least 2kc edges, we can obtain k strictly earlier **ordinary** endpoints by at most 2k matches, provided the last vertex is initially high. At each chosen endpoint we retain a path of ordinary triples of one type, losing at most c edges per match. For an initial d path discard at least the first c vertices at the first move, counting just c against this budget.

To check this, choose the earlier orientation once, from the two choices at the high endpoint. Apply that same partial bijection repeatedly, identifying equal visit indices between source runs after each move. A further match exists by trimming the first c vertices of the currently retained path. The remaining vertices have rank at least c by the prefix just trimmed. The endpoint moves strictly earlier again by order, since the previous endpoint mapped to it. This gives an actual orbit in one segment. No exterior visit lies between any two successive positions of the endpoint. For the first move from the d path the remaining d's are all high.

The edges between the retained vertices match in the decorated runs. Their images can only be ordinary or d by §3, and cannot be mixed on the path. In fact an insertion edge from an ordinary binding starts at an ordinary lookup with only ordinary frames. An insertion from a d binding always goes to a d if it has a recipient. The only occurrences of d in its half are in d d h, and each lookup of either copy, including an alias lookup later, is under the frame of the new d argument. Thus a path of this kind stays entirely within one choice. In the ordinary case all records on it still have the same type by the component joins and removal of decorations. All the insertion edges remain after removal since their lookups and pending frames are ordinary. In the d case moving once more gives only ordinary images, by the incompatible tag in that direction. In particular of any two successive images at least one is ordinary. This proves the rule, including the case of a single remaining vertex. We never try to match an incoming supplier on the sole evidence of a matched recipient. It is the rank of **each specified vertex** that permits the move.

At a new lower cut we restart with the selected **ordinary** path. In the new augmented source it still has the same insertion edges, for the same reason that removal preserves them. Its records have the indicated type up to β, since all readings at a fixed class are equivalent. Only the endpoint needs to be high to choose an earlier orientation.

### The frames in a column

Keep the h bottom frames at the successive endpoints including any intermediate d's. Each position has the same height h+2 and the h frames are ordinary. Fix one slot. Across a move its frame either stays exactly the same or changes to a strictly earlier one. Indeed intervals at a slot are disjoint, and the new endpoint is strictly earlier. The correspondence is by one fixed partial injection on frame identities, given for example by paired pushes. If a frame is ever repeated it must have stayed in place and been fixed from the start. A fixed point of an injection has no second predecessor. If instead the initial frame has high pop, that pop moves to the lower band, so **all** these frames differ. For an exterior pop or no pop, all stay fixed.

In a column starting at an ordinary selected endpoint whose intervening visits up to v are at levels ≥p+c, the initial carrier has a high pop, by §1. It moves. No two selected ordinary endpoints in the column can use the same carrier. If they did, its slot would be fixed back to the starting endpoint, where the same frame would also carry the mark by §1. This contradicts movement. In a column starting at the setup of v the same conclusion holds, since none of the initial h frames is a carrier before v. These assertions use the mark test of §4 for each ordinary endpoint. A frame shared between different columns is a separate question.

## 6. Keeping track of several cuts

Take the L bands of J in descending order. At the first band with floor p start at dᵢ. Use the rule, keeping the starting point and k ordinary earlier positions, skipping any intermediate d positions among the images. For the next band with floor p−c do this from **each** kept position, again keeping the old position. If the starting point is still the original setup, use the d path starting at the new cut. All other starting points have ordinary paths. Continue down to the last band.

This costs at most 2kL≤2m moves along any route, so (3) supplies §4 at every ordinary endpoint. The starting d path has length at least i−mc≥3cm. The loss is at most 2mc, so there is ample rank for each rule application. At each stage the whole interval from each endpoint up to v is free of visits below the current cut, by successive exterior alignment. Its ordinary pop level is therefore at least the current floor, making it high for the next cut. Earlier high visits elsewhere in the segment do not matter.

Consider a slot at v with original pop at or above the upper end of J. Call it high for J. We claim that **at each such slot** the frames are pairwise distinct among all (k+1)^L final positions, including the original. For one column this is §5. Suppose the claim holds through one stage with floor p. All selected frames at the slot now have pop level ≥p. Indeed an image with an exterior pop would align and have the same exterior preimage. At q=p−c they therefore all move on the first step.

Here is the separation between columns. All parent positions lie between the earliest parent and v with no visit below p. For two distinct parent frames at the slot, consider their two sequences at q. These are strictly earlier moves on frame identities. They can use opposite orientations. Nevertheless on the union of the match and its inverse each frame has **at most one strictly later neighbor and at most one strictly earlier neighbor**. This follows from strict order of the partial bijection on pushes. If both an image and a preimage exist and neither is the frame itself, they are on opposite sides. Thus if the two sequences meet, one parent frame lies along the earlier moves from the other, by cancelling shared steps from the meeting backwards.

But the first move from the later frame has pop level in [q,p). It cannot be the earlier parent frame, whose pop level is ≥p. It would be a third interval at this slot strictly between the parent intervals. Its pop would lie strictly between the two parent positions, contrary to the absence of such a low visit. This proves separation, even if the pop of the later parent takes place **after v**. It proves the induction. The positions can be counted as an array with multiplicities when there is no high slot for J.

Finally, at any slot with original pop strictly below J or no pop, the frame stays in place throughout the array. It cannot carry the mark before v. Therefore each of the (k+1)^L−1 ordinary positions contributes a carrier either at a high slot for J or at a slot counted in D. In the first case this carrier is counted just once by the separation proof. In the second it is counted at most once in each column of the last step, by §5. There are (k+1)^(L−1) such columns. Thus

    (k+1)^L − 1  ≤  (N−D) + (k+1)^(L−1) D.

This proves (1), with the same argument if N and D count only the witnessed carriers. A carrier in one of the latter slots might be seen by every entry of a row. The proof deliberately pays for that possibility.

## 7. How much sharing is still possible?

Two tests prevent replacing (1) by an unrestricted product.

**Actual λ-terms.** Take F=λx.I and P=Dₜ Dₜ K for this F. Thus P reduces to I. At height two before P, the run

    P (P (… (P I) …)) y

has an arbitrarily long row of the indicated height-four setup pops. The next arguments, in slot 1, have distinct pushes. Yet the only source of the final head y is the **one original frame at slot 0**, still pending across the entire row. In the [test](../experiments/captured-arguments/forwarded_check.py) we also use an alias x of y in place of y and take (λb.K) x in place of each K in P. Thus the prefix has the very same environment field as the lower frame. Colouring the copies after inlining finds the correct one. The example has no genuine deep unrolling. It tests the local inference about a closed operator and disjoint upper frames.

**Ordered frames.** Here is an abstract example just for the order, pending intervals, slot motion, forward and inverse shifts, and carrier accounting in §§5–6. Number m bands from 0 at the highest to m−1 at the lowest, and take k possible moves at each. Use the positions

    (a₀,…,aₘ₋₁),          −k ≤ aᵢ ≤ k.

Visit larger vectors earlier, comparing from the **last** coordinate downwards. At the all-zero position put v. The band of a nonzero vector is the last index with a nonzero coordinate. Put v above all bands. Make one stack slot per band, slot for r above slot for r+1. At slot for r a frame lasts for the whole consecutive block with one suffix (aᵣ,…,aₘ₋₁). Push on entry and pop on exit in stack order. The band of both ends is the largest index of a nonzero digit in this suffix, or r if there is none. The blocks are nested.

For cut j, fix the positions with a nonzero coordinate after j. Else add one to coordinate j where possible. Use this same correspondence on the frame endpoints in slots r≤j, using their suffixes. Slots r>j are fixed. This is one increasing partial bijection with the inverse shift. Indeed one translates the consecutive equal subblocks with a given digit j, including all their inner endpoints, while the enclosing endpoints stay fixed. Every position or endpoint above the band has both shifts, each into the band. All exterior visits are fixed. Before v, designate the carrier at a position as its frame for the last nonzero coordinate. This digit is positive. The designated frame has the same status at all positions in its interval. It is consumed before v. The intervals are disjoint.

There are (k+1)^m−1 positions before v even using just nonnegative digits. Across the whole earlier calculation there are only **mk carriers**, one per positive last digit and its index. A slot with zero tail at v may account for an entire row in a lower band. In particular taking k proportional to m shows why an exponential carrier count does not follow from this part of the proof alone.

This model does **not** realize the projection by a bounded β-conversion. For example, at a lower cut it can delete an entire end block of unbounded length. A fixed β-conversion has bounded runs of deleted visits in its augmented source. It also does not supply the required d histories. The next test is whether the earlier and later displacements of long **carrier intervals**, with their real lookup histories, can be realized without this deletion. Even if deep activations were excluded altogether, [an erasure and equality problem](captured-arguments.md#6-consequences-and-limits) would remain for invisible differences.
