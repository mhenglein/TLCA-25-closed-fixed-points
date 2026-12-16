# Commuting equations and exact common counts

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7754868912) · [Right multiples](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7755145515) · [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7755257023) · [Counts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7755333572) · [Review](../reviews/commuting-count.md)

[A104](two-images.md) gives two closed injections with exactly two common fixed classes, using a binary operation Z and two anchors A,B. Can more rows, duplication and exchange make such maps commute? This would put the two points in the fixed set of a composition, though one would still need to exclude answers to the composition alone.

* In the A104 grammar, **any commuting family on a finite tuple has one or infinitely many common fixed tuples**. This remains true if any two words have common right multiples. Arbitrary closed constants are allowed.
* With only A,B as constants there is an **exact algorithm** for arbitrary finite systems of equalities in the grammar. Every nonnegative integer occurs as the common count for two tuple maps. If every map uses every input, every positive finite common count is a **power of two**. This includes injective maps.
* A single closed map on a finite tuple whose two coprime positive powers are expressible in the grammar has one or infinitely many fixed tuples. The map itself need not be given by such expressions.

These are ordinary results for the full closed β-quotient, without normalization assumptions. The [unrestricted unary count](../research/problem.md) is open. No method is known here to represent powers of every candidate by this grammar.

## 1. Terms and the one exceptional pair

Use the literal [A104 construction](two-images.md#1-the-two-maps) with two distinct closed normal labels. Church pairs are ⟨x,y⟩ = λs.s x y. Write L u = u (λx y.⟨y,x⟩). The allowed expressions are

    variable,    closed constant,    Z(expression, expression),    L(expression).

A tuple map has one row expression per coordinate. Arguments of Z are unrestricted. Its values are Church pairs and

    L Z(x,y) = Z(y,x),      Z(A,A) = A,       Z(A,B) = Z(B,A) = B,      A ≠ B.

Equality of Z values implies equality of the ordered inputs except for the displayed transposition. Indeed its fields are the [literal classifier](../research/claims/C021.md) at ⟨x,y⟩ and ⟨y,x⟩ with just the transposition as link. The [separation proof](two-images.md#2-why-a-and-b-differ) is needed for A ≠ B. It does not follow just from the equations. Both anchors are L-fixed. We never assume L² u = u on arbitrary closed inputs.

We use [A104 §4](two-images.md#4-a-deterministic-system) for a finite graph with one defining expression per unknown. Such a system with a dependency cycle has infinitely many solutions. In particular the labeled recursion in that proof separates solutions on each cycle of Z nodes and avoids both anchors there. The implementation of Z matters for this assertion.

## 2. Common right multiples

Take any family of these maps on the same finite tuple, allowing all closed constants. A word is a composition of members, including the identity. In pq apply q first. Assume

    For any words p,q there are words r,s with pr = qs on all closed tuples.       (1)

Then the common count is one if some word is constant and countably infinite otherwise. The test for a finite generating family satisfying (1) is finite. Compose the Boolean matrices of variable occurrences until no new matrix appears. Test for a zero matrix. For commuting generators it suffices to test whether the product of all generators has an acyclic dependency graph. Indeed a power of the product will then be constant, and conversely any constant word is a factor of some such power. A constant word c gives a common fixed tuple even without commutation, since c and wc are both constant and (1) equates their values for each w. Uniqueness follows by applying c.

**Equality of finite expressions.** Fold subtrees with no variables to closed constants, comparing constants by β. Push L through every Z by interchanging the children. Variable leaves are now Lᵏ xᵢ for k ≥ 0. This form is forced by the action on closed inputs. To compare finitely many expressions, substitute xᵢ = Ω tᵢ with Ω = (λx.x x)(λx.x x) and distinct normal labels, taking a new disjoint list of labels at each trial. Variable leaves are distinguished by label and application length, since they only add copies of the same normal exchange argument to the rigid spine. They cannot meet a Z-rooted pair. Each subtree still involving a variable takes any prescribed value at only finitely many trials, by induction using the finite fibers of Z on ordered pairs. Avoid coincidences with all the ground constants and both anchors at every such subtree. At a Z comparison the transposition is impossible because one child varies and avoids both anchors. Descending gives equality of the forms. This also proves that a word is constant precisely at the zero occurrence matrix.

**Stable rows.** For a word h let R be the set of output rows with a variable and D the subset with just an exchanged or plain variable at the root. Choose h minimizing |R| and then |D|. For each word u the rows of hu have the same two sets and the same constants off R. Indeed ground values persist, and a live Z-root cannot turn into a variable leaf.

For every w the same holds for wh. Any expression receiving hu in place of h sees the same ground values, the same rows carrying variables and the same root types at those rows. Thus wh and whu have identical R,D and constants off R of their own. Compare wh and h at a common right multiple to identify these data. In particular after fixing the coordinates outside R at their ground values, w preserves them. A row in D must forward another coordinate of D, with possible exchanges. Every row in R outside D still uses a variable in R.

**Unfolding.** Suppose R is nonempty. Put the same formal symbol * at all D coordinates with L * = *. On the remaining coordinates E = R ∖ D work with finite or infinite ordered trees. The leaves are * or ground β-classes. Every internal vertex is Z and has at least one child other than a ground leaf. The E entries themselves are not ground leaves. Normalize ground-only expressions as above and exchange the children at a Z-root for L. These are formal trees. No equality of infinite trees will be used as a β-equality.

All words act on these tuples by substitution. Indeed the stable rows ensure that any subtree still containing an R variable will stay nonground, and that ground-only parts evaluate independently of the E entries. Agreement of trees through depth n is preserved by each word, including at an exchange. Use depth zero for the empty test. The word h puts a Z above every E row, so hⁿ determines the first n levels independently of the input. This gives a unique fixed tree tuple T for h by unfolding, including when E is empty. It has finitely many distinct subtrees, since one can repeatedly expand the finitely many row templates and their root exchanges.

Every w fixes T. For each n compare w hⁿ and hⁿ at a common right multiple. Their extensions are equal on closed tuples, hence have identical normalized forms by the finite test. Apply them to T in the tree interpretation. The first result agrees through depth n with w T and the second with T. Thus all finite prefixes agree.

**Returning to β.** Assign * any symmetric Church pair ⟨t,t⟩. Introduce one unknown per distinct Z subtree of T and a row defining it by Z of its two children. Use the same unknown for identical subtrees, even when reached in different coordinates. Realizations respect the root exchange whenever a swapped subtree also occurs, by the two equations with swapped children. More explicitly, a word evaluated at the resulting coordinates gives the realization of its tree at T. For intermediate expressions one can include both orientations of each subtree. Where a swapped vertex is new give it the exchanged value. Other new Z expressions are evaluated on their realized children. Agreement with an existing vertex follows from that vertex's defining equation. Ground parts and * use their assigned values. Hence every original word fixes the realized tuple.

If D is nonempty, varying t gives infinitely many tuples, since the finite defining system has a solution at every t by ordinary simultaneous recursion. Otherwise every Z subtree has a nonground child and E is nonempty. The finite system has a cycle, so A104 gives infinitely many solutions. Different auxiliary solutions give different coordinate tuples. In detail, each subtree is the evaluation of part of an h template at T, or its root exchange, or a coordinate tree. Cutting at a variable leaf of a template restarts at a coordinate, possibly exchanged. The preceding evaluation argument therefore determines every auxiliary value from the coordinates. This finishes the proof.

### How far one word goes

For p(x,y) = (y,y) and q(x,y) = (A,x), every word fixes (A,A) and q² is constant there. Thus (1) holds. But pq = (x,x) and qp = (A,y) both have cycles and infinitely many fixed tuples. For a nonconstant example put f(x) = Z(A,x) and take the two rows (f(x),f(x)) and (f(y),f(y)) as maps on pairs. The maps differ and do not commute. Appending one common letter on the right of any two words of equal length makes the results equal. Extend shorter words first to get (1).

For an arbitrary closed G, if Gᵃ,Gᵇ have these row expressions on all closed inputs, with a,b positive and coprime, their common fixed points are exactly the fixed points of G. Subtract the smaller return time repeatedly. For tuple presentations the equations are required on the whole tuple domain. Encoding a tuple map f by a single term z ↦ ⟨fᵢ(π₁ z,…,πₙ z)⟩ᵢ preserves the fixed count because every fixed point is an output tuple. For a **family** of such encodings it preserves the common count, with the same encoding throughout. There is no assertion that a tuple family reduces to one equation.

## 3. Exact counts with two constants

Now restrict constants to A,B and drop (1). Allow any finite list of equalities between expressions and any finite list of unknowns, including those absent from the equalities. The following algorithm computes the number of closed solution tuples. If finite, every value in every solution is given by a finite Z tree on A,B.

Make a vertex for each unknown, each anchor and each intermediate expression. Record equalities, directed edges u → v for L u = v and definitions w = Z(u,v). The intermediate values are uniquely determined by the original inputs. Enumerate colors of the vertices in {0,1,2}, meaning A,B,neither. Require the two anchor colors and

    color(Z(u,v)) = min(2, color(u) + color(v)).

This is exact by §1. An L edge out of color 0 or 1 must preserve that color. In particular, a left side of color 2 may have an L edge to an anchor. The [first proposed algorithm](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7755234187) imposed a common L-period. The maps (x,y) ↦ (x,L x) and (x,y) ↦ (x,A) refute this step. It would force x = A. The actual count is infinite by (2) below.

For each coloring, merge all equalities and identify all vertices of each anchor color. Discard Z definitions with anchor output since their value is already forced by the colors. Repeat the following to closure, rejecting conflicting colors.

1. Equal sources on L edges give equal targets. Identical ordered children give equal Z outputs.
2. Equal Z outputs of color 2 give equal corresponding children.
3. For a color 2 definition w = Z(u,v) and an edge w → r add r = Z(v,u), requiring color 2 at r.

No new vertices are created. All these rules are necessary by §1. In the resulting quotient every color 2 vertex has at most one ordered child pair. Every L edge from a defined vertex is now enforced by the definitions.

If all color 2 vertices have definitions and their graph is acyclic, evaluate from the leaves. This gives one solution, including the case of no such vertices. Otherwise the coloring gives countably many solutions. Here is the existence and separation argument for this latter assertion.

For each undefined color 2 vertex u with outgoing edge to v, use the additional defining row

    u = Q(t,v) = λz.z t v K,         K = λx y.x.                           (2)

Use v = I if there is no edge. Assign one arbitrary closed label t to all these rows. We have L Q(t,v) = v, while Q(t,v) (λa b c.a) = t. No such output is a pair, since its bound head has three arguments. Thus every added row has the right color, without any assumption on v or t.

Use simultaneous recursion for the color 2 vertices with these extra rows. Specifically, for m rows Tⱼ and selectors sⱼ, take

    D = λd j r.j (λu.T₁[(d d sₐ u)ₐ]) … (λu.Tₘ[(d d sₐ u)ₐ]) r,
    Yⱼᵢ = D D sⱼ eᵢ.

Insert the row expressions literally, with t a fixed parameter and eᵢ distinct closed normal tags avoiding the two initial anchor labels of A104. Use the literal Z of that construction. Each column satisfies the rows by head reduction.

On every directed cycle consisting solely of Z rows, every vertex avoids the two anchors and distinguishes different columns. The [A104 descent](two-images.md#4-a-deterministic-system) applies unchanged. Choose a child leading to the next vertex of the cycle at each row. Before exposure the calls still end in their respective normal tags. With unequal tags, expose the pair and use the first label. A direct match on the chosen child gives a strictly smaller comparison at the next vertex. A first encounter with a list endpoint, or a comparison against an exposed anchor, gives a smaller comparison there with A or B. The last tags distinguish the raw inputs and exclude the pending stops. Minimizing join size rules out all these comparisons. No other child and no row off the chosen cycle is constrained by this descent.

All remaining colors are now correct by the displayed color formula, following the acyclic dependencies after the cycles and (2) have been assigned. Every L edge holds, including a self-edge on a Z vertex. Either (2) recovers the freely varying label, or there is a pure Z cycle giving the separated columns. Thus the assignments differ on original unknowns, by uniqueness of intermediate values. Different consistent colorings also give disjoint solutions for that reason. Sum the counts, taking infinity if any summand is infinite. This proves the algorithm and the assertion about finite answers.

## 4. Which finite answers occur?

### No restriction on the use of inputs

Two tuple maps can have exactly n+1 common fixed tuples for every n ≥ 0. Use n data coordinates and a final coordinate v. In the first map apply x ↦ Z(A,x) to every coordinate. In the second apply x ↦ Z(x,A) to each datum, and put in the final position the left fold of Z over the data starting at A, ignoring v.

The data must be anchors by §1 and every anchor assignment passes those rows. In a finite ground tree reduce Z(A,A) to A and Z(A,B), Z(B,A) to B from the bottom up. The resulting representation is unique. Comparing with a lone anchor uses its displayed equation in §1, and two surviving Z-roots compare by their ordered children. Consequently the fold is an anchor precisely when it contains at most one B. Indeed the number of B leaves is preserved, and a finite tree with at most one B reduces to an anchor. A surviving nonanchor tree cannot equal the result of adjoining A at a new root. Thus the final test is exactly the required bound. The all-A tuple and each placement of one B give n+1 different answers. Two different constant maps give zero.

### When every input is used

Suppose each member h of a nonempty finite family uses every variable somewhere in its rows. This is necessary for each map to be injective. Then every nonzero finite common count is 2ᵈ for some d no larger than the arity. Every such power occurs, using the two A104 maps independently on d coordinates and pinning each remaining coordinate with the rows Z(A,x) and Z(x,x). Their agreement forces x = A by §1, and both fix A. All these coordinatewise maps are injections.

In fact the following condition suffices. Give every row i of every map h a positive rational weight c(h,i). For each variable j require

    Σ_{h,i} c(h,i) occⱼ(hᵢ) ≥ Σ_h c(h,j),                                   (3)

where occ counts occurrences. Unit weights work when each map uses each variable.

Take a solution under the nonzero finite hypothesis. By §3 its values have finite ground representations. Let bᵢ be the number of B leaves at coordinate i. L preserves this number and Z adds it. Multiply the resulting row equations by c(h,i) and sum. By (3) all explicit B constants are excluded and (3) is tight at every positive bⱼ.

Let S be the positive coordinates. Every row ending in S receives at least one occurrence from S and no row outside S receives one. Sum the tight equalities over S. Positivity of the row weights shows that **each** row ending in S receives exactly one such occurrence. Draw the edge from that input to the output, giving it the row weight. At each vertex the incoming and outgoing totals agree. Each edge belongs to a directed cycle, since the set reachable from its target has no outgoing edge and hence no incoming edge either.

The value of b is constant along each such edge. If it is greater than one, passing through even one Z with the other input of weight zero strictly increases the height of the reduced ground tree. Exchanges preserve height. This is impossible around a cycle. Hence all rows on these larger values are just forwarding and exchanges. Replacing all such values together by an arbitrary symmetric pair preserves every equation, giving infinitely many solutions. Thus only A and B occur.

In the graph of **all** occurrences from input to output, S is therefore a union of strongly connected components with no outgoing edges. Each component that ever occurs as positive can occur by itself. Indeed the positive edges in a solution all lie on cycles and so never pass between these components. Turning off other components leaves the chosen component unchanged and all-A rows work elsewhere. Similarly any union of components that can occur works, since no such component sends an edge to another. This gives independent binary choices and the count asserted.

## 5. Remaining gap

The commuting result needs the behavior of a surviving variable in a constructor and the cyclic separation of A104. Merely enumerating the equations that make two maps commute does not supply either fact. In the [list test](commuting-equations.md#5-boundary-for-the-original-problem), a hypothetical common fixed X can itself supply the square at X that reconciles the two orders. Even stopping on a proof leaves the possibility that this square was printed earlier. The two-map construction of §4 cannot be made commuting by any number of extra A104 rows while keeping its nontrivial finite common count. The next test is whether a **single** positive power in this grammar already controls the original operator. Unlike coprime powers, one power alone only counts a set that may contain proper cycles.
