# A single link and two common fixed points

14 December 2026 · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7692726836) · [Lean](../formal/FrontierResearch/TwoImages/Main.lean) · [Checks](../reviews/A104.md)

## 1. The two maps

Take any two closed terms p ≠β q. There are closed injections F and G on the β-classes with

    im F ∩ im G = S(F) ∩ S(G) = {A,B},     A ≠β B.

Each separately has infinitely many fixed classes. Below all equalities between terms denote β unless syntax or reduction is specified. No normalization hypothesis is made.

Write ⟨x,y⟩ for λs.s x y, with s fresh. Use the [C021 list classifier](../research/claims/C021.md) starting at t = ⟨a,b⟩. Take both the enumerator and index advance to be I. The second address is λu.u (λx y.⟨y,x⟩). Thus every printed pair is ⟨a,b⟩ and ⟨b,a⟩ up to β. In fact the two weak head paths reach those **literal** pairs at every index, before entering either child. Let Jₜ(m) be the literal one-step output of this classifier applied to m. Define

    Zₜ(x,y) = ⟨Jₜ(⟨x,y⟩), Jₜ(⟨y,x⟩)⟩.

By [the least equivalence theorem](../formal/FrontierResearch/Links.lean#L252), two labels agree exactly when the inputs agree or both belong to {⟨a,b⟩,⟨b,a⟩}. In particular Zₜ(a,b) = Zₜ(b,a). This alone proves, for all x,y,

    Zₜ(a,x) = Zₜ(a,y)  ⇒  x = y,
    Zₜ(x,a) = Zₜ(y,a)  ⇒  x = y,
    Zₜ(a,x) = Zₜ(y,a)  ⇔  x = y = a  or  x = y = b.                     (1)

For example, project the first label in the third comparison. A direct match forces both arguments to be a. If both raw pairs are endpoints, the two varying arguments must be b. Conversely the direct match and transposition give equality in both coordinates. These calculations also hold if a = b. See [Kernel](../formal/FrontierResearch/TwoImages/Kernel.lean).

Now choose the actual pair by the following finite syntax.

    W = λw r.Z_{⟨w w p,w w q⟩}(w w p,w w r)
    X(r) = W W r,       A = X(p),       B = X(q),       t = ⟨A,B⟩
    F = λx.Zₜ(A,x),     G = λx.Zₜ(x,A).

The index occurs in the literal output as a term parameter. W uses substitution into that template. It never needs to compute a code for itself. Two head steps give X(r) →* Zₜ(A,X(r)). So F fixes every X(r), and (1) gives both G-fixed anchors. Any common image has the form F x = G y. By (1) it is one of the anchors. Any common fixed point is a common image.

## 2. Why A and B differ

It would be circular to infer separation from (1) and the fixed equations. We prove X(r) = X(s) implies r = s. [Separate](../formal/FrontierResearch/TwoImages/Separate.lean) minimizes the number of nodes of a common reduct over all r ≠β s. At a pending stop, the final argument is still a reduct of the tag. At an exposed stop the term is an abstraction. Two pending stops would equate the tags. So both paths can be taken from the literal exposed pairs to the **same** common reduct, by [head factorization](../formal/FrontierResearch/Shorten.lean).

Project to the first labels. Orient the comparison so r ≠β q, possible since r ≠β s. The first nontrivial join leaving ⟨A,X(r)⟩ in [the extracted path](../formal/FrontierResearch/Links.lean#L188) meets one of

    ⟨A,X(s)⟩,        an entry,        its opposite endpoint.

The joining term is strictly smaller than the common label reduct. The two raw inputs are syntactically different by the last arguments of the states. The starting input is an abstraction. Hence an endpoint joining it must have reached a binder, so its literal weak head path through ⟨A,B⟩ or ⟨B,A⟩ can be used with that same joining term. Projecting the differing coordinate now gives one of

    X(r) against X(s),       X(r) against B,       A against B.

Each has unequal tags and a strictly smaller common reduct. This contradicts minimality. This use of the first join is stronger than merely invoking the equivalence of §1.

In particular A ≠β B. Taking infinitely many distinct normal tags for r proves infinitude for F. For G use

    V = λv r.Zₜ(v v r,A),      Y(r) = V V r

with distinct normal tags avoiding p and q up to β. At most two indices of the normal sequence are forbidden. Minimize comparisons of Y(r) with Y(s) for unequal tags or with either anchor. After exposing pairs follow the first child of the first label's raw input. A direct comparison gives a smaller comparison with the other Y or with A. Either list endpoint gives a smaller comparison with A or B. This is [Mirror](../formal/FrontierResearch/TwoImages/Mirror.lean). The tags need not be effectively chosen from unknown p,q. The [closed existence statement](../formal/FrontierResearch/TwoImages/Main.lean#L111) uses the first two normal tags for p,q.

## 3. Following one recursive occurrence

This and the later sections give ordinary proofs. Write Z for the fixed Zₜ. Let T[x] be a finite expression with just x available free. Suppose that, starting at the root, we can take a nonempty path to x by repeating the following step.

* At a literal Church pair choose a coordinate that has form Jₜ(⟨L,R⟩). Go to L or R.

Other branches can be arbitrary λ-expressions in x. A path through Z expressions is a special case. Any closed H with H x = T[x] at a **free** x has infinitely many closed fixed classes.

Indeed take D = λd r.T[d d r] with fresh d,r and Yᵢ = D D eᵢ with the tags of the mirror proof. Then Yᵢ →* T[Yᵢ], and H fixes Yᵢ. Write T₀,…,Tₗ for the subexpressions along the chosen path, with T₀ = T and Tₗ = x.

Minimize the size of a common reduct over all comparisons of Tⱼ[Yᵢ] with Tⱼ[Yₖ] for i ≠ k, or with A or B. When j = l, the pending argument check forces exposure, so restart at j = 0 in the same common reduct. An anchor facing an already exposed pair must likewise have opened. At the chosen pair coordinate the raw inputs are syntactically different. For aligned paths this follows by following the remaining choices to the unequal tags. Against an anchor the chosen child on the right is A or B. On the left it is a literal pair or a leaf with a different last argument. Thus the first join argument applies. A direct match gives a smaller comparison at j+1 or against an anchor. Either printed endpoint gives a smaller comparison at j+1 against an anchor, whichever coordinate was chosen. Contradiction.

Consequently **every nonempty composition word in F,G has infinitely many fixed classes**, as does the identity. This also applies to the mixed expression ⟨π₁(F x),π₂(G x)⟩ after open β-reduction. It does not require linearity of x.

There is an exact count for a finite collection of words. If u,v in it fail to commute as strings, a common fixed point x satisfies uv x = vu x. Cancel the common prefix by injectivity. The distinct words have equal length, so the next two letters differ. By (1) both remaining inputs to these letters are anchors. Cancel the suffix on either side by injectivity since every letter fixes both anchors. Thus x is an anchor, and both are always common fixed points.

Otherwise all words commute. Ignore empty words, which impose no conditions. If none remain, every class is a solution. Otherwise choose one remaining word w and a shortest nonempty string r commuting with w. Every string s commuting with w is a prefix of a sufficiently high power of w, by comparing s wⁿ with wⁿ s. Thus r is a prefix of every nonempty such s. Cancelling it leaves another string commuting with w. Induction proves all the words are powers of r. All fixed points of r are common solutions, so the count is infinite.

## 4. A deterministic system

The same descent works for a finite tuple of equations xᵢ = Tᵢ over variables, arbitrary closed constants, Z, and the Church pair exchange L = λu.u (λx y.⟨y,x⟩). The grammar is exactly T ::= xᵢ | c | Z(T,T) | L(T) with c closed. The system has exactly one solution class if the dependency graph is acyclic and countably infinitely many otherwise. A solution class means a tuple up to componentwise β. It encodes one fixed class of the corresponding tuple map by [the projection argument](../research/approaches/A010.md). In particular we do not assume that arbitrary inputs are tuples.

Flatten inner expressions into fresh rows, preserving solutions by unique extension. Acyclic rows can be evaluated in reverse dependency order, including the empty tuple. If some cycle consists only of forwarding a variable and applying L, assign the same symmetric pair ⟨r,r⟩ to that cycle. Solve all other rows by the ordinary tuple fixed point theorem with those parameters held fixed. Varying r separates the assignments.

In the remaining cyclic case eliminate all chains of forwarding rows and exchanges. Each chain leads to a constant or a Z row. Fold the former into constants. On the latter two exchanges cancel because every Z output is a pair. A cycle of Z rows remains. Every child of a row is now a constant, another row or its exchanged value. For each row introduce a second signed row with the two children in the opposite order, keeping their assigned signs. Since L Z(x,y) = Z(y,x), solutions of the doubled system correspond exactly to solutions of the original one.

Number the doubled rows 1,…,m, write sⱼ for the jth Church selector of arity m, and Pⱼ for a row's literal Z expression. Put

    D = λd j r.j (λu.P₁[(d d sₐ u)ₐ]) … (λu.Pₘ[(d d sₐ u)ₐ]) r,
    Yⱼᵢ = D D sⱼ eᵢ.

Every weak head stop before the outer Z pair retains the same last tag. Each column i solves the equations. Fix a cycle in the reduced graph and at each row choose the child going to the next row, switching its position on the reversed copy. Minimize comparisons on those signed rows, either between different tag columns at the same signed row or against an anchor. The first-label descent now follows the chosen child to another signed row of the cycle, or compares that child with A or B. In the direct case literal coincidence of the raw pairs is excluded by their chosen children's last tags. The resulting strictly smaller comparison is impossible. Thus even the positive copies on that cycle distinguish the columns. No restrictions on normal forms of the constants are involved.

## 5. Why visits to both images cannot suffice

For a closed H define D∞ = ⋂ₙ im Hⁿ on closed β-classes, including n = 0. Every position on a complete orbit belongs to D∞. The reverse implication for individual positions is not needed. We use the following strengthening of [C015](../research/claims/C015.md) and [A014](../research/approaches/A014.md#a-classifier-must-miss-whole-orbits).

**Proposition.** Given finitely many computably enumerable β-closed tests P₁,…,Pₘ, either some Pᵣ contains D∞ or one complete H-orbit misses their union at every integer time. In particular a single such test meets every complete orbit iff it contains D∞.

Suppose each Pᵣ misses some vᵣ in D∞. Fix these finitely many representatives. Use the [A019 totalizer and recursion theorem](../research/approaches/A019.md#a-general-waiting-argument) to construct closed xⱼ with programs referring to the actual finite syntax of the xᵢ. At stage j inspect finite certificates for

    Hᵏ xᵢ ∈ Pᵣ,       i ≤ j,   k ≥ 0,   1 ≤ r ≤ m.

For example inspect all tuples and certificates with code ≤ j. All tests are scheduled eventually. With no success return syntax for H xⱼ₊₁. On a success choose one certificate, search for any closed u with Hʲ⁻ⁱ⁺ᵏ u = vᵣ and return u. This positive search terminates by the choice of vᵣ. No algorithm deciding membership in D∞ or choosing a coherent backward orbit through vᵣ is required. The ordinary return refers to a term whose syntax is available without running its program.

At the first success the earlier returns give Hᵏ xᵢ = Hʲ⁻ⁱ⁺ᵏ u = vᵣ, impossible by β-closure. Hence xⱼ = H xⱼ₊₁ always. All positions on this orbit occur among the tests Hᵏ xᵢ. None is in the union. This proves the proposition, including the empty family.

Take **any** two computably enumerable β-closed sets with finite intersection containing two different H-fixed classes A and B. By C015, D∞ contains infinitely many classes, so one set misses some member. The proposition gives an entire complete orbit avoiding that set. In fact there are infinitely many in distinct components. Add each previous orbit's component to the finite test family. Such a component is enumerable by searching for a meeting with its start and misses A since A is fixed and belongs to the avoided set. Repeat. If both original sets miss members of D∞, the same proof avoids their union.

In particular no H fixing A,B can make every complete orbit visit both images in §1, even at unrelated and unbounded times. Both images are enumerable by listing closed inputs and conversion proofs. The proposition does not say these avoiding orbits reach any fixed point.

## 6. What remains

For p = I and q = λx.x x, even an unrelated operator fixing these particular A,B has infinitely many fixed classes by [C006](../research/claims/C006.md). The W template, both labels and the two seeds use every binder. A contraction in this fragment preserves that property because every occurrence of the bound variable is replaced and at least one copy of the argument remains. Thus K cannot occur in any reduct of either anchor. Arbitrary p,q need not have this property.

The first two sections are kernel-checked. The other sections give obstructions, with no existence assertion for a single map. Can a single map preserving both anchors for some other p,q have only finitely many fixed classes, while letting complete orbits miss at least one image? The [general problem](../research/problem.md) remains open.
