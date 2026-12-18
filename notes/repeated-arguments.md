# Finite tables do not give a choice through two fixed points

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829692809) · [Failed lift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829718002) · [Table](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831896898) · [Countably many names](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831950890) · [Pointwise bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832101795) · [Fibres](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832200121) · [Review and checks](../reviews/repeated-arguments.md)

Take two prescribed fixed values. Even if one actual reduct of each differs from the other at **just one inert argument**, one cannot infer the existence of *any* closed program varying between them and giving fixed points at every closed input. This remains so when all finite tables, with any number of independent operands, are available at once.

For one class of examples we can say where **every** proposed choice must fail. The answer at a single closed zero, if it differs from a prescribed hit, may have only boundedly many predecessors. This also works for programs that use their argument under binders, as a function, or in a divergent subterm. In a variant with fewer tables an entire equivalence class after identifying two inert arguments contains **exactly two** original complete histories. The examples have infinitely many other fixed points. All full constructions here are ordinary arguments in pure β.

## 1. Why interpolation matters

Use [Retaining patterns §7](retained-arguments.md#7-why-the-holes-are-independent). For a closed F put

    K = λx y.x,       K′ = λx y.y,       I = λx.x,       Δ(s) = λv.s v v,
    B X = λs.s (F(X K)) (F(X K′)),       T(c) = λs.c Δ(s).

Then B(T(c)) = T(λu.u (F(c I))) with c free. A positive power Bⁿ at a free input belonging to T would give Fⁿ x = Fⁿ y at independent free inputs. Indeed put the pair of x,y into that power and project, using Δ(K) = Δ(K′) = I. The fixed classes of B are exactly the pairs of fixed classes of F. Thus the conclusion of the linear pattern theorem for just this repeated hole, even weakened to infinitude, would settle [TLCA 25](../research/problem.md).

The direct attempt to preserve this equality during lifting fails already with the hidden operand guarded by Ω. Put

    Ω = (λx.x x)(λx.x x),    bₛ = λk.Ω(k s),    P(Z) = λs.Z Δ(s) bₛ.

If P(Z) is a pair λs.s U V at closed Z, then U = V. Follow the exposed state head on applying to a fresh s. To reach that head the run must use Δ(s). Demanding a state from the other operand would leave a zero head. More explicitly replace Δ(s) by a fresh d and bₛ by a fresh e. Before either is used on the head spine the same computation runs. Its first such use must be d with exactly one argument to give s with two operands. Both copies of that argument stay equal up to reduction.

There cannot even be an open lifting equation B(P(Z)) = P(L(Z)) for an expression L in the free Z whenever F x needs x, meaning that no reduct loses x. The right side is a closed pair on closing Z because of the left side. The same argument works directly at free Z, whose neutral head cannot supply s. This would give

    F(Z I b_K) = F(Z I b_K′).

In a join each neutral input can only be copied, erased, advanced inside its fields or given more arguments. At least one Z survives by need of x, by replay with x in place of the entire neutral. Comparing its second argument identifies b_K and b_K′, impossible by confluence. This refutes the proposed lift, not the conclusion sought from a better lift.

One may hope instead to find *another* program taking two different fixed values among the prescribed solutions. Any closed program nonconstant in β whose range consists of fixed points would suffice for infinitude. In fact it would give a computable sequence of pairwise inequivalent fixed points by §6. The issue is getting the full range condition from finite agreements. We now test precisely that step.

## 2. The operator and its statements

Write F[x] for an inlined unary template and F for its abstraction. A zero has no abstraction reduct. Let b(j)=Ω j̄ for normal Church numerals j̄. We use separate normal Scott numerals in the printer. A **complete history** at y is a sequence of closed classes y=y₀,y₁,… with F[yᵢ₊₁]=yᵢ. For an injection its existence is equivalent to membership in every positive power image. In particular all periodic values have complete histories. All images and histories below are in β unless specified otherwise.

Fix a computably enumerable (c.e.) equivalence E on the natural numbers. There is a closed β-injection F with fixed points p and Xᵢ, i≥0, such that

    Xᵢ ≠ p,                   Xᵢ = Xⱼ  iff  i E j.

Call the Xᵢ the names and call their union with p the listed set. There are closed injections into **unlisted** cycles of every given least period, including period one. At the same time every periodic class with a sufficiently cheap forward comparison is p, as specified in §3.

* Give a finite positive number of bit positions, at each a choice of two distinct b(j), and give each bit vector any listed value. One can arrange that for **every** such table there is a simultaneous pattern of reducts of the specified literal answers. There is just one hole per bit, occurring once. Every vector gives its answer's reduct on inserting its b(j)'s. Repeated values, constants and different choices at different positions are allowed. One closed program with an extra number can also give all partial computable tables on a single b(j), as in §4.
* For that same operator take an arbitrary closed program Y with Y(t)=Xᵢ at any closed t. Write h=d(Xᵢ,Y(t)), the least number of parallel rounds on the left to a join, charging nothing on the right. There is a fixed L>0 from the program. If c is **any one closed zero** different from Ω and every b(j), then for any n≥0

      Y(c) ∈ im Fⁿ   and   nL > h     imply     Y(c)=Xᵢ.                  (1)

  In particular a program with its whole range among complete histories and containing even one Xᵢ must be constant on closed inputs. There is no such interpolation between p and Xᵢ, nor between two distinct names. Section 6 gives simultaneous families of escapes.
* When using just a specified c.e. selection of leaf instructions, one can also control the effect of adding equations between closed zeros. Section 7 gives the exact intersection with the complete histories at any component avoiding p. For example a single such equation can put exactly two names together there. In the all-tables version that equation can instead identify **every** name with p. The finite-fibre example uses a different schedule.

The pointwise assertion requires the indicated restrictions on c and the leaf syntax. Section 8 gives a different argument allowing arbitrary leaf data, under a condition on E.

## 3. Installing countably many colours

### Instructions

Use the [normal list C of A123](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/finite-without-return.md#2-normal-generators), denoted by J here. Ordered Church pairs ⟨u,v⟩=λs.s u v nest to the right. Use the checked-before-use dispatcher of [Closed images §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/closed-images.md#3-checking-the-normal-program-before-use). Set

    F[x] = J(⟨0,x⟩),   Xᵢ = J(⟨1,i⟩),   p = J(⟨2,I⟩).

Each level k≥0 has a first and a second printed packet, called a link. Use the following list. The inequalities on the action addresses are specified below.

1. Pair ⟨1,i⟩ with ⟨1,j⟩ for i E j, and pair ⟨1,i⟩ with ⟨0,Xᵢ⟩ for every i. Call the latter links actions.
2. Pair ⟨2,I⟩ with ⟨0,p⟩ and with each ⟨0,S⟩ of the rate releases below.
3. Give each table a separate normal key m. For each assigned tuple d of b(j)'s give the link

       ⟨1,i⟩   or   ⟨2,I⟩       to       ⟨3,m,d⟩,

   with the specified answer first. The tuple for a single position is the entry itself. At a repeated key the arity is fixed and no two identical tuples specify conflicting answers. For general leaves it suffices that β-equal data at one key give the same E-class or both give p.
4. Filler at unused levels is ⟨4,I⟩ on both sides.

Every set of links is given by finite certificates, using a fair address stream and filler. In particular the program at one address never waits to see whether two indices will become E-related. The finite syntax of both generators, the inspection tests and the quoted operators are obtained before executing the list by the [literal self-reference and padding construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/fixed-endpoint.md#literal-dispatch-and-sparse-addresses). It uses syntax of the two guarded programs formed from the enumerator index. All runtime tests are on finite syntax. There is no operation quoting an input of F.

### The rate releases

Use [Moving phase §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#3-protecting-all-the-cycles-by-a-rate-test) with any integer B≥3. For every closed q and finite testimony

    d(q,Fⁿ[q]) ≤ i < nB,       n≥1,

use a literal evaluator call D_q reducing to q in b_q rounds. Choose l≥1 such that r=ln≥2 and b_q+li<rB. Print S=Fʳ⁻¹[D_q] as the released field. There is a uniform bound b≥1 on the additional cost to obtain the specified tag-0 packet **after its first weak-head binder**. For these releases generate a stack by iteration of the one decoded F template on the untouched D_q. A path on a free argument to literal F[x] works at all layers simultaneously by parallel substitution, without decoding D_q. This is why the assumption is not a uniform cost for q.

For the infinitely many action packets **first** build the index i as a literal Scott numeral by a zero and successor accumulator. Use a single decoder expression with that numeral as a parameter, with an open path to J(⟨1,x⟩) at a free x. For example decode the one closed operator λx.J(⟨1,x⟩) and apply it to x. The accumulator passes the numeral unchanged into this continuation before the last ignored raw tag is consumed. Its successor is the normal λz s.s v on accumulator v, with the zero case λz s.z. Hence the weak-head run makes literal numerals, with no hidden reductions inside them. Open substitution bounds the post-binder cost uniformly in i. Include this bound and that of the fixed anchor in b. No such bound for other packet tags is needed. Choose all action addresses k with

    k+2−b > B.                                                         (2)

Only these need be sparse. The bounds come from fixed finite open paths, independently of which levels will carry valid entries. The inspection suite and the guarded program can be computed from the finite dispatcher text before any such tests run.

Every link equates the two J outputs. Thus all the listed terms are fixed. Each certified q is periodic in β. Since F[S]=p and Fʳ[q]=q, it follows that q=S=p in β. Conversely p has a representative of cost at most one to a single layer. Use V V where V=λv.F[v v] and apply its own release. For example D D t with D=λd t.F[d d t] is also released for every closed t.

The [list kernel](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/passive-recursion.md#1-a-classifier-that-contracts-in-every-theory) says J identifies exactly connected packet classes, taking the links as undirected edges. To see injectivity of F, tag 1 data links only join equal E-colours and their corresponding tag-0 action arguments already agree in β by the data links. Every tag-0 neighbour of the tag-2 vertex already has field p in β. A table leaf cannot connect incompatible vertices, by the data requirement and projections. Tags are distinct. Thus barriers between tag-0 vertices cannot be crossed except at equal arguments. More formally, between two successive visits to tag 0 a path uses either only the tag-2 cluster with its leaves, or one E-class and its leaves. This proves injectivity even before proving separation. The listed set is now preserved and reflected by F.

### Separation with infinitely many names

For clarity, a list layer has a free local a below its outer binder. In a finished forest each node at level k has a wrapper a M. A front expansion at that node installs the first printed packet at k and carries its old wrapper once into a new first child at k+1. A back expansion adds a last child with the second print at k. Thus in two readings of the same finished shape the **number of added packets per level** is the same, counting multiplicities. The two directions at a node need not be the same. For a join with a price bound, use the [ordered projection for unfinished endpoints](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions) and the [prefix comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/fixed-endpoint.md#3-charging-a-match-between-different-colours) before completing anything.

Colour both ends of every instruction by its E-class or by the default *, using * also for filler. This assigns colours to **origins**. We have not assumed the desired conclusion about equality of their outputs. In comparing Xᵢ on the left with Xⱼ of different E-class, p, or literal F[w] on the right, give the old packet on the right the j colour in the first case and * otherwise, regardless of w. There is one extra i-coloured token on the left. At least one of those tokens meets a different colour. A crossing at tag 1, 2, 3 or 4 is impossible. In particular the normal key and the data promise rule out a crossing at tag 3. Thus on the left there is an action at some k printing a field Xᵤ, u E i. On the right the field is either w at an old packet, or a different colour's action name, p or S at a print.

With original left price a the new comparison has price at most

    a − (k+2) + b,                                                     (3)

using zero instead of b against an old packet. In the printed case the raw origins must differ. The unchanged final index and side tags prevent a pre-binder meeting after index normalization. Right normalization may cost one on the left. The left prefix to the dispatcher takes k+3 rounds, then at the first binder exact head factorization and the parallel rectangle allow the advance to the specified fields. On the right pay at most b more. The fields project because the head is rigid. These are the charges of [Moving phase §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#2-which-collisions-are-possible). The new calculation above supplies their uniformity over the infinite palette.

Minimize a over comparisons of Xᵢ, allowing all i, with a different-colour Xⱼ, p or a release spelling S. The first two opponents give a strictly cheaper such comparison by (2)–(3). At S strip up to r−1 literal layers with those same inequalities. A print yields a cheaper comparison immediately. On all old matches one reaches the opponent D_q with the accumulated savings. Change that opponent to F[S] by

    d(D_q,F[S]) ≤ b_q + li < rB.

Indeed use the path to q and l comparisons under successive contexts. On the unpriced arm F[S] reduces to Fʳ[q]. Apply (3) once more. The r savings exceed rB, even when the last step uses a print. An old match returns to S. Either way the original minimum falls. This proves all the asserted separations. Well-ordering applies to a set of natural costs, without deciding which names are unequal.

For the unlisted injections use the [two delays and separation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#4-two-delays-on-the-same-orbit). To recall the transfer, for period m choose the initial delay h with h/m>B+b+1. The guard unfolds to m copies of the layer, with a changing zero last operand. Minimize the price against the names, p and S with the phase offset jh/m for 0≤j<m. A wrap spends at least h rounds before a binder. A print matched by the old packet costs at most b+1, an old match costs zero. The r-step comparison to S just used pays less than B per step on every prefix. The strict saving h/m excludes all these hits. The minimum still exists because the denominator m is fixed. Off the list **all** printed tag-0 fields are listed, so the [same-endpoint comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/moving-phase.md#5-exact-periods-and-two-exact-rates) gives the same separation of arbitrary tags and exact periods. The new leaves have no tag 0. No bound on the number of inequivalent printed arguments was needed in either step.

## 4. Filling the tables

Use the [direct path of Inert fibres §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/inert-fibres.md#a-single-simultaneous-reduction-pattern). Stop just below the last level needed for the finite table. Follow the original packet down by a front expansion at every level, leaving other tails terminal and normalizing the indices. At each level take the literal first print. In the last old position put the keyed tuple of bit variables.

From a chosen answer start at its own packet. At the level of its table instruction perform a back expansion **instead** of the front expansion. This leaves exactly the required first print at this node and passes the second print into the unique child. That print reduces to the literal keyed tuple. From then on the front expansions move it intact. The table holes now occur once each, with the required choices in them. All paths are forward, from the given representatives. The same proof works for programs returning the default. It uses no free identification of the two occurrences in §1.

For partial computable tables reserve other keys m, one per program. On a computation at input j returning the default or an index, issue the indicated link at b(j). Then

    Aₘ(z) = J(⟨3,m,z⟩)

has that value at b(j). If z is not β-equal to any assigned entry, Aₘ(z) is **outside im F**. Its vertex is isolated. No dependence on recognizing inert syntax in λ-calculus is being assumed. For every n, Fⁿ[Aₘ(z)] agrees at the assigned values, has its entire range in im Fⁿ, and off the assignments has depth **exactly n** by injectivity. Thus there is no uniform finite bound on the depth a proposed interpolation can guarantee, independent of its price at the prescribed hit.

## 5. One changed input

We prove (1) with L=2k₀+4 for the first action address k₀. Use the [finite tree](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/cycle-certificates.md#2-a-finite-tree-at-a-given-price) at h waves from Xᵢ. This is a reduct of the common endpoint defining h. One wave extends a full development, so the parallel triangle suffices. Use one expansion block at each existing stage and terminal and normalize the new indices. Carry existing wrappers. At each pending print take one step of its serial prefix on the literal index, finishing the entire decoding at step k+3. In a decoded tag-0 field advance the child label, or use full development at an arbitrary release leaf. A tag-3 tuple of b(j)'s has only identity steps, so keep it literally. A new child label is not advanced in its birth wave. Reaching address k took at least k+1 waves beforehand including creation of that print, so each action child was born at least 2k+4 waves after its parent.

### Two readings at one tree

Lift the path from Y(t) to that tree to a path from Y(z) with z free. This is a directed recording. A marked t used as operator absorbs the application, retaining its argument on the open side. Ordinary substitution transports the marks, including copying and erasure. Ignore internal steps of a mark. Thus at the end we have the concrete tree with disjoint pieces replaced by expressions z D₁ … Dₘ, m possibly zero. Call these masks. Filling t reduces in each to the original piece, also under local binders. This applies equally to records inherited at a child. Compare the result at c to F[w] for w∈im Fⁿ⁻¹, with n≥1. Work under fresh enclosing names wherever necessary.

We use the [damaged-forest inspection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/closed-images.md#4-what-can-be-damaged-outside-a-packet). Here is the information required **on all old packets**, including those not selected by the right old field.

* Finish a join by cofinality on the literal right. The masks filled with c can only act as neutral heads. The block induction on the finished target forces the exterior to read as an expansion from the given shape. In detail, before the restricted suffix the head steps at a stage must end at a five-step boundary. The argument copies of the generators and the normalized index must be intact. A missing head blocks, and a changed normal copy cannot become the required normal generator. Normalizing the administrative successor on a numeral erases no holes. A tail application stays split. At a terminal reaching an application use the three terminal steps and inspect the smaller right tail first to force those same supplied arguments. These are precisely the exterior checks in the cited inspection. They allow a first operator to introduce a print with damaged program text.
* An **already present** wrapper a M occurs once in this expansion. A front block moves the whole wrapper once, with body variable y in the one child, and leaves the rest of the old tail once. A back block does not touch it. A hole in the required wrapper, in y or on the transporting child spine would give a neutral head unable to reach that wrapper or stage. Induction through the blocks and the split tails retains each existing wrapper separately. Arbitrary erasure and copying *inside* M are allowed. The right packet opposite it has a binder reduct, being old or a print. Thus a decoded pair on the left must still have its binder, pair head and normal tag. At tag 0 it supplies its actual second field up to reduction. No selection of a marked subterm inside that field is warranted.
* For a newly introduced or already pending print that can match a binder use the [inspection of the whole normal program](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/closed-images.md#3-checking-the-normal-program-before-use). The serial prefix demands the numeral. The normal inspection term U traverses the syntax of the original program P by one selector path per head before using P. A cut demanded by any path blocks. If none is demanded, P and its input numeral are intact at the final use. Discarded parts, including the final raw tag, cannot change the decoded packet. This is why just producing some pair would be insufficient. One can always reduce opposite prints to their intended packets in a further comparison of the fields.
* In existing nonzero-tag data, every surviving mask contains a closed reduct of c. In the required literal packets on the right the data are normal or built from b(j)'s by normal pairing. The only possible closed zero subterms there are Ω and b(j). Neither can be such a reduct. If the masks all disappear, replay the external steps restoring the concrete pieces. This gives the original data up to β. This reasoning covers a cut **inside** either half of Ω. No assumption that a damaged self-application still has only identity steps is needed. For the replay at common reducts use confluence to the literal data, which themselves have only identity steps.

The last two checks separate data already present at the tree from later arbitrary reductions. In particular the argument does not use preservation of a free variable inside a release.

### Induction in that same tree

Suppose the root of the given concrete subtree has colour i, its remaining wave bound is h, nL>h, and the second reading at c has a closed representative in im Fⁿ. The assertion is that the second reading still gives Xᵢ. The base n=0 has an impossible inequality. For n>0 make the comparison just described. Read colours on the left by origins at the concrete subtree, **before** changing t to c, and on the right by instruction origins, leaving the old packet there separate.

Consider every left token of colour i. If it is an already decoded action packet at the tree, its second field now meets either w or a printed listed field. Either way this field has a closed representative in im Fⁿ⁻¹. Its concrete child was rooted at Xᵤ, u E i. Use the induction hypothesis in that child with the original masks, **before the comparison**, since it has at most h−L waves left. Thus the field at c is still in class Xᵢ. The other tokens of colour i retain their packet colours by the preceding inspection. In particular any tag-0 print of colour i retains its prescribed field up to β.

It follows that **each** i token meets either an i print on the right or the right old packet with w=Xᵢ. The two completed expansions, including those that formed the original tree, have the same number of children born at each level. Each such birth adds one packet of that level's instruction colour. But there is also the initial i on the left. So w=Xᵢ and F[w]=Xᵢ. Gains of colour i from other left tokens cannot help. This is an inequality of counts at one finished shape, not backward identification of paths. It closes the induction. The argument still works with outside names in a field, keeping them free and using its closed representative for the comparison.

## 6. Simultaneous escaping inputs

Here is a quantitative version of failure to interpolate. Suppose Y varies on closed inputs and hits Xᵢ at t. Fix n with nL>h. There is one closed zero W such that

    Y(W u) ∉ im Fⁿ    for every closed u,
    Y(W j̄) ≠ Y(W l̄)    whenever j≠l.

In particular **infinitely many distinct values** of the proposed choice lie outside im Fⁿ. None of these values is periodic. It is W itself that acts injectively on arbitrary closed arguments by inertness. Only a sequence is claimed for Y after it.

We give the stronger simultaneous proof for any uniformly computable sequence of these tests with supplied t, i, n and one witness s with Y(s)≠Xᵢ per test. The promises are mathematical. They need not be decidable. Use the [self-referential waiting construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/one-context.md#1-a-local-test-equivalent-to-both-laws) throughout. Searches use finite certificates on the syntax of the specified terms. On a first success the waiting program gives the indicated term. Also search for its own abstraction reduct, returning Ω if that test wins. Such a win contradicts confluence. No success therefore gives a zero.

First produce a common c. On any proof Y(c)=Xᵢ return the corresponding s. On c=Ω or c=b(j) return I. All possible first successes are impossible. Apply (1) to get Y(c) outside the prescribed image in each test. Now define W. If some Y(W u) lies in the corresponding image, return λv.c. The search includes all closed u and preimage witnesses, so no interrogation of u is needed. If some Y(W j̄)=Y(W l̄) for j≠l in a test, return a closed function mapping these two numerals to that test's t and s respectively. Existence is elementary numeral selection. Each possible first success again contradicts its own evidence. This proves the assertions. For a single test the missing s exists by variation. For a single test, finitely many forbidden output classes can be avoided as well by first avoiding their equalities at c, choosing a miss per class, and then adding those membership tests at W u.

The same collision search **alone** proves that for any nonconstant closed program Y there is a computable sequence of pairwise β-inequivalent outputs. Use two given distinguishing inputs and a *single program referring to the entire search on itself*. This does not extract an infinite transversal by discarding repeats in an arbitrary c.e. numbering.

## 7. An exact count inside a quotient class

Let T be any congruence on closed terms generated over β by equations **between closed zeros**. Take the vertices to be the names and p. Draw an edge for each pair of assigned answers at a common leaf key whose data agree in T. The names are already taken modulo E. One can equally draw the graph on indices, adding all E edges. Then for every component C **not containing p**, and every Xᵢ in C,

    { y with a complete β-history and y = Xᵢ in T }  =  C              (4)

as sets of β-classes. Consequently T has the prescribed partition on all listed terms, including the component containing p. This last assertion concerns listed terms only. The graph can use arbitrary leaf data as in §8.

For one implication, each leaf edge is realized in T by congruence and the links. To prove the converse first note the following description of T. If two terms agree in T, take reducts that differ at disjoint positions occupied by T-equivalent closed zeros. For one generating equation this follows by putting it in a context. These comparisons are compatible with application. To compose, join the two middle reducts by confluence and replay externally on both outsides. Each surviving mark is a closed zero, possibly advanced internally. If two families of marks nest in the joint middle term, use the outermost positions of their union. An inner replacement in a closed zero produces a closed zero again. Indeed a path to a binder would replay with the initial inner zeros, which is impossible. The new outer terms are T-equivalent by congruence. This proves transitivity and the description. Applying the same reasoning shows that a normal form cannot be identified in T with a different β-class. In particular the keys remain distinct. The argument never identifies a zero with Xᵢ itself, which exposes a binder.

Advance the indicated Xᵢ reduct to its h-wave tree for a sufficiently large finite h, replaying on the y side. All differences are closed-zero replacements. These can occur only inside decoded packet data. In fact each exterior stage or tail mentions its local a, all closed generator and numeral subterms are normal, and every stored pending print and each of its subterms has a head normal form by the [prefix check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/cycle-certificates.md#2-a-finite-tree-at-a-given-price). For this last assertion the inserted U and P are normal, and Cδ Nₖ reaches the ignored-tag binder with a pair body. External tags and the bound packet head cannot be affected. In contrast to arbitrary-input masks, a *whole* closed zero is required on both sides here.

Use the induction of §5 with the entire component C as the colour, choosing nL>h. All tag-0 prints of C arise from actions into C since p is excluded. The second field at each such earlier action, if compared to the right old field or any print, has the required n−1 layers. Hence it remains in C by induction. A changed leaf meeting a right print has data T-equal to the original and hence, by the graph, cannot lose C. This works for arbitrary data. For fresh prints use their actual listed fields, and for the remaining tags use the normal data. The same one-extra count gives a right old field in C, proving (4). The induction is on remaining depth in the **one finite tree**. It never has to decide membership in C or lift arbitrary T-preimages to β.

For instance, fix just two names in distinct E-classes and one leaf key sending b(0),b(1) to them. Take T generated by b(0)=b(1). Formula (4) gives precisely those two classes even among complete β-histories. For countably many independent controls reserve separate pairs b(2j), b(2j+1) for the edges of a c.e. graph. Add equations on any chosen subset of pairs. No further identifications among the b's arise except those generated on indices. In a derivation between two such atoms join through the middle as above, now with marks on these atoms only. Their only reduction is an identity step and two occurrence positions cannot properly overlap. The end atoms have no proper subterm of this form. Thus exactly the chosen edges are activated, with graph connectivity accounting for transitivity. No computability of the subset is used.

If one includes every table, identifying even one pair of different b's links all the listed values, including p. The exclusion of p from (4) is substantial. An occurrence in a rate release can contain arbitrary syntax. A method requiring that this arbitrary spelling be preserved under zero edits would be invalid. The [separate test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832336015) changes the releases.

## 8. When a leaf may contain arbitrary syntax

Allow any uniformly c.e. set of leaf instructions with the agreement condition of §3. For instance one can give instructions for an arbitrary partial c.e. table on actual closed arguments with β-saturated graph, with consistent assigned answers. Here the pointwise claim (1) would be false. Two **different** zeros outside its exception list may themselves be assigned different answers at a common key. Use a different hypothesis. Suppose Y varies, hits Xᵢ at t and for each closed zero c

    Y(c) lies in im Fⁿ or in a fixed finite list of exceptions.           (5)

Then nL≤h **or the whole range of Y on closed inputs is among the Xⱼ**. The latter excludes p. We spell out the proof because replacing a finite list of names by countably many individual equality tests would fail.

Assume the range has some point outside the names. In the masked tree at h waves use the finite candidates V(z) at existing decoded tag-0 fields. For each take the test on x

    ∃ closed w,   Y(x) = Fⁿ[w]    and    V(x) = Fⁿ⁻¹[w]                 (6)

with any ambient names left free in the second equation. Use n positive. Add **one** c.e. predicate ∃j Y(x)=Xⱼ, and a singleton equality predicate for p and each exception. These tests cover the zeros. Outside the extra predicates Y(c) is unlisted, so its first predecessor is unlisted by injectivity. The right old packet in §5 cannot then meet a new print or a pending print, whose tag-0 fields are listed. An existing decoded nonzero tag cannot change to 0 even with arbitrary data. Thus the required (6) holds for a candidate.

One predicate of this finite β-invariant c.e. cover of the zeros holds at **every closed input**. Otherwise choose a miss per predicate and wait for the first success on the waiting program itself, returning that miss. As in §6 this gives an uncovered zero. Variation and the value outside the names rule out the extra predicates. Thus one field V works globally. It varies, has a value outside the names by forward preservation, and hits Xᵢ at t by injectivity. Hence the original concrete field is an action child, costing at least L. Keep the open ambient equations in (6) in taking the next comparison. Recurse there in the original tree, with n−1 and no further exceptions. This proves the bound.

One can choose infinite E with no computable sequence of pairwise E-inequivalent indices. For such E the remaining whole-range alternative is impossible. Section 6 would give a computable infinite sequence of inequivalent outputs in the Xⱼ. For every term of this sequence search in parallel for a β-proof of equality with some Xⱼ. The search is total on the promise and yields the forbidden sequence. Consequently the numerical bound from (5) holds.

For completeness, one can also ensure that **no two different** E-classes can be separated by any computable set. Start with equality and schedule the following countably many requirements fairly, assigning each a different number e. A requirement may perform at most one merger, removing a class minimum greater than 2e.

* For each c.e. set look for two of its enumerated members currently in different classes with both minima greater than 2e. Merge those classes. An infinite transversal remaining at the end would eventually supply such witnesses. Indeed above the finitely many final small minima it has infinitely many members whose current minima are always large enough.
* For each partial computable Boolean function and pair i,j, look for defined, different bits at i,j while their classes are distinct. Find a further input u with bit defined and current class minimum greater than max(2e,i,j). Merge its class into the class of i or j **opposite** its bit. Thus a total function separating those two entire classes would fail on u. To verify eventual availability in the total case, there are infinitely many final minima and any such sufficiently large u retains its own minimum throughout. Dovetail the finite computation tests and check the current classes at the moment of acting.

The limit is c.e. and infinitely many classes remain. Among 0 through 2m at most m minima can be removed. This also justifies the infinitude used in the second requirement. Searching for previously separate representatives and committing before equality tests terminate would not have proved the result.

These examples force attention to the whole range of a proposed choice, even with very strong simultaneous tests at individual operands. They do not preclude other proofs exploiting the requirement that *all* fixed points be among a finite list. In every construction here the unlisted fixed-point injection violates that requirement.
