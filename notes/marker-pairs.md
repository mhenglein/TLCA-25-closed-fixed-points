# Private markers and the exact cost of a change of slot

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850944998) · [Walk](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7851096139) · [Review](../reviews/marker-pairs.md)

Try to label the two intended classes by different divergent terms. Instead of printing a link between two active ends, print each of them against a private marker. The marker can be recognized in every finished presentation on the fixedness promise. Does this make the slot carrying the original input recognizable?

* The last group not containing the special positive marker **is** determined. The choice inside it need not be. Subdividing any link by any finite number of private markers gives precisely the same required active comparisons, including their order and repetitions, if we order links by their first address. This works with directed, nontransitive compatibility. It includes costs inside the prints.
* To charge **all** steps, including unfinished reductions, we give an exact recursion for the two parallel budgets of a change of slot in the Scott list. It uses only bounded joins of the old terms and raw prints as its atomic tests. Parallel work under binders is essential for the upper bound. The two arms have different costs even for one link.

These are ordinary arguments in finite pure λβ. They concern evidence for separation of particular operators. They do not give separation for a program admitting every required input. [TLCA 25](../research/problem.md) is open.

## 1. Lists and old positions

Use the Scott version of [A123 §2](finite-without-return.md#2-normal-generators) as in [Paired readings §2](paired-readings.md#2-prices-for-genuine-β-paths). Application associates left. With a fresh wrapper name a set

    o = λb c.b                σ(t) = λb c.c t              tᵢ = σⁱ(o)
    f₀ = λf g t y z.f f g t (a E(t)) ((f f g σ(t) y (g f g σ(t))) z)
    g₀ = λf g t.(f f g σ(t) (a D(t)) (g f g σ(t))) (g f g t)
    Gᵢ = g₀ f₀ g₀ tᵢ                    Hᵢ(x,w) = f₀ f₀ g₀ tᵢ (a x) w
    Cᵢ(x) = Hᵢ(x,Gᵢ)                   J[x] = λa.C₀(x),   F = λx.J[x].

The occurrences of σ are templates, even under the binders. E(t), D(t) are normal at free t and have no other free names. Write Pᵢ = E(tᵢ), Qᵢ = D(tᵢ) for the **raw** terms, without decoding. A front block takes five head steps and a back block three.

    Hᵢ(x,w) →* Hᵢ(Pᵢ, Cᵢ₊₁(x) w)
    Gᵢ      →* Cᵢ₊₁(Qᵢ) Gᵢ.                                             (1)

Opposite expansions give J[Pᵢ] =β J[Qᵢ] by forwarding to that address first. The closed terms in the slots may be divergent. A parallel round contracts an arbitrary subset of the redexes present at its start, developing selected children first. Empty rounds are allowed. A join at (k,l) has **one** endpoint, reached from the two terms within k and l rounds respectively.

A finished presentation under λa has the ordered tree of (1). Each node has a token at its root and an ordered list of children in its tail, applied right-associatively down to G. A token is an occurrence, including its source, even when several terms are the same. Under a front the old root token moves to a new first child and Pᵢ replaces it. A back appends a child with Qᵢ. Thus after f fronts and b backs, before expanding the children, the positions from 0 through f+b carry

    Pᵢ repeated f times,    original X,    Qᵢ repeated b times.           (2)

Positive positions are the inputs of children at level i+1. Count in preorder. The wrapper a X moves whole and once. Two histories to a common term give a **split** if their original positions are distinct on common completion. This persists and reflects under further common expansions since existing positions survive once and in order. The definition also applies at unfinished endpoints by the marked completion argument of [Paired readings §2](paired-readings.md#2-prices-for-genuine-β-paths). New positions cannot supply the old wrapper head. In particular, across a residual square, marking each original wrapper keeps its position. We do not identify the two histories merely because the endpoint terms agree.

## 2. The walk in a comparison

Put an arbitrary reflexive relation L on the tokens' possible source labels. A comparison here consists of two expansions to the same shape with L holding at corresponding tokens from left to right. For example let L test joins at (k,l) **inside** slots. It need not be symmetric or transitive. A walk alternates

    X L u₁ —ᵢ₁ v₁ L u₂ —ᵢ₂ v₂ L … L uₘ —ᵢₘ vₘ L Y,                    (3)

where a dash uses the two ends at the indicated address in either order. With no dashes require X L Y. Use only addresses at or after the starting level. Require

> Every nonempty contiguous interval of the address sequence has a unique minimum.  (4)

The walks describe exactly the necessary comparisons selected by the following recursion, including the two old matches. A split corresponds to a nonempty walk.

At a node with equal front counts use the comparison of the two old tokens, directly if the counts are zero and at the indicated child otherwise. At the first unequal counts f < g at level i use position f to compare X with Pᵢ and position g to compare Qᵢ with Y. Concatenate the two recursive walks with the dash Pᵢ —ᵢ Qᵢ between them. If f > g use the two positions **starting with X** in the same manner with the dash reversed. All other addresses in this walk are strictly later than i. This proves (4) by induction. At the minimum address the direction of the dash tells which old position comes first in preorder.

Conversely forward both tokens by one identical front at each level until the minimum i. At i, for a forward dash, take f=1, g=2 with two children on both sides. Their roots agree, and the two child comparisons are precisely the two subwalks at i+1. Use f=2, g=1 for the reverse direction, exchanging the child roles without reversing L. With no dash compare directly. This proves realization with only diagonal comparisons outside (3). Such additional comparisons were **not** counted in the transcript (3).

In particular, a bound on the maximum address bounds the length even with repetitions. With d available consecutive addresses the maximum is 2ᵈ−1, using the recurrence 1+2(2ᵈ⁻¹−1). The length bound is sharp for unrestricted compatibility.

## 3. Eliminating private markers

Take active tokens, with arbitrary reflexive compatibility among them, and edges joining active ends, including loops. Replace each edge by a nonempty finite path. All its interior vertices are private, used only there, and can match only their own marker. Allow trees attached at one vertex each, with all other vertices private. The initial X,Y are active. The address order of the segments may interleave different paths arbitrarily.

Contract each path to **one edge at the minimum of its segment addresses**, oriented so that crossing that edge forward traverses the minimum segment forward. Forget attached trees. This preserves exactly the possible sequences of active L comparisons in (3), as well as which old token precedes the other in a split.

Indeed turning immediately back across a segment violates (4). No finite walk with active endpoints can enter an attached tree. At an interior vertex it must continue through the path. Contracting whole paths preserves (4), by looking at intervals of complete paths. Conversely a repeated segment in an expanded interval comes from two visits to the same edge. Between those two visits there must be a complete path of strictly smaller minimum by (4) in the contracted walk. Therefore that segment cannot attain the interval minimum twice. This proves the converse including intervals beginning and ending partway along paths. The global minimum also preserves the direction assertion.

If two raw terms giving the same private marker have different costs, permit each traversal only if the **directed** L test between the corresponding incoming and outgoing marker ends succeeds at each interior vertex. This version follows by the identical proof. The rule is exact when the same caps apply inside every slot. Section 4 also charges the surrounding syntax and keeps the actual segment addresses.

For instance put Pᵢ=Xⱼ, Qᵢ=Mⱼ, Pᵢ₊₁=S, Qᵢ₊₁=Mⱼ at i=2j+1. Here Mⱼ may be Ω applied to a distinct normal numeral, Ω=(λx.x x)(λx.x x). Give the active terms abstraction reducts. At unbounded price these markers have just the required incompatibilities, by confluence. A special edge at zero with active end A and a fresh marker Z can be left dangling. Every old active token starts in the **last group without Z**, when grouping the final field into root and immediate subtrees. Each root front inserts an A group before it and each root back appends a Z group. No further address inserts Z inside a group. This observation says nothing about which slot in the group carried the token. At all remaining addresses the subdivision is equivalent for (3) to the direct links Xⱼ — S. If the starting input itself is Z the observation about the last group need not hold.

## 4. Paying for actual β paths

Here is an exact budget test. In particular, pushing a marker to a late address may have a real cost, even though subdivision does nothing to the unpriced comparisons.

Take closed x,y and k,l ≥ 0. Use (3) at level zero, with the raw syntax of §1. Require a nonempty walk if testing for a split. Use the following realization of the walk, called its reduced comparison.

* With no dash stop, leaving the indicated payloads to be joined.
* If the minimum is later than the current level, use one front on each side and continue in the first child.
* At the minimum, for the direction from Pᵢ to Qᵢ take (f,g)=(1,2) as in §2, **except** that when the X to Pᵢ subwalk is empty take (0,1) with one child on each side. In the latter case X meets Pᵢ directly. For the reverse direction use (2,1), or (1,0) when the Pᵢ to Y subwalk is empty. Use no other expansions.

Use one-based round numbers. Start each side with clocks (r,s)=(1,1) for its first front and first back. At a node record these times and requirements separately on each side.

| Operation | Start h | Last required round | New token available at end of | Child clocks |
| --- | --- | --- | --- | --- |
| Front number j ≥ 1 | r+j−1 | h+4 | h+2 | (h+1,h+2) |
| Back number j ≥ 1 | s+2(j−1) | h+2 | h+2 | (h+1,h+2) |

There is one saving. **Whenever both sides take fronts, on each side change the last required round of its last front to h+3.** The two last tail binders can remain pending. The children of the fronts occur in reverse order of their creation, then the back children in order. A moved token retains its original availability time even if it moves many times. Initial x and y have time 0.

**Theorem.** There is a join of J[x],J[y] at (k,l), with a split if required, iff some such walk passes the following tests.

1. All last required rounds fit k on the left and l on the right.
2. At every active or marker comparison in (3), with token availability times u,v, the actual source payloads have a join at (k−u,l−v).

No other tests are needed. In particular an index i in the walk satisfies i < min(k,l). Every raw print at i that participates in (3) loses at least i+3 rounds on its own arm. A direct comparison without any dash requires just a join of x,y at (k,l). Thus for finite caps the test makes only finitely many calls to bounded parallel reduction, by §2. It is not a decision rule for unbounded β-equivalence.

### Necessity, including unfinished heads

We give details of the timing argument. Use [exact head factorization](../research/claims/C019.md) and the [parallel version](../formal/FrontierResearch/Directed/Budget.lean). Keep the original numbered groups of contractions, retaining empty groups. In moving a necessary head step first, project all preceding groups over it until its own contraction, then omit that contraction. This is legitimate even when work has occurred under the waiting binder. Before that head step is taken, all contractions are inside the head abstraction or in arguments. The opposite residuals in a group still form one parallel round by parallel substitution. Iterating gives the head prefix and a restricted suffix in the same numbered groups. This operation preserves the transfer of the old token by the marked residual squares. A **quiet** group at a subterm has no residual contraction there.

Read the two paths to the very same endpoint as in [Ordered links §2](ordered-links.md#2-actual-joins-including-unfinished-reductions). We recall how the simultaneous reading works.

* At a stage factor the head prefixes. Whole five-step blocks record fronts. A stop in the next block has one to five arguments at the head binder. The restricted suffix preserves that arity, so the arities agree. With two or more left read the two final operands, the current a M and the tail. Work in the other parts is immaterial. With only the tail left, compare the tails, and compare the bodies of the two final binders with a fresh name w. On each side that body starts as Hᵢ(Pᵢ,Cᵢ₊₁(M) w), where M was the previous root token. Record another front, allowing the final application to remain uncontracted. Combine the body comparisons ending in w with the independent comparison of the actual tails. They occupy disjoint parts. This explanation also permits further fronts inside the bodies.
* When both tails are terminal Gᵢ they need no expansion. A variable terminal can only meet itself. A child stage applied to a tail remains an application reducing in the two parts, since no stage has an abstraction reduct. Against such an application a Gᵢ must take three head steps first. At any earlier stop its immediate operator still has an abstraction reduct, impossible on the other side by confluence. Record one back. Further head steps there are inside the new child. Recur on child and tail.
* These comparisons descend to proper subterms of the given endpoint, after factoring to the required applications or opening the final head binder. In the two-terminal shortcut neither terminal contains an old input. Grafting at w amounts to contracting the two pending tail applications in common after reading their parts. Substituting an actual tail for w adds no payloads to the compared prefix. Thus this reads (2), preserving a split if present. The raw sources are the unmodified terms of §1, since we move the head steps first.

We verify the clocks for this reading **before** reducing the comparison. A fresh stage has no work on its developing head before r. Its terminal has no work before s. There may be earlier work on its inherited token, subject only to that token's own availability time. An existing tail can likewise have its own independent schedule. At an initial stage these bounds are immediate.

Consider one recorded front or back, with first possible group h for its leading redex. At a front that redex is f₀ f₀ and at a back it is g₀ f₀. The first three head steps supply f,g,t in succession. No step can be in the group that created its redex. Hence the three groups in the factored reading have original numbers at least h,h+1,h+2. The same reasoning applies to the next two supplies y,z for a front, with the last optional at a pending stop. More explicitly, after moving a head step first, the next application was not a redex before that step. The groups projected through the step, including its own, work only in its parts at this new head. They cannot contract the newly exposed application. This proves the bound by induction on the supplies.

Here are the stronger quiet prefixes on the subterms when we finish moving the block first.

* Through group h there is no work on a newly made stage head. In the original block all generator and index terms were normal. In the group of its first contraction even a parallel contraction below it can only work on earlier operands. Thus each new f₀ f₀ can first act at h+1.
* Through h+1 the new terminal or renewed terminal cannot act. In the body before supplying g its spine begins with the variable g and its other components are f₀, g and a normal index expression. These stay untouched even if a neighbouring f₀ f₀ acts. Likewise the new E(t) or D(t) cannot have an internal contraction through h+2. Before the t supply it is normal and mentions neither generator argument. A free index or its literal successor does not hide a redex in a supplied index.
* To see these assertions after factoring, first move the f supply, then g, then t, and the required remaining supplies. At each exchange the occurrences just listed in the **unexpanded body of this block** are in fixed positions. A group before the next supply can act in a surrounding later head, but cannot act within a part that was normal. Moving the supply ahead of that group projects the surrounding redex, without including contractions newly enabled inside that part. Equivalently first factor the successive head supplies at the enclosing spine, keeping the uncontracted later heads in the residual groups. In the prefix through h+1 no g supply to this block has occurred strictly before the first possible g group. In the prefix through h+2 the analogous fact holds for t. No redex at g or in the designated print is an image of an earlier step in another operand. The old y and z arguments enter only at their displayed occurrences, never in these heads or prints.

Thus a front starting at h gives the next front earliest h+1 at the parent, and passes (h+1,h+2) to its child. A back gives the next back earliest h+2 and the same child clocks. The old tail retains **all** its original groups, and the inherited token retains exactly its previous bound wherever it goes. At a pending tail binder the same calculation holds inside with w, independently of work on the actual argument. These rules induct down the entire reading and leave the indicated common-endpoint budgets in the slots.

A recorded front can cost just through h+3 if pending. In a sequence of at least two fronts on one side, even if several are pending under earlier binders, the lower bound for the last one already covers h+4 for each earlier one. If one side has no fronts, none on the other can be pending at that level. The first such stop would have been read on both sides. This proves the stated saving convention.

### Removing excess children

Equal positive front counts need only the first front on each side. Indeed those two children received the two old tokens and are the earliest possible such children. For unequal counts suppose f<g. At position g the left child carrying Qᵢ was created by back number g−f, the right child carrying Y by the first front. Replacing the former by the first back is no later for any clock. At position f the opposing Pᵢ came from front number g−f on the right. If f>0 the child holding that Pᵢ was made by front number g−f+1 and the left child was made by the first front. Replacing them by the second and first fronts respectively again costs no more, including for birth of Pᵢ. The roots of the reduced (1,2) comparison are identical raw prints needing no work. When the first subwalk is empty one can even take (0,1). If g was at least two, the cost of the second front through its penultimate supply covers the full first front. If g was one the front was already full. The reverse direction exchanges left and right in this calculation only. Recursing on the retained subwalks proves necessity.

### Sufficiency by an explicit schedule

Implement the reduced comparison. At a pair of last fronts keep both tail binders pending. For example with counts 1 and 2 the common operator comparison under the binders is between two Hᵢ terms with the same Pᵢ root and one first child over w. Those children compare X to the first Pᵢ of the other arm. The actual arguments compare the left back child with the right old child, over identical Gᵢ. With a single matched front on each side the actual tails are identical and the two old tokens are compared in the bodies. With counts 0 and 1 the front takes all five steps. These rules specify a common endpoint once the indicated payloads reach their common terms.

Schedule every chosen block at its indicated start and take each successive required head contraction in the very next round, **also inside waiting binders**. At start h the first supply makes both new stage heads available in a front, or the child head in a back. They can start at h+1 before the remaining surrounding arguments have been supplied. The new g heads become available for h+2. In a child starting at h+1 its own second supply at h+2 already has the actual g₀, and its third at h+3 has the actual successor index from the enclosing third supply at h+2. The same check works for the renewed front with the unchanged index, and there is more time for a back starting at h+2. Payload and tail places may still be variables. No block inspects either place. The displayed bodies of (1) use each old place exactly once.

Accordingly a finite prescription of these contractions can run simultaneously, using parallel substitution at nested contractions. One can mark the head occurrences in the templates to see this directly. The two generator operands passed on again are normal and no work is prescribed inside them. An inherited token waiting for its wrapper to move can perform its required rounds at the old place. A new print has its literal index by the end of its third supply and may use every remaining group, moving whole with its wrapper. The prescribed work in an existing tail is independent of the front advancements. All operations finish within the proposed caps. This proves sufficiency, including the initial case of a bare payload join.

## 5. Exact reduction of a merger to one address

Here is a use with **two different divergent markers**. We can give every approval the same marker while retaining a loss on **both arms**, even when the proof of a merger uses several approvals. Take

    I = λu.u            L = λu.u u               R = λu.u u I
    W = L L             Z = W I                  D(t) = t R (λh.L) L
    S = J[W]            A = J[Z].

Both W and Z have only stuttering steps. The raw Q₀ reduces to Z in three contractions. Each Qᵢ for i≥1 reduces to W in three. The raw front P₀ represents A. For every i≥1 use for Pᵢ a closed term representing a fixed input Xᵢ, with the default S included. In defining the defaults we require at least one explicit print of S, independently of its fixedness. Such a front is possible by [effective installation](certified-histories.md#1-install-a-reader-at-each-address). On its own index construct F syntactically without running the program. At zero return the code of A, at one that of S, and at later indices check any effective schedule of proposed finite fixedness proofs, with S on failure. Decode against the Scott numeral with the ordinary guards. In particular a test of the finite syntax does not assume anything about distinctness.

By opposite expansions J[A]=A and J[S]=S modulo β. Every other Xᵢ is S in β since J[Xᵢ]=J[W]. All fronts have abstraction reducts. No back can meet any front. These facts use no upper bound on the number of classes.

For **every** k,l≥0 we have

    S and A join at (k,l)    iff    for some i≥1
        k ≥ i+5,     l ≥ i+8,     Pᵢ and P₀ join at (k−i−3,l−3).         (5)

Here the P are the actual raw terms. No free decoding is allowed.

**Necessity.** In (3) starting at W and ending at Z, the final dash must be P₀ to Q₀ since only Q₀ can meet Z. By (4) there is no other dash at zero. A nonempty prefix is needed since W cannot meet P₀. The last dash of that prefix has to be Qᵢ to Pᵢ for i≥1, since it must end facing P₀. The Qᵢ on the right meets either W or a left Qⱼ with j≥1 and j≠i. The latter inequality follows already from no consecutive repetition.

On the Qᵢ side **three** rounds are needed for this comparison. Before the final step the successive expressions are

    tᵢ R (λh.L) L,      (λc.c tᵢ₋₁) (λh.L) L,      (λh.L) tᵢ₋₁ L.

Each has just its head redex. None agrees with W or any of these expressions for a different positive index, by the arities and the indicated normal forms. The zero case likewise has three head steps to Z.

At zero the reduced comparison has one left and two right fronts, and a left back. P₀ on the right is the **first** front, available at 3. The child for the prefix starts at clocks (2,3) on the left and (3,4) on the right. In particular at level i the left front clock is at least i+1, the right back clock at least i+3, since each descent increases both minima by at least one. Use the reverse dash at i. The participating Pᵢ on the left is available no earlier than i+3. One full left front or two fronts with the last pending cost through at least i+5. The Qᵢ on the right is available no earlier than i+5. Its three additional rounds force l≥i+8. The two active payloads in the stated join are precisely the consecutive ends Pᵢ and P₀.

**Sufficiency.** Use just the walk with indices i,0 in that order. At zero use the same counts. To reach i use i−1 equal forwardings. At i the clocks are exactly (i+1,i+2) and (i+2,i+3). Take the direct reverse dash, one left front and one right back. This costs through i+5 on each side. Use the proposed join of Pᵢ,P₀ and spend the three right rounds on Qᵢ and the three left rounds on Q₀, available at 3. The latter finishes by 6≤k. The schedule in §4 proves (5).

Thus writing d for least **left** cost and taking the minimum of the empty set as infinity,

    d(S,A) = min over i≥1 of  i+3 + max(2,d(Pᵢ,P₀)),
    d(A,S) = min over i≥1 of  max(i+8,3+d(P₀,Pᵢ)).                       (6)

Different addresses and different endpoints can attain the two minima. For a simultaneous pair (5), one address and one actual raw match are necessary. In particular no chain of additional activations improves on all the single-address comparisons.

## 6. Cancellation below a merger

Say that (k,l) is below a merger if S and A **have no** join at those caps. This can hold even if S=A in β. For any closed y with an abstraction reduct, at such a pair,

    J[y] and A join at (k,l)     iff     k ≥ 6, l ≥ 5
                  and y and P₀ join at (k,l−3).                         (7)

Indeed the same final dash at zero is obligatory. A nonempty prefix must end with a Qᵢ to Pᵢ dash as before. The Qᵢ cannot meet y, so it meets another Qⱼ. That would pass (5). The empty prefix gives the direct forward dash at zero, with the back Q₀ on the left finishing its three further steps at 6. This proves both directions.

For exact iteration choose the following realization. It avoids a cost per level on the **left** when replacing the positive raw P₀ by its decoded value. Put

    C(t) = t I (λh.I),       E_d(t) = C(t) d d t t.

Write f_d,g for the §1 generators built with E_d and the exact D of §5. These generators are normal at free d. Write

    B(d,n) = λa.(C(n) f_d) f_d g t₀ (a ((C(n) L) L I)) ((C(n) g) f_d g t₀)
    H = λd t.t (λn.B(d,n)) (λp.U(d,p))
    E(t) = E_H(t).

Here f_d,g have the free a of the displayed field. In B the three guards are at the head of the stage, of the marker Z and of the tail, respectively. U(d,p) is normal on its free names, remains normal when H is supplied for d, and for each i≥1 the front Pᵢ represents the required operand. A concrete choice is given in §7. H has no free a. No generator uses itself in its definition.

The first eight rounds from P₀ are forced to

    A′ = B(H,t₀).

Indeed C(t₀) takes two steps, I H one, the two supplies to H two, selection by t₀ two, and the n supply one. At each stop before the binder there is exactly one redex. In particular all previously exposed occurrences of H inside a waiting branch are normal with the free index guards in place. In A′ the three occurrences C(t₀) V each reduce to V in three rounds, so P₀ reaches A in eleven. The stutter at Z is not needed.

**The initial eleven rounds are exact.** Let v have an abstraction reduct or be literally W or Z. In every join of J[v] with P₀ the P₀ arm can be replaced by one from A to the same endpoint with eleven fewer rounds.

Here is a verification of the guard issue. The first eight are necessary by the outer binder. In A′ there are three disjoint guarded operators. Prior to their unguarding each has just one internal redex, and none of their three arguments f_H, L, g has any redex. The external computation can move the guarded marker and tail only as entire arguments.

* The guarded stage must unguard. Before that its arity at the head binder exceeds five, whereas a stage on the other side always has at most five there, even after arbitrary work under its head binder.
* Read the resulting stage comparison as in §4 with the two other guards still allowed. A guarded terminal before release has immediate operator with an abstraction reduct, so cannot meet a nonempty tail. It cannot meet a terminal on the other side without unguarding. A guarded stop has head arity above three. The ordinary terminal through its first two head steps has at most three, and after the third has permanent application to a tail. A fresh tail variable cannot meet the guarded term. This argument also applies when a final tail binder is still pending.
* The marker must meet v or a raw back giving Z, since it is a zero of class Z. It cannot meet a front. The only possible v in the stated alternatives is Z. At the guarded stops it ends in I and is not literally Z. Q₀ before reaching Z ends in L. Thus the marker guard must also come off. The independent comparisons of payloads here can be made at the original endpoint, as in the stage reading of §4. In particular there is no need to assume that a later completion happened within the budget.

Move the three unguardings first. Their disjointness and the linear use of the two old places allow this even if a guard was left waiting. In groups 1 to 3 out of A′ no steps beside guard contractions were possible, since acting through any one of them requires its third contraction first. If one finished later, move its remaining steps into those initial groups, skipping their original copies. All other steps in subsequent groups still apply. This yields the asserted saving. Conversely prepend the eleven rounds.

Consequently, below a merger, for any such v and n≥1,

    Jⁿ⁺¹[v] and A join at (k,l)    iff     k ≥ 6
                  and J[v] and A join at (k,l−14n).                    (8)

Negative caps always fail. Apply (7) followed by the exact saving and repeat at the smaller caps, still below a merger. The converse uses the direct dash each time. For example, if A≠S then d(A,Jⁿ[A])=14n for n≥1 and d(Jⁿ[A],A)=6. In the forward direction a join at right cost zero for A against itself suffices at the bottom. In the reverse direction use k=6 throughout. Even **without** separation,

    d(A,Jⁿ[A]) ≥ min(14n,d(A,S)).

Thus this is a finite-budget obstruction available before any global result on separation. A comparison against a general spelling β-equal to a field cannot simply be treated as a comparison against its literal syntax.

## 7. A uniform test with unrelated tails

Use a nonnegative integer b and a closed normal decoder V=λm a.v(m,a). For i≥1 it must give

    V tᵢ → Tᵢ = λa.v(tᵢ,a) →* Xᵢ.

Use literal abstractions for Xᵢ. This is no restriction on the fixed classes. Every fixed point has an abstraction reduct, and one can also choose J[x] on any certified fixed x. For example let v(m,a) apply a guarded forward interpretation of the code of Xᵢ to a, guarding applications by C(m). On the numeral undo the guards, reduce to the desired literal abstraction and contract on a. Use [the forward interpreter](../formal/FrontierResearch/Generator.lean) and the same numerical recursion as in §5 to obtain the code. The abstraction at the head is important. We have not appealed to η on an arbitrary term.

With K_b=λu₁…u_b w.w take, independently of d,p,

    U(d,p) = λn.C(n) K_b I … I V n,

with b identity arguments. Then Pᵢ has a forced prefix of **16+b** rounds to Tᵢ. Undo C(tᵢ) in three steps, take I H and both H supplies, select the successor branch in three, supply n, undo C(tᵢ) in three, take I K_b, the b+1 supplies and finally V tᵢ. There is a single redex until Tᵢ, including through the unselected branches. In particular the program V is not run under the free m. Until its binder all these stops have final operand tᵢ. The stops of P₀ before its binder instead have t₀. Hence (5) becomes exactly

    S,A join at (k,l)    iff    some i≥1 has l≥i+8 and
          Tᵢ,A′ join at (k−i−19−b,l−11).                              (9)

The minimum h=d(S,A), if finite, therefore supplies a single i≥1 with

    d(Xᵢ,A) ≤ h − i − 16 − b.                                         (10)

Indeed completing A′ to A by a parallel rectangle adds at most three on the left, and advancing Tᵢ along the actual decoding does not increase a left price. In particular the minimizing instruction cannot use Xᵢ literally S. This argument does not need a bound on either arm of the decoding Tᵢ →* Xᵢ.

**Exclusion at the minimum.** At this same i take any closed y with an abstraction reduct, or literal W or Z. If Xᵢ and Jⁿ[y] have a join with prices (p,q), n≥1 and q≤i+15+b, then

    p ≥ 14n − c                                                        (11)

for a constant c independent of n,y and the proof. In fact fix a join of Xᵢ,A with the bound (10) and right length r. By the parallel rectangle the two paths from Xᵢ give a join of Jⁿ[y],A at (h−1,r+p). Apply (8) for n−1 steps and (7) at the last step when y has an abstraction reduct. The weaker bound r+p≥14(n−1) suffices and also works for the other y. This gives c=r+14. No estimate of r from the program is claimed.

Thus a program where every instruction other than the literal default has such comparisons with **unbounded 14n−p** preserves both classes. Neither the y nor the comparisons need come from a fixed cycle, and the reverse allowance is a single cap independent of n. The hypotheses themselves need not be decidable. As one effective case admit a literal x with x →* Jᵐ[x] in p<14m parallel rounds, m>0, together with its fixedness proof. Take Xᵢ=J[x]. Iteration gives (11) a counterexample with q=0. One can also have a finite setup path to a term with such a return, paying any fixed reverse cost at setup by waiting for a sufficiently large i. This uses a **joint** setup comparison. Separate directed estimates do not specify one endpoint.

The main difference from a test on rates such as [Moving phase](moving-phase.md) is that (8) holds **at every budget pair below the merger**, before separation, with no change of the left cap. A single potentially responsible instruction must fail the test simultaneously over every choice of unrelated tails in (11). There is no argument that all the required fixed classes admit the inexpensive forward comparison.

## 8. An obstruction even with arbitrary tails

In fact testing all those depths is insufficient. Use any implementation of §7, with arbitrary additional approvals of actual fixed points. No separation hypothesis. For **every** integer r≥1 one of the following holds.

* A closed term injects all closed β-classes into the closed fixed classes.
* There is a single i≥1 whose chosen input Xᵢ is not the literal default, and a constant c. For every reduct u of Xᵢ, every n≥1, and **any** closed y, a join of u with Jⁿ[y] at (p,q) with q≤i+18+b implies

      p ≥ rn − cᵤ.                                                     (12)

  One can take cᵤ = c plus the cost of any fixed path Xᵢ →* u. For an ancestor v →* u the cost of this last path must be charged against the second-arm allowance q, by a parallel rectangle. There is no claim for ancestors at unrestricted cost.

Thus at finite count a single input must withstand any specified linear rate, even for tests allowing unrelated tails and arbitrary further reductions of the chosen input. The classes of delayed terms in [Join cost](join-cost.md) and the two-sided alignments of [Moving phase §5](moving-phase.md#5-exact-periods-and-two-exact-rates) are useful precedents. The difference here is the simultaneous threshold over all the displayed tails and the treatment of **both** special terminals in this operator.

### A delayed call

Let K=λx y.x. Put τ(z)=λp.p I z for closed tags z, allowing arbitrary divergence. Let

    J_e[x] = λa.(e f₀) f₀ g₀ t₀ (a x) ((e g₀) f₀ g₀ t₀),
    N = λu₁…uᵣ₋₁ d t.J_{t K}[d I … I d t],
    R(z) = N I … I N τ(z).

There are r−1 identity arguments in both calls. N is normal, and R(z) reaches J[R(z)] by opening the call and removing the two guards. Thus R(z) is fixed.

If J[y] and R(z) join at (k,l), the same endpoint is reached from J[y] and J[R(z′)] at (k,l−r) for some z′=βz. In particular the latter old R(z′) can be read using §4. To verify the saving, before the d supply the only work besides the forced r successive steps is inside the final tag. At that supply the recursive call has just been enabled. Move the remaining t supply first, retaining the suffix budget by parallel substitution. The field guards τ(z′) K give I, using K to discard the tag. Until a head guard is consumed the arity is too large for a stage, and a guarded terminal cannot meet an ordinary terminal or a child application before unguarding, as in §6. In these arity comparisons one checks the whole guard applied to f₀ or g₀. In particular once K receives I the next head still has the discarded z′ as argument before the generator. The final I application is also extra. Work inside the discarded copies can be dropped. Removing the guards in advance hence leaves the comparison from the literal J[R(z′)], with **no further saving needed**. The same proof works after keeping only r steps at the start of the path, including any processing of the tag in those steps in z′.

### No cheap hit at the positive address

Take infima over all z′=βz where indicated. Set

    h = min { i+3+d(Pᵢ,R(z′)) | i≥1, z′=βz },
    e = min { d(A,R(z′)) | z′=βz }.

Then e≥h. Otherwise take an attaining join from A=J[Z] and open the call as above. Its original R token cannot meet Z or a back. At a left raw front Pᵢ the cost is at least i+3+d(Pᵢ,R(z″)), for some z″=βz, by §4. A positive address costs at least h. Address zero costs at least 3+e since P₀ →* A and advancing a source does not increase d. Neither fits e.

Consequently **at any left cap k<h**, a join of J[y] and R(z′) at (k,l) must put the two old inputs together. There is a join of y and R(z″) at (k,l−r), with z″=βz. This excludes even the case of W against R and proves d(S,R(z′))≥h. No condition on y is used here.

If h is finite, take an attaining i,z′. A match between Pᵢ and a delayed call must pass its 16+b steps. Indeed before the binder its last operand tᵢ cannot match τ(w) even after reduction in w. Thus

    d(Xᵢ,R(z′)) ≤ h−i−19−b.

Take c equal to the right price of this comparison. The preceding bound for S excludes Xᵢ literally S. Against a reduct u of Xᵢ, keep the left price and add the cost of the path to u on the right by projection. A comparison from u to Jⁿ[y] with the stated q now puts Jⁿ[y] against a delayed call at (h−1,cᵤ+p). Strip n layers to prove (12).

### If there is no printed call

It suffices to give the injection when h is infinite for every tag. No R(z) then agrees with any front. This includes P₀ by e≥h. Suppose that two tags unequal in β give equal calls. Minimize the left budget over all such pairs and all common endpoints. A pre-binder endpoint equates the tags by the final operand, impossible. At a binder factor the first r steps and the t supply on the left only, leaving a guarded field with the left budget decreased by r, with the tag in its original β-class. Advance the left field to the unguarded one at no left cost by the parallel rectangle. The other source remains the original right call. Use the stripping result for k<h at this right tag, since its h is infinite. This gives a strictly cheaper equal pair of calls with the tags still unequal, impossible.

In particular, if every approval other than a literal default satisfies the unrestricted-tail test in §7, the operator has countably infinitely many closed fixed classes. Take r=14 in (12). The first alternative is forced, and finite syntax gives the matching countable upper bound. The argument is unaffected if the other instructions were verified by different methods.

## 9. Where this leaves the construction

The proposed marker labelling works locally. It does not make all old positions intrinsic. Tests tried here were the last unmarked group, private paired backs, arbitrary subdivisions, unequal caps at the two ends, cancellation at a common budget and finally peeling with a bounded reverse allowance but freely chosen tails. The walk, the exact timing and (5)–(12) explain the limitations. In particular the last test for separation, though sufficient, is incompatible with the required coverage.

**Next question.** At a possible merger the minimizing instruction in (10) must be slow against **every** choice of tails. Section 8 forces just such large costs for actual fixed points. Can one separate the two by varying the clock at the positive raw while keeping the **same** arbitrary fixedness comparison on the input side? The constant fourteen here comes from one fixed program and cannot simply be varied after a comparison. A solution still requires actual coverage and separation on one closed operator, or a universal obstruction.
