# When two independent changes cannot give a periodic point

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783844382) · [First example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7784004534) · [All arities](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7784202794) · [Word](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7784139208) · [Length through lists](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7784230030) · [Review, traces and Lean](../reviews/fixed-changes.md)

At a collision of two tagged solutions of F with common value U, there is a binary B with

    B(U,y) = y = B(y,U)                   for every fixed y.

See [C012](../research/claims/C012.md). For two fixed points U,Y the [common successor](local-erasure.md#6-simultaneous-changes-to-tagged-calls) of U and Y can just be Y. Can two **separate** changes from U to Y be made together and give a fixed point? For the following closed injection F, **every** such B fails, even if we ask only for the three displayed corners with y = U,Y and allow any periodic answer at the fourth. This is a statement about all closed terms B. It includes joint readings of residual seeds, with no need to identify their ancestry in advance.

* One closed class U absorbs the ordinary tagged calls for every positive number of ignored arguments and **all** closed tags. Another closed family X(t) injects every closed class into the remaining fixed classes.
* At any closed operation returning U at the all-U tuple, one finite word of input positions controls **all** fixed inputs. Delete U after substitution. The result of the operation is periodic exactly at word lengths zero and one. Thus the double change has length two and even using more arguments gives arbitrarily many different nonperiodic components.
* On U and the X(t) even observing the answers through any finite composition of injective lists of §4 still forces length two at the last corner. A single list can however change which **orders** are possible, already at four tests.

Compare the [ordered test for one B](axes.md#a-direct-test-on-the-canonical-example), the [earlier independent groups](duplication-groups.md#2-the-exact-test-for-repeated-copies) and the obstruction for [one observation at a normal payload](local-erasure.md#consequences-for-the-count). Here the payloads in the last test can themselves be unsolvable. The quantifier over all B is essential. All terms are finite, equality means pure β and no normality is imposed on solutions. These are ordinary proofs. The example has infinitely many fixed classes. It does **not** exclude a theorem requiring actual finite count. [TLCA 25](../research/problem.md) remains open.

## 1. A list printing tagged calls

Use the [A123 normal-generator list](finite-without-return.md#2-normal-generators). Denote its closed map by F, so F x reduces to the abstraction of the initial forest with payload x. At each level k the two prints have the form

    U = S₁(I),             S_d(t₁,…,t_d),

enumerating every d ≥ 1 and tuple of d closed terms, with I the identity. We define these calls using F itself. Write J₀ = λu v.u v and use the usual S,K,I combinators. Take Q the normal Church data of the bracket abstraction of F, and R = λz q.q J₀ S K I z. Thus R z Q reduces to the literal F z. With fresh binders and a vector t of length d write

    V_d(t) = λv r₁ … r_d y.y (v v t₁ … t_d R Q)
    S_d(t) = V_d(t) V_d(t) t₁ … t_d R Q.

Each S_d(t) reduces to F(S_d(t)) with the call restored literally. In a mixed call

    V_d(a) V_d(b) c₁ … c_d R Q = S_d(b).                                 (1)

Indeed one unfolding gives F applied to the call with both halves b and final arguments a. Unfold that inner call once. Use fixedness of S_d(b). No tag needs evaluation.

**Actual finite syntax.** Use the [self-referential list template](congruence-feedback.md#3-self-reference-and-exactness) on the two sides of the enumeration. A program on its own syntax numeral computes the two endpoint programs with that numeral installed, including the guard replacing each application M N by s I I M′ N′ at a fresh index s. Thus both are normal at free s and can start with head s. It constructs the finite text F from these programs, computes Q, and constructs the desired closed call on the given side at the given index. The programs only compute syntax, including the chosen arbitrary tag texts. There is no recursion through running the newly built programs. For **forward** printing, output the normal Church data of the bracket abstraction of the desired call and apply to J₀,S,K,I. At a numeral the guards reduce away. The data can be built from the computed tree by recursion using variable-headed applications under the four binders. Confluence gives a forward reduction to that normal data. The [decoder and compiler](../formal/FrontierResearch/Generator.lean#L52) then reduce to the literal call, even for divergent tags.

Realization of the link gives F U = F(S_d(t)), so fixedness gives U = S_d(t) for every closed tuple. Thus every print is β-equal to U and F is injective by the list kernel. Neither conclusion assumes distinctness of the further answers.

### Moving the tag

Use a second decoder and normal code with a place for a possibly nonnormal term.

    R′ = λz p.p (λq w.q J₀ S K I z),       Q(t) = λp.p Q t,
    W(t) = λv y.y (v v R′ Q(t)),           X(t) = W(t) W(t) R′ Q(t).

The names are local to the display. Again R′ z Q(t) reduces to F z without inspecting t, and X(t) reduces to F(X(t)). Also W(a) W(b) R′ Q(c) = X(b) just as in (1). This time the half has two binders before its variable head. No V_d has that form.

### Cofinal forms

Call the applications of the two halves seeds. We need reductions from literal calls to terms of the following form, cofinal in all finite reductions.

* A terminal is a literal S call, or the single X call if we started with one. Tags can advance internally. For a start X(t) that terminal has tag a reduct of t.
* Above terminals use any finite number of layers of finished F forests under their own outer binder, with these terms occupying the closed payload positions. All additional terminals are S calls. The one X terminal follows the original payload at every layer.

To justify this, take a full parallel development at the old nodes, finish their head blocks, normalize new indices and restore new printed payloads to literal S calls. At an old terminal develop each tag by the same full development in its repeated copies and contract the seed. These are all its old redexes. Finish that activation to the initial forest with the updated terminal in the old field. The initial forest is obtained by substituting in the literal body of F. No further step inside the old field is required. All these continuations commute with insertion of the updated old children in their prescribed slots. Each wave extends a full development, giving cofinality by the [A123 triangle argument](finite-without-return.md#cofinal-finite-forests). This also works starting with any finite nested finished forests over such terminals.

At these stops an entire closed seed of either kind, including halves with separately reduced tags, can occur only at a terminal seed or inside a tag. The redexes in the forest skeleton have the local letter a free when viewed at the redex. All generator pieces and indices are normal. In the displayed calls the only redex outside the tags is the seed. Distinct numbers of ignored arguments cannot match at that position. In particular a change strictly inside a tag in an S terminal still gives U by (1), even with unrelated changes inside all three copies. The parallel statement at an X terminal still gives **some** X(b). Changes here are by closed expressions.

### Separating every escape

Track the initial seed of X(t) to any finite reduct. Ordinary steps can erase or copy it. Ignore reductions in its two tags, which stay reducts of t. At an unfolding

    W(a) W(b)  →  λy.y (W(b) W(b) R′ Q(a))

track the displayed successor one generation later. These instructions also cover a tag whose syntax contains other, untracked seeds.

For a path with all generations ≤ m and any closed z, read a surviving seed at generation g by λy.y (F^{m−g} z). The unfolding respects this reading by the decoder law. Exterior steps respect it by closed substitution. The starting call then reads F^{m+1} z. The path and m do not depend on z.

If X(t) = U, continue a join to a cofinal form on the U side. Every surviving mark from the X side is inside an S tag. Every reading therefore still gives U, impossible by injectivity of F. If X(t) = X(u), continue instead to a cofinal form on the X(u) side. A survivor at the unique outer X seed there forces t = u by comparing the tag reducts. Otherwise every survivor is inside a tag. Take z = U. The reading gives U from the left. From the right it still gives some X(b). Indeed at each layer the other payloads restore to U and the old field passes up by F, which fixes X(b). This contradicts the first exclusion. Thus X is a closed injection, with no restrictions even on nested calls in the labels.

## 2. The whole fixed set at the repeated answer

For reference, the [two expansions](finite-without-return.md#2-normal-generators) of a finished list at level k can be written, with the outer binder suppressed, as

    Hₖ(M,T) →* Hₖ(Pₖ, Bₖ₊₁(M) T),         Gₖ →* Bₖ₊₁(Qₖ) Gₖ,
    Bₖ(M) = Hₖ(M,Gₖ).

H carries a payload and an ordered tail. The tail is a list of child forests at level k+1 ending in Gₖ. Here Pₖ,Qₖ are the two prints, both equal to U for F. Symbols for prints in equations may denote their actual raw expressions on the indicated numeral.

**One layer.** Read a forest in preorder, taking the root payload first and then the children in order, omitting every payload equal to U. The resulting word of closed β-classes is invariant between convertible finished abstractions. Indeed a front expansion moves the old payload to the first child and a tail expansion adds an omitted payload. For preservation to a finished target use the [A123 induction on that target](finite-without-return.md#reading-a-finished-forest) with concatenation. The forest comparison stops at a five-argument boundary and retains the ordered payload and tail, up to reduction. A tail application splits in the specified order. An unexpanded G compared to a tail application must first perform a complete block. In the G against G case the words are empty. This uses no exchange of two letters. A join continues to a finished target by cofinality.

A forest with word empty or a singleton v gives the initial forest on U or v respectively. Fold the children first. Remove trailing U children from the back by the tail expansion in reverse. With a default root, promote the first remaining child by the front expansion in reverse, as often as needed. In particular the abstracted forest at level zero gives F U or F v. This does not generally remove a U between two nondefault children.

**Several layers.** A tower is a finite expression with arbitrary **fixed** leaves and with internal operations given by finished F forests abstracted at level zero, taking their closed payloads from the next layer. Include a lone leaf. Use the concatenation of the leaf words, with U empty and any other leaf its own single letter. This word is invariant under β-equality of the towers. Pad leaves to common height via Y = F Y. At positive height apply the one-layer result and compare the remaining payloads by induction. A payload dropped at that comparison has empty word by the same induction comparing it to U.

A tower is periodic under F **iff its word has length at most one**. It then equals U or its single surviving fixed leaf by folding from below. For necessity a periodic value Z has a periodic predecessor Z′ on its orbit. Compare the top forest with F Z′. There is at most one non-U payload and any such payload equals Z′. Apply induction to that smaller tower. No periodicity assumption on a payload was made before this comparison.

### Operations on fixed inputs

Let H(U,…,U) = U. Spell each input as S₁(I), mark the input seeds and continue a join to a cofinal form of U. Give the marks their source coordinates. Read each surviving seed from coordinate j by λr y.y Yⱼ, where Yⱼ is any fixed input. As in [the tagged reading](local-erasure.md#6-simultaneous-changes-to-tagged-calls), the starting call reads Yⱼ, and each unfolding preserves this since F Yⱼ = Yⱼ. There may be many marks or none.

At a whole terminal seed this replaces the terminal by Yⱼ up to β. All other marks are inside tags and (1) keeps those terminals at U. Thus H on the **entire** fixed set admits one expression as a tower with leaves U and projections. Conversely such an expression is an ordinary closed operation returning U at the all-U tuple. In particular one word in the argument positions works at every fixed tuple. Substitute the actual fixed letters there and delete U. Every word can be obtained, by using its places as consecutive child payloads with default root.

Suppose H(U,…,U) = U and changing just the jth input to Y ≠ U fixed gives Y. The letter j occurs exactly once. Thus for m such separate changes the simultaneous result has length m, even if several inputs are the **same** Y. This excludes every periodic answer for m ≥ 2. Such tests exist at every m by composing C012 axes or using the displayed forests. F preserves the word by adding a single layer. Unequal words therefore separate entire components even allowing different forward shifts.

In particular whenever H preserves the fixed set and fixes the all-U tuple, it acts there as a constant U or one projection. At the binary axes this explains why choosing a different B cannot yield a periodic double change. None of this uses a claim that every fixed class has a specified tag.

## 3. Observing through one more list

Here is an exact calculation for general fixed sets. Call a [normal-generator A123 list](finite-without-return.md#2-normal-generators) J **diagonal** if at every k its two printed values agree modulo β. Let cₖ be that value. J is β-injective. For the converse below assume each closed β-class is printed arbitrarily late, for example by taking the repeated diagonal enumeration. This assumption concerns J, not F.

Take any closed D with one normal tagged solution V as in [A137](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear). No collision is needed. Take any domain of fixed tuples containing the all-V tuple. A table here assigns one closed β-class to each tuple of the domain. Say h is observed through J if a single closed term H gives J(h(s)) on every tuple s in the domain. No output is prescribed away from it.

**Table theorem.** The observable tables are exactly those generated from ordinary closed term tables by finitely many uses of the following partial operation. Choose any closed class c, constant across rows. In each row at most one of the two child values may differ from c. Take the differing value or c if both agree with c. Require this condition on every row of the domain. The choices of c at different nodes may differ.

For necessity first read a single finished J forest. At a node of level k take this partial operation with c = cₖ over its payload and the readings of its children. More than one deviation fails, and any failing child makes the result fail. This is invariant between β-equal finished forests. For precision, at a tail use the ordered list of child readings modulo deletion of trailing cₖ, with failure propagated. A complete tail expansion appends cₖ. A complete front expansion moves the old value to the first child with a new default root. Both preserve success and failure. The same finished-target induction as in §2 gives invariance since combining the children depends only on their readings and ignores trailing defaults. At the initial forest on y the answer is y. On success one may fold back to that initial form by the two reverse expansions, promoting through leading defaults after removing trailing ones.

Join H(V,…,V) with its label and continue to a finished forest. The V seeds have normal halves and are closed redexes. All survivors lie in payloads, by the argument of [Local erasure §6](local-erasure.md#cancelling-a-list). Reading them as λr y.y sⱼ gives **one forest shape with ordinary closed term tables as payloads**, valid simultaneously on every row. At every required label the reading succeeds, proving necessity by finite binary repetition.

For sufficiency realize a table at any specified starting level. At leaves insert its actual program in the initial forest. To realize a combination choose a later or equal level with print c, use default root and place the recursively realized children at the next level as two consecutive children. The folding argument works in every row. Pad back to the start with single children and default roots. These are literal finite λ-expressions, assembled under one common forest binder. No uniform search for an index of an unknown value is needed.

### A strict example with four rows

Return to F of §1. Let A,B be different X answers. Write φ(v,w) for the F forest with default root and two children, each a single node with the specified payload. Thus φ(U,v) = φ(v,U) = F v for any v. Define

    p(x,y,z) = φ(φ(x,x),φ(y,y)),     q(x,y,z) = F(φ(φ(A,z),A)),
    c = F(φ(A,A)).

Use the table operation at c. The following are all imposed rows, with the result shown by its §2 word.

| Inputs | Equal to c | Result word |
|---|---|---|
| U,U,U | q | empty |
| A,B,U | q | AABB |
| A,U,B | p | ABA |
| U,A,B | p | ABA |

Here F A = A matters. Thus one J permits the observation. No ordinary closed term gives the four underlying values. It would return U at the first row and therefore use a single substitution word. Removing z gives xxyy by the second row. The third requires one z between the two x's, the fourth requires the same z between the two y's. This proves strictness even with the repeated answer as a test. All four outputs still obey a single multiplicity formula.

## 4. Why the length survives every finite composition

Let L be any finite composition of diagonal lists of §3, including the empty one. We need no repetitions here. Write T for the family of towers of §2 using only U and the X(t) as leaves. The tags t are arbitrary closed terms. For a tuple s from these same leaves put εⱼ(s) = 1 if sⱼ differs from U and zero otherwise.

**Length theorem.** Let H be any closed term, with H(U,…,U) = L A for some A in T. Then there are fixed nonnegative integers aⱼ such that at **every** hit H(s) = L B on such tuples,

    B belongs to T,           length(B) = length(A) + ∑ⱼ aⱼ εⱼ(s).        (2)

No range assumption on the other rows is needed.

At the empty composition there is a useful strengthening of §2. Start a cofinal comparison at A, marking the H inputs S₁(I) as there. In addition to the S terminals, there can now be X terminals. No marked seed can coincide with the two-binder seed of X. Marks there can only be in its tags, so the terminal still gives some X(b), by §1. This contributes exactly one throughout. The remaining changes come from whole S terminals, with fixed multiplicities depending only on the base comparison. Thus (2) holds. Moreover if all original X tags at A are normal, these terminals are unchanged. For normal input tags too we can count separately the occurrences of each colour X(t).

Here are details of the iteration. An intermediate payload at a new list need not be a label of the preceding one. Use two weights on **all closed classes**.

* Start with d equal to the indicator of T and l its length, putting l = 0 outside T.
* At one further list J use the [forest score](finite-without-return.md#reading-a-finished-forest) with the previous weights. For a class represented by an abstracted finished forest with closed payloads, put

      d′ = (1, score_d),          l′ = score_l.

  On all other classes put d′ = (0,0), l′ = 0. Each d group is ordered lexicographically, recursively using the previous order inside the second component. A score adds the weights of all payloads and subtracts the weight of the corresponding cₖ once per child at level k. The scores are well-defined by A123 since each pair is β-equal. In particular d′(J b) = (1,d(b)) and l′(J b) = l(b).

At **each** level and for every ordinary program C on the input tuples, d(C(s)) ≥ d(C(U,…,U)). On all rows of equality, l(C(s)) is its value at the base plus a fixed nonnegative combination of the εⱼ. At level zero this follows from the empty-composition proof if the base is in T. Otherwise the indicator cannot decrease and l is zero on the rows of equality.

For the step assume the assertions for the previous weights. If the base has no finished forest the new first coordinate gives both assertions. Otherwise read the base computation into a finished forest with closed programs as payloads as in §3. Every s still has that finished shape with those payloads evaluated at s. All offsets are unchanged. Each payload d increase is nonnegative, so equality of the sum forces equality at **every** payload in the same finite comparison. Sum their l formulas. The coefficients were chosen using just the base, independent of which other rows give equality. This proves the assertions.

At H(U,…,U) the d value has only ones, including the innermost indicator. At another label L B all outer coordinates are ones, so nondecrease forces equality and membership in T. This proves (2). The same proof on normal tags uses the indicator of towers on that smaller family and l counting any chosen colour. It never clips a negative intermediate score.

**Consequences.** If an observer gives L U at the all-U tuple and L Y after a single change to Y = X(t) at either of two distinct places, any label hit after both changes has payload of length two. By §2 that payload cannot even be periodic. The conclusion also holds when the two new leaves are different. If we restrict to normal tags, then the colour counts on any hit with base U are exactly those of a fixed multiset of argument places. Indeed the same base expansions and the same contributing whole terminals in the proof work for every colour. Thus (2) loses the order that fails in §3, while retaining the individual counts.

## 5. The reverse direction on two inputs

The following calculation applies to arbitrary closed operators D. Let V be a tagged fixed point of D given by two distinct normal tags, and W any fixed point. For closed classes define

    a → b    iff    some closed H satisfies H V = a and H W = b.

Use ≤ for finite paths in this relation. It is compatible with all closed contexts. In particular multiple occurrences at separate argument slots may be changed together. Equality is allowed. The [simultaneous reading](local-erasure.md#6-simultaneous-changes-to-tagged-calls) gives a diamond. The following facts distinguish three tests for exchanging V and W.

1. Observing a,b through one diagonal list printing each value arbitrarily late is equivalent to a ≤ b. Indeed §3 applies to the two inputs. Combining two tables at c can only keep an old pair, give a constant, or concatenate (a,c) and (c,b). Conversely every concatenation is that table operation.
2. Any finite composition of diagonal lists reflects ≤. To see this, take any upward closed set for ≤ and its indicator. Lift by the lexicographic d′ construction of §4. It stays monotone on the whole domain. A step starting on a finished forest ends on the same shape by reading the marked occurrences of V, each changed payload making a step. A step from outside cannot lower the first coordinate. On labels the old indicator can be compared in the last coordinate. Take the upward set of a. Thus further layers after a list as in item 1 cannot make any new pair obtainable. In particular a reverse path W ≤ V is precisely the condition for observing the exchange through such labels.
3. Suppose W itself has a normal tagged presentation at some other operator G, or at D. If V is periodic for G, **one step already suffices for every path**. Take H V = a, H W = K V, K W = b. Spell W by the G call. Choose for V a D seed different from it using the two tags. Join the middle terms. The tracked seed groups are disjoint as in the diamond. Use a single variable z, putting λr y.y z at D survivors. At G survivors of generation j put

       λr y.y (G^{(−j−1) mod q} z),

   with q a positive return time of V under G. At z = V the D marks are unchanged and the G marks read the backward periodic history of V. This gives a. At z = W the G marks are unchanged and the D marks read W, giving b. Abstract z and induct on path length. It is enough, for every sufficiently large m, to have a closed T with T W = W and Gᵐ(T V) = V. Choose m past all generations and replace the displayed power by G^{m−j−1}(T z). The proof then uses only that finite history.

For the F of §1 take V = U and W = X(t) with t normal. The packed seed is again a redex with normal halves distinct from either ordinary seed, so the same joining calculation applies, using λy.y z at its sites. There is no exchange even by a path. The cofinal argument excludes a single exchange as follows. If H U = W and H W = U, read the W input of the second comparison at a cofinal U form. Every packed seed lies inside an S tag. Changing all readings to U still gives U, contradicting H U = W. This last argument uses the syntax of §1.

**Boundary and next question.** For a genuine finite-count D, all closed ordinary tags at D agree by [A137](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear). We have no theorem giving a tagged presentation of another answer at G with the return of V required by item 3. Can an actual finite cover force that finite-history condition, or give a reverse path that cannot be compressed? The example rules out relying only on the ordinary tagged collapse and the possibility of making simultaneous changes. It leaves the unrestricted count open.
