# One exceptional solution and prescribed answers

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7775717516) · [Isolation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7775881679) · [Shield](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7776043869) · [Depth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7776329105) · [Checks](../reviews/prescribed-outputs.md)

Can the [decision after separation](gate-intervals.md#5-a-decision-on-all-fixed-inputs) be used on a larger promise where separation is easy? Yes, subject to the earlier gate arguments. For a single list there is a computable sequence of individually recognizable classes with a **joint inverse and a default** on the promise. A closed program returning **prescribed** keys on two sides would give any desired positive finite count. There are serious restrictions even for divergent keys.

* Every nonconstant closed program with finite image on the promise must have arbitrarily deep nests of divergent stages at **every** output, on every cofinal set of reducts. This holds for the bare list.
* For any two proposed distinct keys, variants of the list make their use as answers impossible, even though the first projection still gives the key. In these variants every closed program of finite image on the promise meeting a specified block gives **exactly one** fixed class in the construction.

These are ordinary results. The depth and congruence obstructions are independent of the gate and decision claims. The [original count](../research/problem.md) is **open**.

## 1. A single list for all keys

Work in finite untyped λβ, with Church pairs ⟨u,v⟩ = λs.s u v. All programs and keys are closed. Equality is β alone. A zero has no abstraction reduct. Fix any nonempty computably enumerable β-saturated set W of keys, a member B and a nonmember A. The simplest W is [B]. Use the list J from [A123 §2](finite-without-return.md#2-normal-generators). Write

    D(t) = t,                 or D(t) = z t with z a fixed closed zero,
    H_b[x] = ⟨b,D(J x)⟩,     R_b = {x closed | x = H_b[x]},    R = ⋃_b R_b,
    S_b = Y (λx.H_b[x]),     F x = ⟨L x,D(J x)⟩.

Here Y is a fixed-point combinator. Each element of R has a unique key up to β by the first projection. An F-fixed point must be in R and its key must equal L x. Conversely these conditions suffice. No property of L on the complement of R is needed.

Print a single block, linking **every** x in R_b with b in W to S_B. Take all trials for a closed b, its membership, a closed x and a proof x = H_b[x]. Invalid trials give the pair S_B,S_B. Given a program index for such a total trial function the normal generators and J are effective finite syntax. The program specifying its trials can therefore refer to this syntax using the recursion theorem on indices, as in [§14 at 17d16f1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md). Computing a trial only constructs terms and checks finite witnesses. It never runs the constructed J. In particular this does not require taking the syntax of an argument inside λ-calculus.

Realization of each link gives J x = J S_B throughout these rows. Hence R_b is a singleton for b in W, since its members all equal ⟨b,D(J S_B)⟩. This includes divergent b. The rows at different keys are disjoint. For W = [B] all the resulting links are actually β identities. The list still changes the fixedness problem.

## 2. What would suffice

For k ≥ 1 take distinct classes P₁,…,Pₖ in R_A. Suppose a single closed L satisfies

    L x = A   on their union,
    L x = B   on the rest of R.                                       (1)

Then F has exactly k+1 fixed classes, the k marked classes and S_B. Indeed L has the correct key at all these points. At every other fixed point the key would have to be B, whose only solution is S_B. Distinctness of S_B uses the key, independently of any analysis of J. With no marks L constant B gives one.

Section 5 supplies such marks with computably enumerable saturated sides. A [list classifier](../research/claims/C021.md) can therefore take one value on each side, with those two values different. For example link each side into its own block using anchors from that side. This does **not** prescribe the values. Substituting them as new keys changes the hypotheses. The question is whether (1) itself can be realized for some actual choice of J, A and B.

## 3. The depth of the answers

Use the bare field first. Write J x = λa.Z(a,x). The open body Z has infinite weak-head reduction with both variables free, by the five-step cycle of the stage in A123. Substitution for either variable therefore preserves the whole infinite head run. For a term V let h(V) be the largest number, along one syntax path, of nested subterms that are reducts of instances Z(u,v) for arbitrary terms u,v. Count the root when applicable. Variables in surrounding scopes are held free in each such subterm. Counting all subterms without weak-head forms instead gives a weaker necessary condition.

**Lemma.** Suppose M,N are closed. Say that M passes test n towards N if for every context T, possibly open and using its argument repeatedly,

    T[M] →* V and h(V) < n    imply    V = T[N].                        (2)

All terms pass test zero. Contexts on both entries preserve each test by composition. If M passes test n towards N then λa.Z(a,M) passes test n+1 towards λa.Z(a,N).

**Proof.** Freeze each displayed Z(a,M) in the initial expression under its λa as an opaque node χ(a). Its argument records the parameter in scope. Replay the exterior reductions, allowing ordinary substitution into these parameters. At every stage the actual term is obtained by replacing the outermost χ(u) nodes by individual reducts of Z(u_M,M), where u_M expands all nested nodes in u with the original filling. To see this, a reduction inside a recorded reduct only extends its path. At an exterior contraction no such reduct can act as the binder, since it has infinite weak-head reduction. Ordinary substitution into its free parameters preserves its reducing path. An argument with internal reductions already done may be inserted too, since one may reduce its copies in the expanded parameter before replaying that path. This proves the assertion by induction, allowing nesting, duplication and erasure. The exterior computation also runs with N at all marks.

For any outermost survivor W′ in V, its source Z(u_M,M) has the same deterministic weak-head steps as Z at free variables. Factor its path to W′ by [weak-head factorization](../research/claims/C019.md). It stops at a pending redex with spine (λv.C) D₁ … Dᵣ, r positive. The restricted suffix reduces the body and the operands separately. The head prefix before that suffix works for the new filling too, since it is a prefix of the open computation. Thus C and all Dᵢ are contexts in M, with precisely the replacements by N obtained by changing the filling throughout. Rename binders freshly and keep v free for the body.

The root of W′ contributes one to h. Hence the final body and each final operand have height less than n. If n = 0 no survivor was possible. Otherwise (2) on each component shows W′ equals the new expansion Z(u_N,N). Reassemble the whole term. This proves the lemma.

**Consequence.** If x,y belong to the same row and L x ≠ L y, then for every n, L x has a reduct **all of whose further reducts** have h at least n. Likewise for L y. Apply the lemma n times to the literal H_bⁿ[x], H_bⁿ[y]. The pair context and the optional fixed mask preserve the test. The outputs on these iterates have the original values by fixedness in the row. Join L x to L(H_bⁿ[x]). No further reduct of this join can have h below n by (2). Reverse the roles to finish. It would be incorrect simply to replace the source of a forward reduction in (2) by a convertible term.

One can even count just the instances with v equal to x by β on the first side. In each use of the lemma the inner literal iterate of x equals x, also after instantiation of the surrounding parameters. The height function for this version stays the same through the induction.

If L has finite image on R, then b ↦ L S_b is constant by [finite range](../formal/FrontierResearch/DemandedSeeds/Collision.lean). Write c for the answer. If a different value occurs, compare to the selected solution in its row. This gives the stated depth requirement for that value and c, hence for **all** answers. Cofinality means that every reduct can be further reduced into the proposed set. The obstruction excludes normal forms and, for example, Ω = (λu.u u)(λu.u u), whose only reduct is itself. It gives no obstruction when every answer meets all these unbounded depth requirements.

## 4. A choice of list ruling out the prescribed answers

For **any** distinct closed A and B use [A100](../formal/FrontierResearch/AxisWeight/Guard.lean#L27) to choose a zero z for which every equation z = t alone leaves A and B distinct in the generated [closed applicative congruence](../formal/FrontierResearch/Equations.lean). Fix t = λv.I for the masked field. Write ≡ for this auxiliary congruence including β. Choose W = {b | b ≡ B}, a computably enumerable set by finite derivations. This choice is made before constructing J. Distinctness of A and B holds also in β. The auxiliary equation is **never** used to identify fixed classes.

For any two members x,y of one row, x ≡ y. Indeed each equals its row expression in β, and z(J x) ≡ I ≡ z(J y). In particular (1) fails by comparing a mark to a nonmark of R_A, which exists by §5. More generally take any closed L with finite image on R, and c = L S_b independent of b as in §3. Then

    L x ≡ L S_b = c       whenever x belongs to R_b.

So if any one value belongs to W, they all do. Every fixed x must now have key b = L x in W. Hence x = S_b, b = c and x = S_c **in β**. Conversely S_c is fixed. This proves the exact count one in this case.

**Exposed variant.** Use D(t) = t, t in the auxiliary equation replaced by I, and the corresponding new W. Add a separate list block z u linked to z I for every closed u. These are zeros. None is a solution of any row because every solution has a binder reduct. In the new auxiliary congruence J x ≡ J(z x) = J(z I) ≡ J y for all x,y by realization. The same conclusions follow. The additional prints leave the row kernel unchanged in the following sense. On the solutions of the resulting rows, J identifies the W solutions and is otherwise injective with no other identifications, just as for the first list. There is no claim that changing the literal list leaves the set of solutions itself unchanged.

## 5. Deciding isolated classes on the union of rows

This part uses the ordered histories (219), descent (224) and normal gate (226)–(227) of [§§92–94 at 17d16f1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#94-forcing-the-entire-program-and-a-copy-of-the-fixed-point), as well as the [forward cut](labelled-cut.md#2-direction-of-the-cut-comparison) and [interval argument](gate-intervals.md#1-noncrossing-without-a-normal-form). It needs only one direction, the second field. We give the changes of hypotheses explicitly. This is conditional on the underlying gate and projection lemmas. There is no use of the disputed exhaustion of the two-field operator.

**What an input can contain.** Expose the pair, remove the mask when present and finish the second field as a binder over a forest of [A123](finite-without-return.md#reading-a-finished-forest). Take one payload inside a wrapper a T. Terms may be open inside the expression. Use conversion with all surrounding names kept free. For x in R_b with b outside W there is exactly one payload equal to x, and all others are equal to printed ends. For b in W all are in the W rows or in the optional zero block, up to conversion.

Indeed compare with the literal row, using confluence and [transport of old wrappers](printer-prefix.md#1-a-list-with-an-arbitrary-stream). At the optional mask, an application of z cannot contract at its root, so its two children reduce separately. In a finished comparison accept only a mask whose operator equals z. At the forest all old wrappers survive individually, with only internal reductions on their payloads, while complete head blocks add prints. Equivalently use (2) of A123 for the indicator of **each** class outside the printed blocks. All offsets vanish. The same proof works for open payloads because the wrapper head stays free and the normal generators and indices are unchanged. This gives the stated multiplicities and proves the claim about the kernel in §4. Here a finished comparison may require the designated numeral index at each position. The early stops below include independent paths to these finished forms.

**Gates.** Take a literal program reducing to λx.H_A[x] with the actual syntax installed. Allow any number of outer applications of I as padding. Translate to σ,κ by bracket abstraction with no η rule, σ = λu v w.u w (v w), κ = λu v.u. One can use [v](M N) = σ ([v]M) ([v]N), [v]v = σ κ κ and [v]d = κ d at any other leaf, or the κ rule also on closed subtrees. Reducing this code to the literal abstraction works under binders, leaving pre-existing redexes alone. Replace every combinator leaf d by p d, obtaining C(p). Use fresh variables and

    U = λc.c I I I,     Q = λe.e I e,
    E = λp r.C(p) (p (r U I) Q r),             P = Q E.

Both halves are normal. At p = I the tree gives the program. At p = U it reduces to I since both U σ and U κ reduce to I. The opening P → E I E →* C(I) (I (E U I) Q E) →* C(I) P →* H_A[P] has literal child P, by (227). In particular P lies in R_A. Construction of a gate uses the actual spelling of the key. It need not respect conversion of that spelling.

A display consists of finitely many such second-field descents by forward reduction and a final reduction to literal P. Depth zero is allowed. Starting from a row solution, a display forces equality to P. At the terminal this is immediate. At a preceding step no auxiliary can supply that class, since its key is in W or it has no binder reduct. Work backwards through the selected inputs. Conversely **every** spelling equal to P has a display. Project the zero-depth display at P through a join, completing an opening by (227) whenever its protected terminal is consumed. The intact wrapper and the mask operand allow these completions independently. Prepend the path from the spelling to the join. These uses of exposure do not require testing whether b is outside W.

**One bound for all matching gates.** At the promised spelling x obtain some b and a join

    x →* T ←* H_b³[x].

Use literal pair layers and keep the field applications visible, with J expanded to the binder over its initial forest. The join exists by the row equation. Give every node of x a different number, use (219) along the left path and let K be at least one and at least the recursive size of every contracted binder word there. For **every** gate P above matching x,

    number of syntax nodes of P ≤ 2K+2.                                 (3)

Indeed let d be minimum display depth at x. Any display from T has depth at least d+3. The literal layers on the right cannot become the terminal at their roots. At each layer the only possible continuation is a reduct of its original input, since the added prints are excluded. Thus projecting a minimum display through the left path requires at least three openings, in particular the first two readings of the Q binder. By (219) the readings are binder words from the supplied path. The coverage calculation in §94 includes **all sites** of the displayed gate except its outer application and the last application in e I e. Each site contributes a nonempty word in the initial numbers. Coverage counts the site occurrences including any repetitions of those numbers, by substitution into the two words computed on distinctly numbered gate sites. This gives (3), independently of the program size. It also bounds each active history by K.

**Decision for one literal gate.** Use [the bounded repair and comparison](gate-intervals.md#3-the-endpoint-problem-and-the-bounded-repair) with a one-letter direction sequence. More explicitly, on a row outside W obtain x →* a finished layer with designated payload u and x →* u. Join with the literal row and complete the layer, retaining the old input. All other slots have conversions to prints. These data can be searched for positively. Run the positive test b in W in parallel, returning no on success. For safety also require an actual display on any acceptance.

At u compute K as above using its own three-layer join. For a match (224) gives the bound L equal to the number of active sites times K plus the fixed gate preparation length in (227). In at most L steps there is a spelling V with a display of length l at most one over the minimum at u, whose terminal travels from a specified literal closed P in V. Compare the same continuation from u on the two supplied paths. In a common additively labelled completion the selected slots coincide along their common length by uniqueness. For the path through l+1 levels put width one on each edge from selected wrapper to payload, zero elsewhere. At V the widths on the path to the closed occurrence sum to l and the two copies of that partition are shifted by one. The shorter path's extra width is inside the closed box. By [noncrossing](gate-intervals.md#4-reading-a-bound-at-the-repaired-spelling) each interval has width at most one. Hence the maximum right depth among the finitely many ≤ L step reducts of u bounds the required display depth. This application needs just one shift. The old requirement to visit two different fields was to exclude prints belonging to other directions.

Use the [bounded root test](gate-intervals.md#5-a-decision-on-all-fixed-inputs) at each visited spelling with its own three-layer join. It searches through the bracket bound, then checks naked head stops (λe.M) E by running M at free e to its first weak head. The runs terminate since the installed spelling has a pair reduct. On failure descend to the early payload with the remaining budget. The early walk is the same [five and three argument walk](labelled-cut.md#2-direction-of-the-cut-comparison) at the stage and tail, with independent completions to the specified wrappers. A123 has normal generators. A selected nonempty tail has no weak-head form and cannot be a stage, since the operator of the former has no binder reduct and the immediate operator of the latter has one. Thus the exclusions for whole marked operands in that walk apply. With the mask there is one extra early stop. Search the weak-head path of the second field for an application whose operator is convertible to z and whose operand is convertible to J x, by dovetailing proofs. Factorization against a completed mask gives such a stop. Once the operator is in this zero class all further weak-head steps there are internal to the operator, leaving the operand unchanged. In any competing completion with this mask its operand is therefore a reduct of the same early operand. All this takes place under the pair head with surrounding names kept free.

Outside W the old slot equals x at every step, and it can be identified positively by a conversion. Early inputs admit the same comparisons even when open. At a positive instance the forward cut ensures that a competing display after a failed root test continues by a reduct of this input. At a negative instance no actual display is possible. This proves termination and correctness on the promise without a decision of the promise itself.

**Joint test.** Choose successively larger padded gates in R_A. At each step exceed (3) computed at each of the preceding gates as well as all their sizes. The increasing sizes are effectively attainable since the SK application tree retains each padding. No new gate can equal an older one. Given any promised input, compute (3) once and test all members of the sequence up to that size. Return the matching index or a default if none. Although the bound can vary by spelling, the answer is invariant on R. This proves the joint claim. Repeating at any specified key outside W gives infinitely many classes there.

## 6. Which feedback choices remain?

Every closed family h ↦ X(h) with range in R gives a constant answer L(X(h)) when L has finite image on R. In particular take

    X(h) = Y (λx.⟨h x,D(J x)⟩).

At constant h = λu.B this is the unique B solution, forcing answer B in (1). Even the choice h = L cannot yield a marked point. This argument keeps J fixed even if a program for L was used to construct J.

A stronger restriction for W = [B] does not require a closed family. No partial computable selector defined at least off B and returning a member of R_b there can be required to hit a particular isolated gate at **every spelling** of A. Compose it with the test for this gate. Make a waiting closed U which searches for a first bit on either U I or U κ. On yes it becomes λv.A′ with A′ different from A,B. On no it becomes λv.A. This uses the usual self-referential search as in [A101](one-context.md#1-a-local-test-equivalent-to-both-laws). If nothing arrives U is a zero, so U I and U κ are distinct by zero cancellation. One is off B, forcing an answer. But now the probe giving that answer is off B and its answer is wrong. In particular the effective gate construction itself cannot be an invariant selector of a marked class.

The next question is whether the bare list admits a closed L satisfying (1) with both answers having the necessary unbounded nests. Choosing the answers by applying a fresh classifier to the same promise requires a separate proof that the two new keys stay distinct after rebuilding J and the test.
