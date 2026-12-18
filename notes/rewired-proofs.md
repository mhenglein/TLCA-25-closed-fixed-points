# Reading an arity from any proof of X = Ω X

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7838703425) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7838764030) · [Bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7838789934) · [Inside one arity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7838868319) · [All inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839108323) · [Checks](../reviews/rewired-proofs.md)

Take Ω = δ δ with δ = λx.x x. There is a partial computable β-invariant on **all** closed X with X = Ω X. Its outcomes are the natural numbers and a separate outside value. In particular membership in the single class

    D D,                         D = λd.Ω(d d)

is decidable on this promise. The other arities contain a copy of the entire fixed-point problem. In arity one, fixing just the syntax of a recurring binder up to β can give exactly the fixed count of **any** prescribed G.

These facts limit two approaches. One cannot connect the elementary changes of arity by changing the proofs along a chain of arbitrary parametrized fixed solutions of Ω. Conversely, even a computable arity cannot vary in observations of a hypothetical finite fixed set. When a displayed arity occurs throughout a finite set of observations, we can recover the binder and the stored fixed state there by closed λ-terms. Outside that setting even two values can prevent recovery.

All arguments concern finite untyped terms under pure β, including divergent terms. No η is used. This is an ordinary proof. **TLCA 25 is open.**

## 1. The test and the obstruction

For k ≥ 0 use the following two forms, up to bound names. A bar denotes a list of k arguments. Each Uᵢ and Vᵢ is arbitrary syntax in its local scope. Different slots can have different entries.

    A = λd.Ω(d Ū d),             B = λt₁ … tₖ d.Ω(d V̄ d).

Call A B ready. A **display** at arity k and depth j is a reduction to Ωʲ(A B), where Ωʲ means j successive applications of Ω. The test reports k if any such display exists and the outside value otherwise. It only requires the input X and the promise X = Ω X. One may search for an ordinary finite proof.

This is the following obstruction to varying [the internal calls of a proof](proof-components.md#1-what-can-be-changed). In D D, add k dummy binders to each half and pass k closed terms before the operand at each self call, including at the root. More explicitly put

    Bₖ = λt₁ … tₖ d.Ω(d I … I d),      Xₖ = Bₖ I … I Bₖ

with I = λx.x and k copies at each list. Then Xₖ →* Ω Xₖ and Xₖ passes at k. Each change is allowed by matching the encoding λf t₁ … tₖ.f with the decoder λz a.z I … I a at the self-application and binder of D, leaving Ω unchanged. Yet even a finite chain of arbitrary closed programs p, each with p t fixed by Ω at all closed t, cannot take Xᵢ to Xⱼ for i ≠ j. Allow changes of proof and β-conversion at each move. Composing the test with p gives a total computable invariant of all closed terms, hence a constant by [precompleteness](../research/approaches/A019.md#a-general-waiting-argument). In brief, a program could otherwise wait for the label of its own code and return a term with a different label.

### Further reduction

In a ready term, apart from changes in the entries and self-steps of Ω, the only step is the opening

    A B → Ω(B Ū[B/d] B).

The new pending application has k preliminary steps before it becomes ready again. After i < k preliminary steps its head has k−i+1 binders and exactly that many operands, with B last. Each consumed entry affects only the new entries. Even if all copies of B reduce independently, the final B is preserved up to reduction. This follows by direct substitution under the unconsumed binders.

A pending tail cannot be Ω W since its operator still reaches a binder. It cannot be ready before all preliminary steps since the immediate operator is then an application. A ready term reveals k at the right binder, including k = 0 since Ω is an application. Complete any partial supplies before reading. Confluence now proves uniqueness of k and β-invariance of existence, including on open inputs. This does not yet decide absence.

For the outside value take P = λd t.Ω(d d t) and P P Ω. It unfolds to Ω(P P Ω). On a head prefix before that output the final operand is Ω, which cannot become a binder. A display of positive depth must therefore use the two head steps, then give a shorter display at the same input, impossible. This last inference also follows from the descent below.

## 2. Testing the next call without deciding divergence

Suppose an expression M, after some simultaneous substitution and supply of a finite list of arguments, is Ω-fixed. Then **one** of the following shapes is reachable by ordinary reduction of M before substitution and supply

    a binder,          a variable head with any spine,          Ω,          Ω W.

They are mutually exclusive by confluence. Hence one can decide which occurs by positive search. All the open tests below are made with this promise.

**Proof.** A fixed term reduces to Ω W by joining to its unfolding, and W is fixed by cancellation. First replace the extra arguments by fresh letters and treat their installation as part of the substitution. Lift the reduction through substitution by leaving each substituted head as its variable applied to the corresponding arguments. Concretely the marked subtree at a variable initially covers its replacement. Ignore reductions inside a mark, and when a marked operator consumes an argument extend that mark over the result, keeping the extra operand on the free spine in the lift. Exterior contractions substitute in the retained arguments as well. This is the [projection through substitution](../formal/FrontierResearch/Recurrence.lean). The lifted term is either variable-headed or has left child Ω with some disjoint subterms possibly replaced by free spines.

Any nonempty such masking of Ω makes its head a free variable. To check this, a partially masked δ is either a free spine, λx followed by a free head, λx.x U with U headed by a free name, or δ itself. Here x is chosen distinct from all mask heads. At the third shape applied to a second half the result is that second half applied to a free-headed argument, which forces a free head in every case. An intact first δ applied to a damaged second half uses that same check on the duplicated half. This also covers a mask at the entire Ω.

We have shown that the term with fresh operands exposes a free head or Ω W. If M has no binder reduct the supplied operands must stay on the outside. Stripping them gives the remaining alternatives, including bare Ω for one extra operand. This proves the shape test without an algorithm for arbitrary zeros.

### A finite list of root candidates

At an Ω-fixed spelling X find a reduction to Ω W. Factor it into a weak head prefix and a suffix reducing the two children separately by [exact factorization](../formal/FrontierResearch/WeakHead.lean#L284). The final operator of the prefix reduces to Ω and can never reach a binder. No later weak head step can contract the whole application.

List every naked redex (λd.M) Q on that finite prefix, with no further arguments. A reduction to a ready term factors through one of them. Indeed its head prefix must stop at an application whose operator still reaches a binder. If necessary continue reducing just the operator by weak head steps to its first binder. The operator can still reduce to the prescribed left half by factoring its reduction to that binder shape. The right operand is unchanged. These extra left steps precede a whole contraction on the deterministic prefix just found. The prefix need not itself reach literal Ω W.

### At one naked redex

The whole redex is Ω-fixed. Test the following in order.

1. With d free require M →* Ω T and then T →* d Ū J with at least one operand. The number of operands minus one gives k.
2. Require Q to expose k+1 successive binders with body reducing to Ω R. With their names t₁,…,tₖ,d free, require R →* d V̄ L with k+1 operands.
3. Require J to reach its bare d. Then require L to reach its own bare d.

Every test is total here. Indeed M[Q/d] is fixed, so T[Q/d] is fixed by cancellation when the first test succeeds. That term puts Q on k+1 arguments. For every binder exposed in Q, install the actual argument as part of the substitution for the next test. The resulting body is still fixed. The test at R is justified by another cancellation.

For the order in step 3 put ū = Ū[Q/d] and j = J[Q/d]. After step 2 we know

    j V̄[ū,j] L[ū,j]

is fixed, using simultaneous substitution into the second half. Thus the test on J has the promise. When J reduces to d, j = Q. Applying this Q again shows that L[ū,j] on k+1 arguments is fixed. This justifies the test on L. We never require that an entry Uᵢ or Vᵢ expose anything.

Success gives a reduction to a ready pair by reducing the two halves separately. Conversely all demanded shapes in each half are forced at a successful ready reduction. To make this precise, two exposed Ω applications must join in the right child, and variable heads with the same arity join componentwise. A bare bound variable has no other reduct. Thus earlier choices cannot prevent a later necessary hit.

### Descent into the operand

For a display of positive depth descend into the last operand just after the **last whole contraction** of the factored prefix, or at the initial spelling if there is none. This operand is Ω-fixed. Every reduction giving a positive display factors through this cut with no loss of the remaining depth. In fact the deterministic head path to an operator reducible to Ω can neither bypass nor precede the last whole contraction. All later head operations are confined to the operator and the suffix acts separately. Conversely reduce this operator to Ω and use any display of the operand. This gives an algorithm through any prescribed finite depth.

## 3. The depth bound

Find the following finite reductions, using confluence and the literal Ω prefix.

    X →* U,          X →* Ω U,                U →* Z ←* Ω² U.

U is itself fixed. We bound the minimum display depth d **at U**, if it has one. Use the [old operand lemma](splitting-heads.md#getting-an-old-operand-edge) and [noncrossing of the intervals](gate-intervals.md#1-noncrossing-without-a-normal-form). We give the details of the transfer since there can be arbitrarily many preliminary supplies, including none, and the visible operator is divergent.

Number U in preorder, operator first. In the ordered histories prefix the result root at a contraction with a R[b] for application word a and binder word b. Prefix a substituted copy by v A[b] at variable word v. Count the numbers and brackets, including their contents. Take h at least one and at least the maximum contracted **binder** word size along U →* Z. For r(W) the maximum number of operand edges on a single syntax path in W compute

    M = max { r(W) | U →≤2h W }.

This is a finite search over individual steps. **Then d ≤ M.**

Fix a minimum display with terminal A B. Project U →* Z across that reduction by the ordered residual squares of the cited lemma. Complete pending supplies at the common endpoint. Any resulting ready display from Z has depth at least d+2, by the two permanent outer Ω applications on the other arm. Consequently the projection from the minimum display must open A B, perform all k preliminary supplies and open the next ready call. Finishing pending supplies alone would not add any depth.

At the first opening the contracted word is the history of A's binder. At the first preliminary supply, or the next opening if k = 0, it contains the history of the initial B binder by substitution in the operator d. Both sizes are at most h. In fact residuals of each contracted redex in a square keep its contracted binder word. Prefixes from an enclosing action on a whole redex affect its application, and internal steps cannot change its immediate binder. Outside those openings, reductions in the given display can affect only loose entries or stuttering Ω redexes.

In particular **k+2 is at most the length of U →* Z** in ordinary steps. After the first two contractions just considered, each further exposed binder in this sequence has been prefixed by the previous application word and result bracket enclosing its contracted binder word. Thus the k+2 sizes from the first opening through the next opening increase strictly. Their sources on U →* Z must be distinct. This extra bound is unnecessary for the depth search.

Apply the old operand lemma to these two histories. It gives a path U →* W in at most 2h steps, followed by a display at depth d in which the terminal operand edge comes intact from W. For clarity, the lemma contracts a source redex contributing an innermost bracket different from the current first binder history, and reassigns fresh numbers after projecting. Each such step decreases the total bracket count on the two binder histories. It cannot open the terminal since it has a different binder word. Here the display still has the same two exposed binders and depth after any such projection. When the procedure stops the left binder has a singleton history c and the right one is clean for c, meaning that every innermost bracket there is on c. The preorder argument in the lemma then gives the intact edge. The lemma uses only this redex with a binder as immediate operand and persistence until opening.

Now use the separate additive labelling of the noncrossing lemma. Append the same reduction and display from U on the two paths from X. Join the two resulting displays in this labelling and complete to a ready term, opening both terminals at least once. Consider the path to its **right binder**. Give width one to the operand edges at the first d+1 Ω layers and zero to every other edge.

On each arm an opening pulls the path to the new right binder back to the old right binder via the final d. The width on the new Ω layer and on the new final operand edge collects on the old terminal operand edge. A preliminary supply leaves the last operand edge alone. The other reductions do not affect this path. Hence at the two displays those terminal edges have widths one and zero respectively. The extra unit on the short arm stays on the intact edge back to W. On the paths in W above that edge the remaining intervals have identical widths summing to d, shifted by one from one arm to the other. This is the [interval argument](splitting-heads.md#shifting-the-intervals). An interval wider than one would cross its translate, which is excluded by noncrossing at the common labelled endpoint. Thus d ≤ r(W) ≤ M.

Checking U through M by §2 decides the test, without an arity bound or a halting test on X. At k = 0 both halves must be D. All Ωʲ(D D) equal D D, so exactly this class gives zero. The outside test in §1 follows also from the head and descent rules of §2.


## 4. All fixed classes within an arity

For the right half B of §1 let

    R_B(t̄) = V̄(t̄,B),             C_B(t̄) = B t̄ B.

The first formula is simultaneous substitution for the stored parameters and d. Work on β-classes. Conversion of B within the stated form gives conversion of the lists V̄ with all their parameters free, by confluence and the rigid heads. So R_B is well defined. We have

    C_B(t̄) →ᵏ⁺¹ Ω(C_B(R_B(t̄))).

**Equality.** Two such codes agree exactly if their arities agree, B = B′ and for some i ≥ 0

    R_Bⁱ(t̄) = R_B′ⁱ(t̄′)

entry by entry. Indeed these conditions give equality by unfolding on the two sides the same number of times. Conversely join the codes and finish to ready. The number of outer Ω layers is the same by §1, since a remaining application at any partial stage still has an operator reaching a binder. Thus both arms completed the same number of openings. The final operands still represent B and B′. The entries visible under the left binder d, after substituting the right operand for d, give the next state on each side. This follows by induction over the completed openings and preliminary supplies. Reducing any entry or any copy of a binder in between specializes a β-equality. The next states thus agree one step after the matched number of openings. No inference from pointwise action to equality of operators is involved.

**Fixedness.** Comparing C_B(t̄) with Ω(C_B(t̄)) by cancellation of the first Ω gives exactly equality of the codes at R_B(t̄) and t̄. Thus the code is fixed iff the iteration reaches a fixed tuple in finite time. It then equals the code at that tuple. Conversely any fixed X displaying Ωʲ(A B) equals A B by j cancellations. Open once and cancel again to get X = C_B(Ū[B/d]). The result is a bijection

    Ω-fixed classes at k    ↔    pairs (B,ā) with R_B(ā) = ā,

taking β-classes in each coordinate and requiring B to have the indicated form. The inverse reading from syntax is effective on the promise. Find a display and dovetail searches for conversions at successive iterates. Success is guaranteed. The computation need not choose canonical representatives.

In particular for any closed G take

    B_G = λt d.Ω(d (G t) d).

The fixed classes at this right half are in bijection with **all** fixed classes of G. At any k ≥ 1 one can add k−1 unused parameters with constant output entries I. Taking G = I shows every positive arity is infinite. The outside value is infinite too. In P P Ω of §1 replace the last operand by Ω N with N any closed term. The same proof excludes a display. To see injectivity, join two such terms and count the successive Ω applications. Use exact weak head factorization at each depth. Before the two steps the residual tail has the form W (Ω N′), with N →* N′ and W a reduct of P P. Even a reduction under the exposed t binder leaves W able to reach a binder. After those steps the layer Ω persists and the right child is a reduct of the original input, to which we apply the argument on the smaller target. Equal endpoints therefore give a join of the labels.

### Classifiers on varying operators

Consider partial computable functions on pairs (G,x) with G a closed operator reaching a binder and x any closed fixed point of G. Require definedness and invariance under β in both arguments on that promise. These are exactly the restrictions along (G,x) ↦ C_{B_G}(x) of partial computable invariants on the Ω-fixed promise, for an inhabited computable output type.

Restriction works for every G. To extend, use a default off arity one. At arity one read (B,a) above and evaluate the function on

    (λt.V(t,B), a).

The inputs satisfy its promise. At B_G this first component is λt.G t, equal to G by reducing G to its binder and contracting under λt. The restriction to operators with a binder reduct is used here. For arbitrary G the fixed classes still correspond, even though η-shortening the recovered operator would be unjustified.

In particular the extension does not start from a classifier given only on the fixed classes of **one** G. Deciding the test B = B_G was never part of the arity algorithm.


## 5. Exact waiting times

[Schedule test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839006021)

The number of transitions before the tuple of §4 settles need not be bounded, even for a single closed program producing Ω-fixed answers on **all** closed inputs with one and the same right half. More generally we have the following control over the entire basin of the periodic classes.

Fix any closed F and a computably enumerable list of (z,i) with i ≥ 0 and z a closed fixed point of F. Allow any number of indices for a class and any representatives. Call z scheduled if it occurs up to β, and set m(z) to one plus the minimum of its indices. Use Church pairs and projections. Arrange

    G(s) = ⟨F(π₁ s), J s⟩,           X₀(z) = ⟨z,Ω⟩,           Xᵢ₊₁(z) = G(Xᵢ(z))

where J has the following properties.

* Every J s reaches a binder.
* Its kernel on closed inputs is the least equivalence containing β and exactly the requested links Xᵢ(z) — Xᵢ₊₁(z) on the list.
* J is contractive in the sense of [A149](congruence-feedback.md#1-the-condition). Thus projection π₁ bijects all periodic classes of G with those of F and preserves their action by [A149 §5](congruence-feedback.md#5-leaving-one-component-free).

Indeed this is a β-stable searchable rule in J. Compute the two expressions on a listed z and index, admitting β-equal spellings by finite witnesses. The [diagonal construction](congruence-feedback.md#3-self-reference-and-exactness) with the extra contractivity links gives such a J. Its output is a list beginning with a binder since J s = M ⟨J,s⟩ for the unapplied list M. Alternatively use the literal unapplied implementation there. No rule tests whether a term is absent from the list.

At a scheduled z the first j with Xⱼ(z) = Xⱼ₊₁(z) is exactly m(z). The link at m(z)−1 gives the upper bound because the first coordinates are all z. The first equality has j > 0 since Ω cannot be a J output. Then Xⱼ₋₁ and Xⱼ are different but have equal J images. A link has to touch Xⱼ₋₁. By first projection its parameter equals z. If j < m(z), every such link joins two states at times at least j, both equal to Xⱼ. This is impossible.

Consequently **all** nontrivial kernel classes of J are exactly the doubletons

    {Xₘ₋₁(z), Xₘ(z)},              m = m(z),

one for each scheduled z. Every other listed link is already reflexive. The kernel of G is the same since first projections agree within these doubletons. At each scheduled z the unique periodic lift is Xₘ(z). Its entire basin consists of X₀(z) through Xₘ(z), distinct by first settlement and deterministic iteration. Indeed the predecessors of the last state are just the doubleton. Each earlier positive state has a unique predecessor, and the zeroth has none. At a periodic lift outside the schedule there is only its cycle predecessor. This proves the assertion about the whole basin with arbitrary closed starting terms, even terms that are not pairs initially.

In particular the single closed map

    z ↦ C_{B_G}(X₀(z))

gives an Ω-fixed value **exactly at the scheduled classes**. Its Ω-fixed outputs give one class for each such z, with no merging by §4. It can realize any c.e. β-saturated domain by taking F = I. Taking F = I and z at index i from an effective enumeration of all closed syntax gives the claimed unbounded example. Only finitely many classes have first index below any given bound. In this example the map is injective on all closed classes. At every fixed z of an arbitrary F it is possible to schedule a single chain and leave all the other periodic classes with no off-cycle predecessors, without changing the fixed count.

In fact writing T z = C_{B_G}(X₀(z)), for any F and schedule we have

    Ωʳ(T z) = Ωˢ(T w)    iff    z = w and (r = s or z is scheduled).

For necessity cancel common prefixes and unfold the shorter side to equal depth. By §4 some G iterates of X₀(z) and X₀(w) meet, at times differing by |r−s|. If this happens in a scheduled basin, both initial states belong there, hence equal its unique state with second coordinate Ω. Otherwise every predecessor is unique along the meeting paths. Trace back to time zero. Unequal times are impossible since a zeroth state has no predecessor. Equal times give z = w. Sufficiency follows from fixedness on the schedule. Thus **every c.e. β-saturated set** is the inverse image of Ω-fixedness by a closed injection with disjoint Ω-orbits on different inputs. On arbitrary closed inputs to C_{B_G} the only nontrivial kernel blocks are the whole scheduled basins, by the same meeting argument.

This measures time **from the specified initial tuple under the specified update**. A β-equivalent code can of course start at the final tuple. We draw no conclusion here about the shortest proof of fixedness.


## 6. When can a λ-term read the state?

Assume there is **no** closed injection of all closed β-classes into the fixed classes of F. In particular this holds at finite fixed count. Let H be closed. If H X has a display of arity k at one periodic X of F, then

    H(Fⁿ z) →* Ωʲ(A(z) B(z))                                         (1)

at the same arity for some n,j and **free** z. In particular every periodic input gives this arity. The hypothesis on H X here is just existence of a display.

Apply the [collision theorem](depth-observations.md#1-one-open-test) to the display predicate at k. Its seven-binder family must have a collision. Substitution stability is immediate and β-invariance follows from §1. For the two substitution tests use [union of masks](masked-returns.md#2-a-certificate-permitting-independent-fillings) as follows. At the common instance of the two substitutions mask the occurrences inserted by one substitution and by the other separately. Success with either group masked is given by its test at a free name. In a successful display every surviving fresh hole head, with any stack, must be in a loose entry. The prescribed parts are binders, closed Ω syntax and specified spines at local variables. Thus the mask rule applies. On further reductions all bits already in loose entries stay in entries, allowing completion of partial supplies. Indeed an opening substitutes B only at two prescribed places and in the entries, while the preliminary arguments are installed only into entries. Take a common labelled reduct, complete to ready and carry both sets of bits back by the rule. This gives the open test.

For the finite cut of the collision theorem, follow the seven-binder seeds in a successful finite display reduction. Every surviving seed lies inside an entry. The only redexes outside entries are the terminal and copies of Ω, each with one initial binder on its operator. Read each generation g with the replacement P(F^{r−g} z) of the cited proof at r larger than all generations. The terminal display is retained, since all replacements there are in entries. This proves the cut and hence (1).

### Interpolation

Take any finite set of periodic inputs X and prescribe Ω-fixed outputs Y_X. Suppose at least one prescribed value has a display. Under the same assumption on F, there is a closed H with H X = Y_X on the table **iff**

1. all outputs have the same displayed arity k, and
2. the right halves B_X and each of the k settled state entries of §4 can separately be given on the table by closed λ-terms in X.

For necessity take (1) and choose a common multiple l ≥ n of all the periods. Substitute F^{l−n} X for z. Read B and the initial tuple Ū[B/d] from this single open expression. These are terms in X. The V̄ of B with B installed also give a uniform update in X. Iterate it a fixed number of times, the maximum of the finitely many settling times. By §4 these programs give the prescribed components. Conversely a single closed program can form C from the interpolated B and tuple. No quotation is required in either direction.

Finiteness of the **table** suffices for this argument. At all fixed inputs simultaneously (1) still supplies B and an initial tuple when all H X are Ω-fixed and one is displayed. Without a bound on the times this proof alone does not produce one program for the final tuple. Section 5 explains why taking a maximum needs justification.

### The last transient state

In §5 there is a single program giving the terminal lift at **all** fixed inputs z of F, by taking a fixed point of y ↦ ⟨z,J y⟩. This need not extend to the unique off-cycle predecessor of that lift where one exists. For F = I schedule Ω with m = 1 and Ω I with m = 2, and no other classes. A program giving the two penultimate states on those inputs would have a second projection giving Ω at the first and reaching a binder at the second. Lifting the reduction to that binder through the zero Ω I gives a binder at a free argument and hence at Ω, impossible.

In a hypothetical finite example schedule all the fixed classes with m = 1 at one and m = 2 at another. Again no closed program can give the penultimate states on those inputs. A second projection giving Ω at one fixed input must give Ω at all of them by the [exact-answer case](depth-observations.md#2-which-predicates-work) of the collision theorem. Even precomposing a proposed reader with the uniform program for the terminal lifts, or with T, would give this contradiction.

### Arbitrary families

Likewise let p t be Ω-fixed for every closed t with at least one value displayed. By §1 all values have that arity. Take t = Ω I and track this literal term in a display. It only stutters and cannot supply an abstraction. Outside the entries it can occur neither in Ω nor across a required variable spine. It cannot be the terminal, where the operator reaches a binder. At an earlier Ω layer its right child would be another layer or the terminal, never I. At a binder body the child would have a bound variable head. Thus all surviving copies are in entries, and the reduction works at a free t. As in (1) this gives a family of right halves and initial states, with pointwise eventual settlement. Conversely any such λ-family gives a family of Ω-fixed answers by §4.

The periodic-input assumption in interpolation matters. Consider the two codes C_{B_I}(I), C_{B_I}(K) for K = λx y.x. They are distinct by §4. Both are zeros, terms with no abstraction reduct, since each unfolds onto an Ω application. The identity realizes the table with these codes as inputs and themselves as answers. No λ-term sends the two inputs to I and K respectively. Indeed reduce its value at the first input to the normal form I. Track the input, which cannot supply a binder. Any surviving copy would itself have to be a normal form, impossible since the input also reaches an Ω application. The same exterior computation therefore gives I at the other input. Thus neither the partial computable inverse of §4 nor its restriction to an arbitrary two-element table is a general λ-reader.

### A restriction on all zeros

For any closed H and any closed zero X with X ≠β Ω, suppose H X has a display. Then either H z has an open display at the same arity, or H z →* Ωʳ z openly for some r ≥ 0. Track X in the reduction as before. Any surviving mark outside an entry is closed and has no binder reduct. It cannot be Ω by assumption. A required body Ω(d … d) is open at d. The terminal itself has an operator reaching a binder but can be a zero. Thus the only possible marks outside the entries cover the terminal or a whole suffix of the prefix leading to it. All its siblings on the path are literal copies of Ω, so restoring z gives the second alternative. All Ω-fixed terms are zeros different from Ω. As a result, **any** closed map from Ω-fixed classes into themselves either acts identically there or has constant arity there, allowing the outside value. In particular even on the two codes above a change from a state distinction to an arity distinction by a closed observation is impossible.

**Remaining question.** The arity obstruction prevents connecting even very simple proofs at Ω by freely parametrized families, and does not give two different arities at any hypothetical finite example. Can a distinction within one fixed right half be transferred to a different arity by any closed observation of a hypothetical finite fixed set? By (1) this would rule out the finite example. Conversely, selecting a right half by equality of syntax classes in §4 leaves all the fixedness and exhaustion work of the original problem.
