# What an operation on a tuple of fixed points can guarantee

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7788613244) · [Two tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7788715171) · [Finite menus](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7788773453) · [Checks](../reviews/uniform-tuples.md)

Use pure β on finite untyped terms. Write fᵏ u for k applications of f, including f⁰ u = u. A period means a positive period. All values are closed unless variables are specified. No normalization assumption is made.

**Can one always extend a tuple of distinct fixed points by applying uniform λ-expressions?**

* One closed injective F admits a closed injection of all β-classes into its fixed points, yet **every** λ-operation taking fixed tuples to fixed points at all operators acts there as a projection or the same default. It suffices that the operation give a periodic answer on two particular closed tests. This holds at once for all arities and also for operations guaranteed to work only on distinct tuples.
* For r arbitrary expressions we can compute **r+1 proposals** for an operator and n named fixed points, n ≥ 2. Each operator has infinitely many fixed classes. At least one proposal has distinct names and sends every guess to its prescribed name in one step. Even allowing arbitrary failures, r proposals cannot guarantee this stronger prescription. The lower bound uses guesses that need not be fixed.
* On expressions in a varying tuple modulo eventual β, there can be exactly n fixed classes **unconditionally**. Every finite diagram of equalities and inequalities realized in the extension can still hold on ordinary terms. The least oracle degree for the one-step prescription with eventual separation before thinning is that of the halting set.

These are ordinary proofs. No individual closed operator here has a finite count above one. [TLCA 25](../research/problem.md) remains open.

## 1. Detecting finite exits on closed tests

Write Ω = (λx.x x)(λx.x x). A zero has no abstraction reduct, so its applications cancel by confluence. Take H equal to Ω or Ω b with b closed normal. Let H′ be any zero inequivalent to H. Test p(f,x₁,…,xₛ) on

    f = H,     xᵢ = tᵢ,      tᵢ = H uᵢ for some uᵢ,
    f = H′,    xᵢ = t′ᵢ,     arbitrary closed t′ᵢ.

In particular the first tuple may consist of periodic points. Suppose each **answer** is periodic under its indicated operator. Repetition after some initial iterates also suffices by cancellation. Fix any period d on the first test and any common reduct R of the first answer and its d-fold iterate. Necessarily R = Hᵈ U literally. Write r(U) for the maximum number of right application edges on any path in U.

**Decision.** Openly either p can expose arbitrarily many consecutive unary f heads, or p = fᵏ xᵢ with

    k ≤ d (1+r(U)) ≤ d r(R).                                             (1)

Call the first case productive. Given the proofs the alternative and any finite exit are decidable. For fixed admissible operators, or an effective family as in §2, the productive cases accompanied by these tests can be enumerated. This also covers s = 0.

**First head.** Each tᵢ is a zero by confluence with an application of H. It cannot equal Ω since the left child of Ω is a binder whereas H is a zero. It cannot equal H = Ω b either since cancellation would give Ω = H.

Mark the inputs in the reduction to R. Omit internal steps in the marks, moving them as units on all other steps. This lifts the path to the open term since the marks cannot supply binders. A mark covering R must be an xᵢ and gives an immediate exit. Otherwise the outer operator H is either the mark f or literal. No mark fits strictly inside Ω or a closed normal form, and the proper Ω inside Ω b cannot carry a mark either. A literal H would persist on the second test, contradicting equality there to H′ applied to a term. Thus the open term reduces to f q. Its weak head path exposes one unary f by [factorization](../research/claims/C019.md). The tail on this path still passes both tests with the same periods by cancellation. Repeat. This part extends [Closed choices §2](closed-choices.md#2-why-the-tests-can-be-repeated).

### The common lexical path

Assume a finite exit fᵏ xᵢ. Lift **both** paths to R separately. The readings of the same raw R are now

    P,                 fᵈ Q,                p →* P,  p →* Q.

Indeed the d outer H heads of the second source cannot change except by internal self-steps. The two readings need not have identical marks. They normalize to fᵏ xᵢ and fᵏ⁺ᵈ xᵢ respectively.

Use the [parent paths of Exit diamond §§2–3](exit-diamond.md#2-recording-one-lexical-path). Run the open closure machines on the common syntax with each mark read as its own variable. Each run has exactly one argument pending at an f output and none at the terminal x. Until the first mark on either side, all pushes, pops and lookups agree including the parent of each operand entry. At an f mark the other reading must also have f there. An x mark cannot occur with the pending argument. Without an outer mark the other reading sees literal H at that position, since there are no possible proper marks in H. The head run would diverge there. Thus the two runs make the same output and proceed to the same saved operand, with the same push reference.

The first x mark must end the shorter run after k outputs. The longer run enters this same position with empty stack. The subterm on the raw tree is closed. Reading some of its own closed subterms as letters introduces no reference to the exterior environment. Consequently its final lexical path extends the shorter path. Each right edge of that prefix has **the same interval** in the two runs, from the output count at its saving push to the count on entry. In particular using an operand via a much later lookup does not alter this comparison.

The first d right edges on the longer path are unit intervals from the explicit fᵈ prefix. A shared interval [i,j] longer than d must be beyond them, so [i−d,j−d] occurs on the lexical path in Q. These intervals cross strictly. This contradicts [noncrossing](exit-diamond.md#3-all-reducts-at-once) for two reducts P,Q of p, since the same finite exit is reached. All shared lengths are at most d and each of the first d is at most one. They sum to k. There are at most r(U) further right edges. This proves (1), also when the shorter path ends inside the prefix. Observing one output beyond the bound decides the test. Each requested observation terminates unless one has already exited.

## 2. One operator for all the passing operations

For an effective collection of tests take any two different members of

    Ω,           Ω b     (b any closed normal form).

At each operator one may supply arbitrarily many distinct fixed points. For instance use the seeds with distinct normal tags of [Factor loops §3](factor-loops.md#3-two-tests-for-an-arbitrary-operator). Their two-step exposure and comparison work also with Ω as operator. The relevant tests are positive. We need no test of inequivalence of arbitrary closed terms.

Use the [construction of Printed answers §§1–2](printed-answers.md#2-syntax-and-realization), taking its even equivalence universal. Change the odd menu. Enumerate all W given by

    W = λh.p(h,a₁,…,aₛ)

for any arity, any closed aᵢ and any p passing §1 on **some** such two probes with productive result. The tuple a is independent of the test fillings. Require the two periodicity proofs, the input certificates of §1 and a finite trace giving more than the bound in (1) on the open letters. Use Θ on failed certificates, with Θ a fixed-point combinator productive at a free letter. Print W against Θ applied to the operator, in the precise sense of the earlier raw prints U(k) C(d*) and V(k) C(d*) with U(k) = W and V(k) = Θ modulo β. A total program checks finite data at each odd index. In particular one can list *arbitrary written terms* for the aᵢ without needing access to the argument syntax at runtime.

Keep the same literal F = C(d*). The resulting links give

    F (W F) = F (Θ F).

In fact **W F = Θ F**. The first unary head of p exposes a tail q passing the same tests by cancellation and still productive. The expression from q and the very same tuple a occurs too. Its link gives

    p(F,a) = F(q(F,a)) = F(Θ F) = Θ F.

The default also works. This proves equality of all pairs of odd prints without assuming injectivity. The even answers are fixed by the same literal reductions as before. Thus all pairs agree. Every unsimplified odd print at an allowed index is still a productive specialization. Indeed with h free the guarded program applied to h is convertible to W h or Θ h, and substitution in a finite display preserves the exposed heads. The odd syntax outside C(d*) is closed independently of the generators. The [score and minimal comparison](printed-answers.md#3-balancing-an-unfinished-comparison) therefore apply with the same normal atoms, arities and colours, giving injectivity of F and a closed injection Y(t) of all β-classes into fixed points outside the productive specializations.

**Consequences.** For arbitrary closed tuples a the passing expressions give either Fᵏ aᵢ or Θ F, with the rule fixed by p itself. On the fixed set these are just projections and a single constant. Both types occur. Taking a tuple including Θ F leaves no third value outside that tuple, even if the expression can be chosen after inspecting the entire operator, anchors and proofs, provided the chosen expression passes two tests. A single test would allow any constant answer fixed at that particular test. In particular the first-head conclusion would fail.

Consider also any sequence of expressions (no effectiveness needed) returning periodic answers at all but finitely many indices on each of two fixed probe tuples. On the constructed F and any fixed tuple of F-points, the entire sequence gives only finitely many classes. Indeed only the union of two finite exceptional sets can escape the rule. Even a single expression that escapes on F must fail to give a periodic answer at **every** tuple of fixed points for all but at most one operator in the displayed family. These restrictions apply to arbitrary compositions that pass the tests as a whole. They do not apply merely on the strength of an implication assuming exhaustion by the supplied tuple.

## 3. A sharp number of proposals

Now let n ≥ 2 and r ≥ 0. Use arbitrary expressions p(f,a,b₁,…,bₙ₋₁). A proposal consists of F,A,B₁,…,Bₙ₋₁ and a success requires all n named terms to be distinct fixed points. Write p* for specialization. In addition, on each of the r supplied expressions require

    F p* = Bⱼ      if p = fᵏ bⱼ openly for some k ≥ 0,
    F p* = A       otherwise.                                              (2)

Call the first kind high. Finite open exits to a give the second answer. The high tests are mutually exclusive by confluence. Every periodic guess from the menu on a successful proposal is therefore already a named answer.

**Theorem.** The least number of proposals a total computable procedure can list to guarantee at least one success on every menu of size r is r+1. The upper bound gives fixed names and countably infinite total count on **each** proposal, allowing coincidences of names on failures. The lower bound is valid even with completely arbitrary failures.

### The operator used on one attempt

Use [A110 §§2–4](finite-templates.md#2-two-exceptions-and-a-fresh-index). For guard number j use Zⱼ = Ω τⱼ with pairwise distinct normal τⱼ = λx.x^(j+1) x, meaning j+1 applications of the variable to an initial x. Call p bad at j if

    p = fᵏ (Zⱼ v)                    openly for some k ≥ 0 and some v.

These tests are computably enumerable by reduction since the heads persist. Each expression is bad at at most one j, and no high expression is bad. This follows by cancelling f heads and comparing the remaining heads, including cancellation at the rigid Ω.

For Z = Zⱼ take the literal [C021](../research/claims/C021.md) list L, pack [x] = λh.h x, and

    F = λx.Z (L([x])),             A = Z (L([I])),
    W = λd t.[Z (L(d d t))],      Yᵢ = W W τᵢ,       Xᵢ = Z (L(Yᵢ)),
    Bᵢ = Xᵢ        (1 ≤ i < n).

Use the A110 program for the selected expressions with I and a included, passing the n+1 arguments F,A,B₁,…,Bₙ₋₁ to its decoder. The links put [p*] with [I]. In particular F A = A. Independently Yᵢ →* [Xᵢ] gives F Xᵢ = Xᵢ. All the selected expressions give F p* = A even if one of those expressions is high.

If no selected expression is high or bad at j, the named points are distinct. To specify the use of A110, all the masks for bᵢ are completed marks of the **same shape** Z D, read back separately as their variables. At a guarded endpoint a whole completed mark can thus read a, some bᵢ or f u. No bᵢ is possible by the exclusions, and in the last case u inherits both exclusions. A literal unmarked Z v is also excluded. Hence the [projection and smallest comparison](finite-templates.md#4-why-the-answers-stay-different) apply, comparing Yᵢ against every other Y, [I], packs of safe specializations and actual ends. At the pending index use the two leading binders of the key against the one of τᵢ. At exposed packs the smaller comparison strips Z and uses the C021 bound. All indices i are compared simultaneously. The same proof uses the open reduction of the decoder to its selected expression before specialization, including any unsimplified representatives. This is the only change for several b letters.

### The schedule

Use attempts j = 0,…,r with those fixed, different guards. Activate attempt 0. At activation select all expressions except the ones already known high. **Keep** expressions already known bad at earlier guards. On an active attempt search for evidence that a selected expression is high or bad at the present guard. At the first such discovery record the evidence, close this search and activate the next attempt. Use an explicit deterministic order for ties. Only records of discoveries are needed, so one may start each new search from scratch.

Every transition charges a different expression. A charged high expression is omitted henceforth. A charged bad expression can never again fail either test. Thus some active attempt has no transition. There (2) holds by the links and the unprinted high cases. Separation holds by the preceding comparison.

To produce all r+1 proposals immediately, give each its own finite program for the schedule. The actual decoder uses the keyed Church indices of A110 with successor on the underlying numerals, and constant partner zero. Index zero selects I. Reserve a single positive address for a. The remaining addresses encode a menu position and an exact activation time. Select the expression only if the finite simulation checks that time is the **first** activation of this attempt and the position is included. On every failed test select I. This gives just finitely many nonfallback indices, even for an inactive proposal. The schedule inspects only open syntax and proofs of the exclusions. The same syntactic self-application as in A110 places the decoder under the pack, with the last operand still the keyed index before exposure. Thus no decision about future activation is required to compile a proposal.


### All attempts have infinite count

On each proposal consider H(w) = [Z (L(w))]. Packing and z ↦ Z (L(z)) give inverse bijections between the fixed sets of F and H by composition. Every literal list end except finitely many is convertible to [I], which cannot be H-fixed. Indeed this would make I a zero. Thus the finite set of H-fixed literal ends has a common bound b on the parallel cost from each e to a common reduct with H(e). We can include any further finite number of H-fixed terms in this bound. Let D contain these further terms and **all** literal ends.

Apply the [delay of A047 §3](../research/approaches/A047.md#3-a-fixed-point-with-a-longer-delay) to the closed code of λw.H(w). It gives X with at least b+1 compulsory parallel rounds before any abstraction, after which it still reduces to H(X). In detail use h = b+1 initial dummy arguments I before the normal code and the self-argument. The head

    V = λx₁…xₕ q v.q J S K I (v x₁ … xₕ q v)

uses the normal combinators of that construction. With X = V I … I code V, each dummy step is forced by normality of the remaining head and arguments. After the dummy steps the remaining two contractions and decoding expose H(X).

If X is convertible to a member of D, minimize the X-side cost m of a join with such a member e. Necessarily e is H-fixed. Project its b-round comparison over the e path by the parallel rectangle. Now X meets H(e) within m+b rounds from X. This requires a binder, so discard the h compulsory rounds. Forcing the rest of the left side to H(X) cannot increase the residual price, by another rectangle. Strip the common pack and Z. The budget still holds on the left for L(X) against L(e), as neither the free head of the pack nor Z can contract with an operand. By [A047 §2](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier) X now compares to e or a literal end at cost at most m+b−h < m. This contradicts minimality. Hence one can always add a further H-fixed class. The proof requires no bound computable from the activation program.

Nor is any such F idempotent on all ordinary closed terms. Choose a closed normal numeral u for which [u] is inequivalent to each of the finitely many classes of literal ends. If F u = F(F u), cancel Z and use the exact C021 kernel. Since no link can be entered from [u], this would give [u] = [F u]. But u is an abstraction and F u reduces to a zero.

### Fewer proposals cannot suffice

Suppose r > 0 and a procedure gives at most r proposals on every r-expression input. Fill missing positions with failures. By simultaneous self-reference on codes make p₁,…,pᵣ as follows. Each computes the procedure on this very menu. Expression pᵢ waits for a β proof

    Fᵢ pᵢ* = Aᵢ

on the ith proposal. On success it returns its **free** b₁. Otherwise it continues the head search forever. This construction is effective. A common generator with its own code and a position as arguments builds the texts of all r applications, including their external free b₁ arguments. It runs the procedure and proof searches on codes. The branch returning b₁ is compiled by applying the resulting waiting identity to b₁. One can insert separate unused literal position tags if necessary. The simulation need only compute an ordinary partial function returning I on success and with infinite weak head run on failure, as in [A110 §5](finite-templates.md#5-exactly-when-the-same-rule-works-on-a-larger-family).

On a successful proposal at i the wait cannot finish, since then pᵢ* = B₁,ᵢ and the displayed equality contradicts distinctness. On the other hand an infinite wait cannot have an open exit, so (2) supplies exactly the proof awaited. This excludes every position. With r = 0 an empty output cannot succeed.

**Why the fixedness restriction matters.** On a failed wait pᵢ* need not be fixed. An infinite head run alone gives no such guarantee, as is seen already from Ω at the operators in §3. The contradiction above uses (2) itself. If one asks only that the guesses that happen to be fixed belong to the named classes, this use is lost.


## 4. All finite counts with a varying operator

Consider the language of application with constants for all ordinary closed β-classes. We can extend its algebra so that **all universal first-order sentences true there remain true**, yet one element acts idempotently with exactly n values for any prescribed positive n. In fact use the same element in different subalgebras of one countable extension. This makes precise a limit of proofs by uniform witnesses. It contrasts with the conditional return in [Finite interpolation](finite-interpolation.md), which has additional requirements for varying inputs.

At stage s ≥ 1 take the first s expressions of an enumeration in f,a,b₁,b₂,…, each expression using finitely many letters. Use at least s protected anchors, and enough for all the letters so far. Use a successful instance of (2), choosing a fresh guard with index larger than s. This can be done directly by deciding the finitely many high tests and avoiding the finitely many bad indices. Use A and the Bᵢ of that stage for the respective letters. Use A for missing coordinates. Write F for the sequence of operators.

Take the algebra of all expressions in these sequences and ordinary constants under application, modulo **eventual** equality in β. This includes every fixed finite λ-template by abstracting over its parameters. Equality is a congruence. We have A = F I. For any subset J of the positive integers take the subalgebra generated over ordinary constants by F and the Bᵢ with i in J. In it

    image of F = periodic part of F = fixed part of F = {A} ∪ {Bᵢ | i in J}.

Every expression uses finitely many generators. It receives its prescribed answer at every sufficiently late coordinate by (2). A high exit can mention only a variable already present. The answers are all fixed and are eventually pairwise distinct. Every named answer is nonordinary. For instance a single closed term equal to two such coordinates at different guards would have incompatible immediate zero operators by confluence. One may choose all guards different. Neither that argument nor the count requires choosing a common cutoff for all expressions.

Any operation given by an expression with parameters in this algebra, sending tuples of the named values to named values, acts on them as a constant or a projection. First apply F to the result, harmless there. Write the operation as p(f,a,b₁,…,z₁,…,zₘ) using finitely many of the generators. Substituting anchor letters for z cannot enable a contraction. If any such substitution gives an open high exit, lift its reduction to the normal form before identifying letters. It has to give fᵏ w with w one of the b letters or a z. This prescribes a single constant or projection at every assignment. If none gives a high exit the answer is constant A. The same conclusion holds by restriction on any partial domain where the operation has named values.

For the universal theory assertion thin the sequence first. List all pairs of expressions and successively pass to infinite subsets on which the truth value of their equality is constant. Take a diagonal increasing subsequence. Equation (2) and all the counts persist. Each finite diagram of equalities and inequalities in the resulting algebra holds simultaneously at all sufficiently late ordinary coordinates. A universal sentence failing at any tuple would therefore fail at an ordinary coordinate. This argument uses the language specified above. In particular it does not transfer the existence of values outside a finite range back into a subalgebra.

### Injective operators too

The same subalgebras also admit an **injective** operator with exactly the indicated finite count when J is finite. Use a fixed ordinary contractive injection C as in [A149 §5](congruence-feedback.md#5-leaving-one-component-free) and Church pairs with first projection π. Form

    T z = ⟨F(π z), C z⟩,             lift(u) = Θ (λz.⟨u,C z⟩).

Each coordinate map T is injective by its second component. At each coordinate first projection gives a bijection of fixed points onto those of the corresponding F. Indeed a fixed point is a pair as displayed and is a solution of z = ⟨u,C z⟩ for its first field u. This last equation has a unique solution by contractivity. Conversely lift(u) gives that solution and has first field u, so is T-fixed for F-fixed u. The injectivity and the identities on fixed points pass to eventual equality since they apply separately at each sufficiently late ordinary coordinate. Both directions are given by fixed expressions in the algebra, so they restrict to every indicated subalgebra. The same projection or constant restriction on operations follows by composing with lift and π on the named sets. The finite-range operator F is still present. The example makes no assertion that all existential properties of the ordinary algebra survive.

### Exact oracle cost before thinning

For n ≥ 2, even a sequence on which just the first n names are eventually pairwise distinct and fixed and each expression in those letters eventually satisfies (2) computes the halting set. The sequence here gives actual syntax. Hardcode a cutoff beyond which the names are distinct and fixed, with no need to know a cutoff for each expression. Use pₑ waiting for computation e to finish and then returning b₁. Search all stages beyond the cutoff for

    F pₑ* = A.

If e halts this is impossible at **every** such stage, independent of the prescription. Otherwise pₑ has no open exit and the equality eventually holds. This recognizes divergence. The same proof works with just one successful hit per expression on a sequence of distinct fixed tuples. Conversely a halting oracle suffices in the earlier construction before thinning, since high and being bad at a specified index are positive searches. No assertion about the degree of a diagram-stabilizing thinning is needed.

In particular a computable list of proposals cannot have distinct fixed names everywhere while ensuring the prescription for arbitrary finite menus somewhere in the list. This explains the allowance for mergers in §3. Nor can the action on the finite-image subalgebra be carried into ordinary closed terms by a faithful applicative map fixing all ordinary elements. Its image would contain all ordinary terms. A closed term with finite image on them has just one value, by [finite range](../formal/FrontierResearch/DemandedSeeds/Collision.lean).

## 5. What remains

The two tests in §1 hold for an unconditional λ-operation even if it assumes distinct fixed inputs. They need not hold if it uses exhaustion, nor for an expression assembled from the syntax of just one operator and a particular tuple. In §4 every finite set of equations and inequations transfers, but quantification over all ordinary closed inputs at **one stage** is essential. The next question is whether the weaker demand in §3, covering only guesses proved fixed, still forces a noncomputable choice of distinct tuples. The lower bound by waiting gives no answer to that question. None of these results supplies the missing ordinary count.
