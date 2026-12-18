# Simultaneous interpolation with arbitrary missing arguments

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7851688359) · [Intersection test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7851839045) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7851904843) · [Counting](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7852079240) · [Review and replay](../reviews/pin-interpolation.md)

Use finite untyped λ-terms with pure β, including divergent terms. Unless stated otherwise inputs are closed. A label here is one of a specified sequence of **closed β-classes** A₀,A₁,… . There is no test for an arbitrary inequality of classes.

* We construct distinct labels for which a closed program can implement **every consistent computably enumerable table** of the following form. Read a sequence by applying a closed argument to numerals. Each instruction specifies labels at finitely many positions and one answer label. A matching instruction gives that answer even with arbitrary terms elsewhere. With no match the answer is outside **all** the labels. This applies also to finite lists of separate arguments. In particular there is a majority operation accepting any closed third value.
* For **any** closed operators, take periodic inputs and make one closed observation of the tuple. If it can give two different labels, some one of the operators admits a closed injection of the entire β quotient into its fixed classes. The observation can be any λ-term. Both the inputs and their periods can differ between tests. Section 5 gives the stronger depth condition.
* A natural implementation of systems using these tables has a complete fixed-point count. Resolve the forced labels, starting with none known. If every position is resolved there is one fixed class. Otherwise there is a closed injection into the fixed set. The argument for the second alternative includes inputs outside the table and works even with **arbitrary closed programs** behind the final conditional, as specified in §6.

These are ordinary proofs. They limit an interpolation argument for [TLCA 25](../research/problem.md). The unrestricted spectrum remains **open**.

## 1. The test on positions

[Diagonal chains §5](diagonal-chains.md#5-one-pin-for-every-fixed-pair) gives the following obstruction under finite exhaustion with at least two classes. For some distinct fixed a,b and a closed term t with no abstraction reduct, if C(a,t) and C(t,b) are both fixed, they agree. Thus one cannot simply give two coordinates separate tasks and return different fixed values at the two tests. Auxiliary variables solved by a common closed program, including simultaneous recursion by Church tuples, still give just one C. For instance the two projections alone give one fixed value and one t in opposite orders. Replacing t by the particular fixed centre of [C012](../research/claims/C012.md) would lose the obstruction.

A proposed stronger test is to use many presentations of one value. At which sets of input positions can they carry independent changes? Here is a precise finite version using the labels of this note. For nonempty finite sets S₁,…,Sᵣ of positions in {1,…,m} require a single program P such that for **every** j and i

    all arguments in Sⱼ have value Aᵢ   ⇒   P gives Aᵢ.                   (1)

There is such a P exactly when these sets intersect **pairwise**. Necessity follows by assigning different labels on disjoint sets. Sufficiency is the table theorem below. Consequently for any prescribed closed pins t₁,…,tₘ the common value P(t₁,…,tₘ) has presentations using the arguments in Sⱼ alone, with the other pins as constants. Each presentation returns every label on its corresponding diagonal. Even the three sets {1,2}, {2,3}, {3,1} work. No one position is required to be common to all. Conversely a single operator fixing two of these labels already has infinitely many fixed classes, by an independent argument about changes **inside** the answers.

The issue with [Selector feedback](selector-feedback.md) is that a single unrecognized operand prevents a hit at its binary gates. Here we allow completely unspecified operands, even containing further copies of the programs under study. The placement of these operands is important for the proof.

## 2. Literal tests and a conditional

Write Nᵢ for the Church numeral i, I = λv.v, and use the successor template σ(k) = λu v.u (k u v). Write indices such as i in term positions for Nᵢ. With fresh variable names put

    C(v) = λr s t.r v
    B(x,y,z) = λr s t.s x y z
    E(v,x) = λr s t.t v x.

We use a literal list J with front and back prints given below. The notation J(w) inserts the payload w literally. Define

    A(v) = J(C(v)),     Aᵢ = A(Nᵢ)
    If(x,y,z) = J(B(x,y,z)),           Eq(v,x) = J(E(v,x)).

Use the indicated outer abstractions to apply these templates as programs. Let δ(d,i) be 0 for equality and 1 otherwise. Supply these pairs, with repetitions arbitrarily late for **each** choice. In each row i,d range over the naturals and V ranges over all closed terms.

| State | Front | Back |
| --- | --- | --- |
| 0 | B(A₀,Aᵢ,V) | C(i) |
| 1 | B(A₁,V,Aᵢ) | C(i) |
| 2 | B(V,Aᵢ,Aᵢ) | C(i) |
| 3 | E(d,Aᵢ) | C(δ(d,i)) |

Here and throughout, a raw numeral field may stand for an expression convertible to the indicated numeral. This allowance extends to A(v) with v convertible to a numeral. The constructors and the mandatory A templates in this table are literal.

### Installation

Use four cyclic states l with next state l′. Write d* for the tuple of the eight generators fₗ*,gₗ*, and d in this paragraph for their distinct formal variables, always passed as **separate** arguments. With a fresh wrapper a, suppressing a,k in the left sides, use

    Hₗ(x,w) = fₗ d a k (a x) w,         Gₗ = gₗ d a k,
    J(x) = λa.H₀(x,G₀) at k = N₀
    fₗ* = λd a k y w.fₗ d a k (a Pₗ)
                    ((fₗ′ d a σ(k) y (gₗ′ d a σ(k))) w)
    gₗ* = λd a k.(fₗ′ d a σ(k) (a Qₗ) (gₗ′ d a σ(k))) (gₗ d a k).

Pₗ,Qₗ are the two corresponding entries of the table, at data computed from k. Their A templates use d as free variables with a **new** local wrapper. No generator needs its own literal text. Install d* after forming the templates. Every generator is normal.

For details of effectiveness, on the indices 4j+l use j to enumerate all pairs of numbers with infinite repetition, for instance by ignoring the last entry of an enumeration of triples. In the first three states let the second number specify the syntax of a closed V, with a fixed default on invalid codes. In the last use it as the comparison numeral. Use representability on numerals and the [ordinary decoder](finite-without-return.md#2-normal-generators). These computations are needed only at the individual number and wildcard slots. Insert k I I before every application of each computing expression recursively, renaming bound variables to avoid k. This is normal at free k and restores the applications since Nⱼ I I reduces to I. In particular only the **value** of a wildcard, up to β, needs to be enumerated. There is no need to normalize it.

A whole front block moves the old wrapper to a new first child at l′ and installs Pₗ at the parent. A back block at Gₗ appends a child with Qₗ. The child's index is σ(k). Use simultaneous head factorization as in [Selector feedback §4](selector-feedback.md#4-how-comparisons-descend). At any address a front on the input Qₗ and a back on the input Pₗ give equal stages. Lift this equality through identical front steps at earlier addresses. So If and Eq give the stated answers on the displayed arguments. We still have to prove separation and the converse.

### Strict comparison

At any common reduct of J(x) and J(y), one can pass from x to y by a finite walk. Its steps alternate between comparisons of payloads and links from the table in either direction, starting and ending with a comparison. Each comparison has a join at a **strict subterm of the given common reduct**. The links use the raw payloads, with actual index spellings on the two sides. The computed numerical data agree at a link. There can be just a single comparison and no link. When links occur the comparisons have one input from the left history and one from the right.

Here are the details needed for strictness. Use [the walk in Marker pairs](marker-pairs.md#2-the-walk-in-a-comparison), with the following reading of unfinished terms. Open the wrapper binder. At a stage, factor deterministic weak head steps first, keeping the same endpoint. A whole front has twelve supplies. The successive arities down to one distinguish stops within this block. The internal suffix leaves the arity unchanged. At two or more remaining arguments read the last wrapper and tail separately. At just one, read the tail and open the two pending binders at the same fresh variable. Their bodies start as the stages after a further front with the variable as terminal tail. Read these bodies, then append the children of the actual tails. The variable contributes no child. In a tail, an applied child is a permanent application since its operator stage has no abstraction reduct. An opposing G must finish its ten supplies before it can match such an application, since its earlier immediate operator can reach a binder. Read child and tail separately. Matching G terminals need no new child. A pending terminal name can meet only itself.

These recursive comparisons take place inside the original endpoint. The [weak head factorization](../formal/FrontierResearch/WeakHead.lean) puts the supplies before work on the supplied parameters, so one can start at the original expressions for all payloads. A node with f fronts and b backs has f front entries, the old input, then b back entries. The first position is at its root and the others are the original positions of the ordered children. The lengths agree on both sides. When front counts agree, keep the comparison at the old position, recurring into the child there if needed. When the left count is smaller, compare the left old input to a right front at the first of the two old positions, then a left back to the right old input at the other. Insert the corresponding link between those comparisons. For the opposite inequality insert the reverse link. This recursion uses the comparisons of the already read children. It yields the required walk without adding expansions at the endpoint.

**Separation.** Give C(v) the colour of its numeral and every raw front its specified answer colour. Suppose there is a join of A(v),A(w) for different numerals, minimizing endpoint size over all such choices, including all the numeral spellings. In the walk a link preserves colour. The three payload constructors cannot meet one another because of their different head variables. Two C entries meeting have the same colour. For two E fronts meeting, the comparison numerals agree, and their A coordinates must have the same index by minimality. For two B fronts of different answer colours there must be an incompatible **required** coordinate. Two equal states use the same answer slot. States 0 and 1 have incompatible tests. State 2 shares an answer slot with each of 0 and 1. In each conflict the A join inside that coordinate is strictly smaller. Hence every comparison preserves colour, a contradiction.

It follows that for arbitrary closed x,y,z and v representing d,

    Eq(v,x) = Aₖ       iff   x = Aᵢ for some i with δ(d,i)=k,
    If(x,y,z) = Aₖ     iff   (x=A₀ and y=Aₖ) or (x=A₁ and z=Aₖ)
                              or (y=Aₖ and z=Aₖ).                       (2)

Indeed in the walk from the test payload to C(k) at least one link is required. The first comparison must hit a raw front of the same constructor. The rest of the walk preserves its colour. In particular for every mandatory coordinate in **that** match we get a strictly smaller join with an A variant, even when the match was made using reductions in a pending body. Also, two unlabelled If outputs at a join must compare their B inputs directly, since even a first front match would give a label. Their three arguments have joins at strict subterms of that same endpoint. The same direct comparison holds at unlabelled Eq outputs.

## 3. A search over infinitely many instructions

An instruction consists of a finite partial map p from positions in ℕ to label indices, and one answer index i. It holds at a closed q if q Nⱼ = Aₚ₍ⱼ₎ for every j in its domain. Call a table consistent if any two instructions with different answer indices require different labels somewhere in their common domain. This is necessary for realizing the table, since a finite compatible assignment can be supplied by a closed function of a numeral. A computably enumerable (c.e.) table is given by a program enumerating its finite rows. We can discard conflicts with accepted earlier rows, so a program for arbitrary enumeration can be used, unchanged in effect on a consistent table.

**Theorem.** For each such consistent table there is effectively a closed R with

    R q = Aᵢ     iff    some instruction with answer i holds at q.        (3)

This statement includes the empty table, arbitrary inputs and the case where no instruction holds. For finitely many separate arguments, take q to select them by numeral with any fixed default beyond the last.

Use A₀ for yes and A₁ for no. To test a row use Eq on its finitely many requirements and conjoin by

    And(s,t) = If(s,t,A₁).

The empty conjunction gives A₀. By (2) the answer is A₀ exactly when all requirements hold, A₁ exactly when at least one queried value is a **different label** from the one required. The other case is unlabelled. This last case can involve actual divergence. In particular an unequal unlabelled value is not a negative answer.

Use a total sequence of trials, one per stage j, allowing blanks. Its entries can be obtained by bounded simulation, for example checking whether a specified row first appeared at a specified step, enumerating all pairs. Write Tⱼ for the resulting test on q, and iⱼ for its answer index. Set the test of a blank to A₁ and its answer index to zero. Make the recursive program

    Rⱼ(q) = If(Tⱼ, Aᵢⱼ, Rⱼ₊₁(q))                                        (4)

with R q = R₀(q). Use literal self-application of a half taking its own copy, j and q, with body the displayed If template. Insert the computation of the test and of the numeral in their own argument slots. The successor need only be convertible to the next numeral. This makes the first outer abstraction reached by weak head steps exactly the list with this B payload, including the recursive call in its last slot. The finite tests can be built by a fold on the computed list of requirements. No branch of the search needs to be chosen on the basis of β-equality.

At a hit, (2) gives the answer at that stage. Each earlier stage of a different answer index has a definite mismatch by consistency, or is blank. Each earlier stage with the same index already has two agreeing branches. This gives the required label back to stage zero. Conversely suppose no row hits and some call in (4) joins an A variant. Minimize the size of the endpoint over all stages, actual numeral spellings and label variants. The endpoint has a binder, so factor the head steps to the displayed If. The true-test case is impossible. In either remaining case of the actual first match in (2) the **last** slot is mandatory. It gives a smaller join of the next call to a label variant. This proves (3). In particular we did not solve the no-hit case by assuming a least fixed point in λβ.

For (1) take one row per support and per label. For an explicit ternary majority use the three two-element supports. More generally any partial computable operation on indices is realized on the corresponding tuple of labels, with no label on an undefined tuple, by requiring every operand in each row. There is no claim that an ordinary numeral can be extracted from an arbitrary term representing a label.

## 4. Changing subterms of a label

Call a class protected if cofinally it has the following property. One may replace any finite disjoint selection of closed redexes with operator having **exactly one** initial binder by arbitrary closed terms, without changing the class. Cofinally means below every reduct of a representative there is a further reduct with the property. By confluence this works starting from any representative. These replacements are tests, not new reduction rules.

**Every Aᵢ is protected.** Consider finished stages as in §2, with literal normal generators, normalized indices and a finite ordered list of children at each node. On reaching a raw print, normalize its numeral slots, leaving the wildcard arbitrary and closed. A mandatory label in a B or E print may itself have such a finished presentation, and so on to any finite depth. Record the source of each such slot. A C payload has only its numeral. A wildcard can have arbitrary internal reductions.

Such presentations are cofinal. Take a wave consisting of one full front at every existing stage and one back at every existing terminal, continuing this prescription through the existing mandatory fields. Take one full parallel development in each existing wildcard. Normalize the new numerical data and leave new wildcards arbitrary. This extends full development of the starting presentation. Indeed every redex outside the wildcards at the start is one of the initial stage or terminal supplies. Complete the new supplies, moving the old payloads and tails intact. Normalization of the new numerical data needs no evaluation in a wildcard. Cofinality follows by the [parallel triangle](../formal/FrontierResearch/FastestPoint/Development.lean). After a competing reduction of k positive rounds one full development can reach a common reduct with it in at most k−1 more rounds. The extra steps of a wave preserve this bound by parallel diamond. Start from the literal Aᵢ and iterate.

Outside the wildcards the only redex operators in such a presentation are generators, each with more than one binder. Thus the proposed changes all take place inside wildcard slots. Changing a wildcard can change its B payload. It nevertheless **preserves the containing stage**. For a stage with that payload and arbitrary existing tail, take one front to move the payload to a new first child. In the child there is a later link from the B payload to C of the answer, and one from the changed B payload to the same C. Indeed we repeated every joint choice of state, index and closed wildcard cofinally, and mandatory fields still represent the required labels. Use the opposite expansions of §2, lifting through earlier fronts of this child and leaving the old tail alone. This works under the wrapper at the free a since the payloads are closed. First apply this argument inside the innermost mandatory fields and work outwards. For several changes the resulting whole wildcard is still closed. This proves the assertion.

## 5. A collision and two different outputs

For any closed F use literal calls from [Changing arguments §2](changing-arguments.md#2-a-whole-recursive-call-with-normal-halves). Take closed normal Q with Q I reducing to F. For example put a fresh j before every abstraction recursively, leave variables and applications otherwise unchanged, and abstract j. Put

    D = λd q a v w b.q I
    Pₜ = λx.x D Q t (x x),              Uₜ = Pₜ Pₜ.

The whole call satisfies Uₜ = F Uₜ. Even Pₗ Pᵣ takes one step to Pᵣ D Q l Uᵣ and hence reduces further to F Uᵣ. Until the first step in a tracked call its only possible internal changes are in its two tags. At that step mark the displayed Uᵣ alone, with generation one higher. Exterior steps copy or drop whole marks. In particular no contraction at an enclosing application can ask a still marked call for a binder without first opening it. The two tags may diverge and reduce independently.

Write D₁(F) for the intersection of the images of all finite powers on closed classes, and D₂(F) for the intersection of the images of D₁(F) by those same powers. Periodic points belong to both. No coherent choice of predecessors is required.

**Theorem.** If Uₜ = Uₛ for two different tag classes, there is a p ≥ 1 such that, for every closed C of any positive finite arity, among all values

    C(Fᵖ u₁,…,Fᵖ uₘ),            uⱼ in D₁(F),

at most one protected class occurs. In particular two protected answers on D₂(F) imply that t ↦ Uₜ injects **all closed β-classes** into the fixed set. A version with a different operator at each position holds too.

This strengthens the [two changes in Fixed descent](fixed-descent.md#two-changes-to-one-value) in the direction needed here. The tags need not be normal. There is a further charge in generations when carrying changes into the designated representatives. It is paid by predecessors of the inputs, without assuming the observed values are fixed.

### Two cuts and their common value

Take a common reduct R of the two calls. Mark the surviving calls separately from the two sources, starting at generation zero in each. Within a source the marks are disjoint. Across sources their roots cannot coincide since this would equate the tags by the literal halves. A strict inclusion is possible, but only inside a tag of the outer call, since the rest of its halves is normal.

Choose p at least one and at least every generation in the comparison. Cut the left sites of generation g in R by replacing them with F^(p−g) u. The result equals Fᵖ u. In fact make this interpretation of the marks along the left path. At a marked opening the term read after the opening reduces to F applied to the reading of the successor, the same value as before. Internal tag changes are ignored and exterior contractions respect substitution. Similarly a cut of all right sites at v gives Fᵖ v. In different arguments of C use the specified inputs independently.

Suppose these two cuts inside C give protected classes A,B respectively. Form a third value by cutting **only the outermost sites of the union**, each at its own input. Start from the left cut. Every outer right site still has form Pₗ Pᵣ. Some of its tags may already have changed arbitrarily via inner left cuts. We do **not** assert its old value is preserved. Cutting these remaining right sites, with the original right generations, gives the third expression literally.

Join the left-cut expression to a representative of A and continue to a protected spelling. Follow only the remaining right marks, with their indicated generations and successor rule, through this finite path. Choose K ≥ 0 so all generations on it are ≤ p+K. For each vⱼ choose wⱼ with Fᴷ wⱼ = vⱼ. In the final representative replace the surviving right sites at generation h in argument history j by

    F^(p+K−h) wⱼ.

Their operators have exactly one binder. Thus the result still represents A. Replaying the interpretation of marks backwards as above shows that the result represents the third expression, since at the start of this path F^(p+K−g) wⱼ = F^(p−g) vⱼ. The replay includes copies erased before the end. From the right cut obtain the same third expression in B. Hence A=B.

One can use separate Fⱼ with separate collisions and exponents pⱼ. Each argument starts with its own comparison. The marks from different arguments stay disjoint and use their own interpretation throughout. The same assertion follows. In particular **one observation taking two different protected values on tuples of periodic inputs forces one of the operators to have the full injection**. This works regardless of the periods on the two tuples.

For one F, even if the uⱼ are arbitrary, the path starting from their cut gives a single K working for the third expression for **all** vⱼ in the image of Fᴷ. The path is chosen before the latter inputs. Thus a protected answer at a tuple from Fᵖ(D₁(F)) excludes every different protected answer on all sufficiently deep images, with the depth then depending on the first tuple and C.

### A single source

There is also a useful conclusion with no collision. If C(Uₜ) is protected, there exists k ≥ 0 such that

    C(Fᵏ z) = C(Uₜ)                       for every closed z.             (5)

Take a path from C(Uₜ) to a protected spelling, marking the supplied call initially at generation zero. Take k at least the greatest generation reached. Interpret the surviving sites of generation h by F^(k−h) z and apply protection and replay. The use of closed z in protection is essential. No equality at a free variable follows from this argument.

## 6. Feeding the result and the whole input back

Put [x₁,…,xₘ] = λh.h x₁ … xₘ and write πⱼ for its projections, m ≥ 1. Take **arbitrary closed** R₁,…,Rₘ. Test the proposed implementation

    W(x,u) = If(x,u,u)
    F x = [ W(x,R₁ x), …, W(x,Rₘ x) ].                                  (6)

Use a literal abstraction of x with the tuple and If templates built in. The third operand ensures that if Rⱼ returns a label it survives whatever the first argument is. In fact by (2) the j-th output has label Aᵢ iff Rⱼ x does. At an unlabelled output, even in partially unfolded syntax, §2 recovers a comparison of the **entire input x**. This is the operational hypothesis we use. Arbitrary Rⱼ alone need not have it.

**Dichotomy.** Either a power of F has a constant labelled tuple as its value on all closed terms, or t ↦ Uₜ for (6) is a closed injection into the fixed classes. In the former case there is one periodic class. In particular the fixed count is always 1 or ℵ₀.

If all coordinates of even one Uₜ have labels, apply (5) to each projection, using the largest depth or 1 if larger. A larger depth works by changing the input. At positive depth the output is a tuple, giving the first case. A constant power has only one periodic class by taking large multiples of the return times, and a fixed point exists by self-application.

**The precise normal Q.** For (6) keep the four-state generators as separate parameters d until the head calculation. With program variables rⱼ take the normal term

    L = λd r₁ … rₘ x h.h Wᵈ(x,r₁ x) … Wᵈ(x,rₘ x)
    Q = λj.j L d* R₁°(j) … Rₘ°(j).

Here Wᵈ uses the formal generators of §2. Each Rᵢ°(j) is normal with j free and restores Rᵢ on supplying I, by the translation in §5. All operands of the leading variable in Q are normal. Thus Q I reduces to the literal F. In weak head order with Uₜ waiting, L actually receives d* and the possibly unevaluated Rⱼ°(I), then Uₜ. This gives a tuple with literal W templates and with test slot exactly Uₜ, regardless of the work still to do on the other programs. The literal test slot is needed for the next argument.

**The second case.** Suppose each Uₜ has an unlabelled coordinate. Assume Uₜ and Uₛ meet with different tags, minimizing endpoint size. Use weak head factorization. At the initial application stop the last operand is Pₜ. From the first marked step until the final supply to the literal F binder the last operand is Uₜ up to β. More precisely in the deterministic prefix it remains **literal** Uₜ. The setup of Pₜ Pₜ carries this last operand unchanged and Q I is evaluated in operator position. The last supply in L gives exactly the tuple just described.

At an application endpoint both stops cannot be initial since comparing Pₜ with Pₛ gives t=s. A mixed stop would equate Pₜ with Uₛ or conversely. The latter is a tuple with closed entries. Under the outer binder Pₜ has a variable head with final argument x x containing the bound x permanently. This cannot match a closed final entry. With two noninitial stops the last operands give a strictly smaller join of Uₜ and Uₛ. At a binder endpoint compare the tuple entries. An unlabelled coordinate on the first side is unlabelled on both. Direct comparison of the W payloads gives a smaller join of the two original calls in their test positions. This is a contradiction.

### Direct use of the search

The same dichotomy holds **without W** for a tuple of the §3 searches, even using a different table for each coordinate. Use the whole input x as the last argument to each search call, querying it by a fixed projection program when necessary. More generally one may use any closed program of x and a position to supply that response. The last argument here is x itself, before computing any response.

Here is an explicit installation. For each table let s and u compute the test at k on x and the answer numeral at k, respectively. Use, with variables for the generators and for s,u, the normal term

    H = λr d s u k x.Jᵈ(B(s k x, Jᵈ(C(u k)), r r d s u σ(k) x)).

The binders of B and C are fresh, in particular distinct from r and s. The variable r is supplied H itself. Use H H d* s u N₀ x as the component. In Q of §6, pass H too as a parameter r and replace each component of L by

    r r d sᵢ uᵢ N₀ x.

Pass all the sᵢ,uᵢ through the same translation as the previous Rᵢ. All operands in Q are again normal. At the tuple the only pending computations apart from the displayed components themselves are within the sᵢ,uᵢ slots. Their values are the specified programs.

**Comparison on a miss.** Use literal H H d* s u k x, with the specified s,u up to β and k convertible to a numeral. In a join of two such unlabelled search calls at any stages and with arbitrary closed inputs, the inputs join at a strict subterm of the endpoint. Indeed, at an application stop on the deterministic prefix the last operand is exactly the input. At a binder stop the If payload is literal. It is unlabelled so the comparison is direct, giving a smaller join of the two recursive calls. They are again unlabelled. By (3) applied to the suffixes, a hit later on would already be a hit in the search at hand. Thus induction on the size of the endpoint works. This argument does not use a β-normal form of any input or any test.

The proof above now goes through. In the binder case for two U calls, use this strict comparison in an unlabelled component. The argument for the labelled case is unchanged. It is important that the *implementation* is specified. A constant unlabelled value would satisfy the empty table's rule about labels but have just one fixed class.

### Exact answer from the instructions

Take a table as in §3 for each of the m positions, now testing the m projections of the input. Use its actual search program, directly or as Rⱼ in (6). On a partial tuple, with a missing symbol in each unassigned position, fire a row if all its requirements are known and correct. Starting with all positions missing, apply all tables simultaneously. A position with no firing row gets the missing symbol. Information only increases, by consistency and positivity of the tests. This iteration stabilizes in at most m steps. It is a mathematical iteration. For c.e. tables the absence of hits need not be decidable.

A closed input has a partial tuple by assigning just those projections that equal labels. The partial tuple after **one actual application** of F is exactly the result of this table step, by (2) and (3). This even holds when the starting input is not a tuple. If the iteration fills every position, the corresponding power is constant on all closed inputs by monotonicity and the literal tuple output. Otherwise start with a closed tuple of copies of Ω = (λs.s s)(λs.s s). Each copy has no label since it has no binder reduct. Its iterates never have all positions labelled. This excludes the first case of the dichotomy. The fixed count is therefore **exactly**

    1       if every position is filled,
    ℵ₀      otherwise.

For example with one position and just the rules returning each of finitely many labels on itself, the fixed classes **among labelled tuples** are precisely [Aᵢ] for i on that list. The full count is ℵ₀, even on the empty list. Infinitely many distinct inputs are supplied by taking distinct normal tags in the injection, and countability of finite syntax gives the upper bound.

## 7. What this rules out

The table example refutes a requirement of a common position in (1) even when all finite unary operations on the labels are available simultaneously. These positions refer to arguments of presentations with arbitrary constants. They do not refer to common residuals of a redex. A condition requiring disjoint supports for **two** different answers is still blocked by direct substitution. For a finite hypothetical fixed set, choosing the centre of a collision instead of a missing pin, solving auxiliary equations uniformly at both inputs and using mere pairwise overlap supply no missing second answer. A compatible extension of β can already prescribe finite tables on fixed names, as in [Closed signals](closed-signals.md). Here the interpolation works in pure β and the exclusion uses actual β reductions and closed tags.

For the unrestricted problem the most direct consequence of §5 is that a finite exhaustive fixed set can have **no** closed observation with two different protected answers, even allowing a tuple of fixed inputs. The same applies to the larger D₂. A separating computation on syntax does not give this observation. For instance (3) takes an input whose responses can already be queried as labels. It does not turn a β-proof search on the code of an arbitrary input into a λ-query on the input itself. The precise next question is whether actual exhaustion forces a closed observation with two different protected answers. Extending the dichotomy of §6 to arbitrary operators would require a way to expose the input in **unlabelled** cases. Injectivity of the closed action alone supplies no strict subterm comparison in an arbitrary join.
