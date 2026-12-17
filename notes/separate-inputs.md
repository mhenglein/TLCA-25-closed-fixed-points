# Separate inputs and calls under binders

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7796191807) · [Elimination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7796244070) · [Change of variable](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7796318253) · [Boundary](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7796374502) · [Review](../reviews/separate-inputs.md)

Can we keep two answers of the [finite tables](selector-feedback.md) by blocking every recursive path with a separate map that forces uniqueness? A finite collection of such closed inputs forces uniqueness too. But the corresponding step **under a binder** can give infinitely many solutions.

For example let J be a literal [A123](finite-without-return.md#2-normal-generators) list with [A149](congruence-feedback.md) contractivity. Use Church pairs ⟨u,v⟩ with projections L,R. Consider

    X s = J(λb.X ⟨R s,b⟩),                     (1)
    X s = J(⟨s, λb.X ⟨R s,b⟩⟩).                (2)

These stand for fixed equations with λs on the right, and X alone on the left. In both cases **the state after two updates is independent of s**. In (1) there is only one periodic class. In (2) a closed term injects the whole closed β-quotient into the fixed classes. This even works when J is constant on all closed inputs. Then every solution of (2) agrees with every other at every closed argument.

We prove a criterion for finite systems with changing arguments, direct uses of the state, binders at arbitrary depths, the finite tables and separate lists. The criterion concerns the whole set of closed solutions in pure β. No quotient by agreement on arguments is used. The proofs are ordinary mathematics with a focused Lean check of §1. In §6 an unrestricted use of the state can carry the fixed set of **any** operator past a finite tree of calls. [TLCA 25](../research/problem.md) remains open.

## 1. Finite elimination

Allow an arbitrary finite list of closed pairs Jᵢ,Wᵢ and a closed combining program H. A closed call Jᵢ(Wᵢ x) will be called a guard if Jᵢ is [contractive](congruence-feedback.md#1-the-condition). This means that if x and y become equal in the applicative congruence generated over β by all equations

    Jᵢ(h x) = Jᵢ(h y)     for closed h,

then x = y already in β. Use the condition **separately** for each i. Consider the equation

    x = H (J₁(W₁ x)) … (Jₙ(Wₙ x)).                                    (3)

It has exactly one solution class. Indeed freeze the first input at a closed a and solve the remaining equation by a fixed-point combinator, giving a single closed program P with solution P a. Induction on n gives uniqueness at each a, starting with a constant equation. Thus each solution of (3) satisfies x = P (J₁(W₁ x)). For two solutions use the generator with h = W₁ and apply P, then use contractivity. Existence holds for every closed operator. Equivalently (3) may use a packed list and one argument to H.

A finite simultaneous system may be packed as a Church tuple and read by projections. Pack on the output side too, so every periodic point is a tuple up to β. If a positive power has form (3) on closed inputs, the operator has just one periodic class. Every positive multiple still has that form by applying a closed program to the output. Compare any periodic point with a fixed point at a common return multiple. This argument also works for powers on tuples by using projections on an arbitrary initial input.

In fact elimination only needs uniqueness for each single-guard recursion with arbitrary closed postprocessing and preprocessing, since that is how contractivity was used. We have **not** shown that the join of the separate congruences is strict. The proof works with actual closed operations.

## 2. Which systems the test covers

Use finitely many equations

    Xᵢ = λs.Eᵢ(s,X)                                                        (4)

with one state argument each. The state may encode many arguments, and need have no normal form. Denote the simultaneous operation by F. A row body is a finite tree using these constructors.

* A literal unary J as in the example. Different occurrences may use different lists. The **outputs** must be the literal templates with their operands already inside, using a fresh binder. Such contractive implementations exist by the [literal feedback construction](contractive-tails.md#1-contracting-all-the-lists-together). We do not require joint implementation.
* A binary G from one [collection of finite tables](selector-feedback.md#3-literal-gates), including its allowed productive expressions. Again insert the template literally.
* Church tuples of positive length with a fresh head binder, or a binder λb. Its variable may be used throughout the subtree.
* The leaves are either calls Xⱼ U or terminal programs. At first allow **arbitrary** terms in s, X and the local variables as U or as terminal programs. A path stops at a terminal. At a call go to the root of row j, substituting U as its state. No path enters U.

Require each row root to be a constructor, i.e. one of J, G, tuple or binder. This ensures an exposed binder even after the state is supplied. No other application of a constructor to operands is allowed along a path. For example the typing of the tree distinguishes a gate output from an arbitrary program applied to that output. All these conventions concern the chosen writing. Ordinary β-equality of row expressions suffices to transfer the count.

### The test

Take Y = Y(I) from the [erasure lemma](guarded-arguments.md#2-a-general-erasure-lemma), recalled below. Start at **each** row with state a free variable. Follow paths as above with X set to Y and with each new binder opened at its own fresh letter. At a J stop if the entire payload has a closed reduct. This tests loss of **all** free variables, including the initial variable. The test succeeds if these stops and terminal leaves give a finite tree from every start. It is c.e. by dovetailing finite trees with their finite reductions. An infinite path avoiding stops is precisely failure, by finite branching.

**Failure gives a closed injection of all closed β-classes into the fixed tuples.** No restriction on U or on terminal programs is required in this direction.

**Success gives one periodic tuple** with the following condition. Use the finite trees, this time leaving fresh tuple parameters in place of Y, independently at each use. More precisely use a new vector parameter for the X in each row entered, retaining earlier parameters in the substituted state. At each reached terminal its expression can be written up to open β as a program in the local names and finitely many guards J′(W(X¹,…,Xᵏ)), with W closed and J′ separately contractive. There must be no other dependency on the parameters at these terminals. No such condition is imposed below a J stop. The J′ need not have the literal shape required on the tree.

Here are three ways to ensure this terminal condition.

1. There are no terminal programs.
2. Updates and terminals use X only through guards with arguments independent of local variables and of s. The rest of each update and terminal can compute arbitrarily with these inputs.
3. Terminals use only L s, local variables and those guards. Every update has form ⟨h(L s,locals,guards), k(s,locals,X)⟩. The second field is unrestricted. Projection reduces a terminal to the required form by induction along its path, even if the initial state is a fresh variable.

The first case permits arbitrary solution-dependent state updates. The second allows direct dependence on local variables even at output positions. The third combines both. The earlier [state-loss criterion](guarded-arguments.md#1-equations-and-count) used states only in the recursive arguments. It cannot distinguish (1) and (2) by the states alone.

## 3. From the test to closed calls

Use the concrete choice

    cᵢ = λb₁…bₙ.bᵢ,                    Ω = (λx.x x)(λx.x x)
    Dᵢ(v) = λr.Fᵢ[ v v cⱼ r / Xⱼ ]
    V = λv k.k D₁(v) … Dₙ(v),           Yᵢ(t) = V V cᵢ (Ω t).

These solve (4) by weak head steps. If a term in vector parameters filled by Y(t) loses a free name by r parallel rounds, it also loses that name with **independent** fillings Fᵖ(X′) for arbitrary p ≥ r and free X′. Indeed [Guarded arguments §2](guarded-arguments.md#2-a-general-erasure-lemma) marks the closed calls, takes a full development and finishes their pending heads each round. Reading the new calls as fresh unknowns gives one simultaneous unfolding per round. The completed rounds overtake the given path. Larger exponents follow by substitution. Use this separately for each of finitely many names and confluence, or use one path losing all of them at once.

In a successful test let d be the largest number of call edges traversed and r a common bound on the rounds at the J stops. In Fᵖ(X) with p ≥ d+r+1 expand the finite trees. At distance j in call edges the X of that row is now Fᵖ⁻ʲ⁻¹(X), with earlier powers retained in its state expression. Each exponent is at least r. At every stop the argument of J can therefore lose all its surrounding names openly. Replacing them by I gives an equal expression depending on X alone. At a terminal apply the terminal condition with the indicated powers substituted. Thus in the whole expansion every dependency on X passes through one of finitely many closed guards. Abstract them outside the local binders and apply §1. This proves the assertion for all periodic tuples.

## 4. A branch with no stop

Suppose a path avoids stops forever. First assume it is **not** eventually made of just gates G and calls. Include every restart of a suffix at a row root with a new free state. At every J on any such path its payload has no closed reduct, even on replacing Y(I) everywhere by Y(t) for arbitrary closed t. Indeed a closed reduct would transfer by §3 to large powers with free parameters. Substitute Y(I) back in these powers. At a restart one may now substitute the former state expression for the fresh variable. The closed reduct is unaffected. This contradicts the original test. Further restarts just discard longer initial segments.

### Descent through constructors

We need two facts about comparison by a common **finite reduct**. Sizes below count ordinary syntax nodes. The facts include open payloads, with the local letters kept free.

* At a literal J, if the first payload has no closed reduct, the result also has no closed reduct. A common reduct with the same constructor on another input gives a strictly smaller common reduct of the two inputs.
* At a gate, if the selected child on the first side differs from every anchor, the result differs from every anchor too. A common reduct with the same gate on another pair gives a strictly smaller common reduct of the two selected children.

For J the original wrapper has a surviving occurrence in every reduct. Replace its filling by a fresh variable. The wrapper head is the fresh bound name of J, so no reduction can use its filling as a binder. Erasing all these copies would persist at a cofinal [finished forest](finite-without-return.md#cofinal-finite-forests), whereas every front expansion passes the payload to the next level. Thus the nonclosure persists. For the smaller join use the [unfinished comparison](selector-feedback.md#4-how-comparisons-descend) with score one on the first input description and zero on the other input and on every raw print. The proof applies directly to A123 with its two generators, the same five and three head steps, and uncompressed sizes. All raw prints are closed, so without a smaller input join the scores must agree, a contradiction. This also explains why endpoint comparisons for a different implementation of the same kernel are insufficient.

For G use [the two scores](selector-feedback.md#5-what-one-selected-argument-suffices-for). In the inner comparison weight the first side's tests pᵢ by one and the other tests by zero. Use zero on boxes, inner labels and raw prints. A test is a rigid tuple. Every printed test has only anchor arguments modulo β, even for the productive expressions. A conflict with a test on the other side of the gate would give the desired smaller child join by stripping the tuple. Thus the first side's K labels score one against zero on the second side and the printed labels. In the outer comparison put weight one on those first K labels and zero elsewhere. The unequal scores are impossible. Against an anchor use the same comparisons with zero on its inner label and box. Here and for J, the proof needs coherence of weights only for **smaller joins** of payloads. The wrapper head is fresh for open arguments too. All indices used here have closed spellings, so raw prints are closed. Even a β-equivalent open spelling would give prints with closed reducts. No inference from agreement on closed substitutions is being used.

Along the path, every G has a selected child different from every anchor. To see this look ahead to the next J, tuple or binder. The J result cannot be closed. A tuple is solvable. A binder on this path exposes at least two leading binders, since its body either starts with a constructor or calls a row with such a root. An anchor has just one and then diverges at weak head. Move backwards over the intervening finite run of gates and calls. A call equals the corresponding row body by fixedness and each gate uses the second comparison fact.

### Comparing the solutions

Fix inequivalent closed t,u and consider readings of the same path and its restarts at Y(t),Y(u). States may differ. Compare corresponding expressions on the path, including full calls. Also allow the pure Yᵢ(t),Yᵢ(u) at the rows visited. Minimize the size of a common reduct over all such comparisons, if any exist. Use [weak head factorization](../research/claims/C019.md) as in [Guarded arguments §4](guarded-arguments.md#4-comparing-tags-on-this-path).

* A pure call before consuming the last payload still ends in a reduct of Ω t or Ω u. Their equality would equate the tags. After consumption there is a literal state binder. Strip it at a common fresh name to obtain a smaller comparison of restarted row bodies.
* A full call before consuming the state ends in a reduct of its state. Its operator gives a smaller pure comparison. After consumption it reduces from the row body. This case exposes a binder while the preceding case is an application. Use the first constructor of that body **on the same endpoint**.
* At a tuple or binder take the smaller comparison at the selected child, opening local binders with the same fresh letters. At J or G use the strictly smaller join just proved.

These alternatives exhaust the path and contradict minimality. In particular the closed program t ↦ Y(t) gives the claimed injection. Using only β-injectivity of a constructor would have missed the strict size decrease.

## 5. A cycle of gates alone

Here the ordinary driver can meet a productive print. Instead we use the [separate driver for a selected input](selector-feedback.md#5-what-one-selected-argument-suffices-for) with the **state and tag passed together**.

An eventual path of gates and calls gives a directed cycle of rows, each with a path of gates to a call of the next row. Take a simple cycle. Solve the other rows by a tuple fixed point depending uniformly on these rows. Split the selected paths into single gates by adding intermediate functions of the state. Each new function has a defining equation with its own λs. Eliminating the added equations by substitution restores the original cycle. Suppressing which side is selected, the resulting equations have the form

    Xᵢ = λs.Gᵢ(Xⱼ(Uᵢ(s,X)), Bᵢ(s,X))

where j is the next position. Both Uᵢ and Bᵢ may be arbitrary programs. In particular the extra steps can pass the same state unchanged.

Use the same closed normal generator tuple d* as for the gates, the normal one-binder tags τᵢ and a tuple of variables v. Form normal halves

    Rᵢ = λp v d e z a.bodyᵢ,                Zᵢ(P) = Rᵢ P R₁ … Rₖ d* I τᵢ.

The last λa.bodyᵢ displays the literal gate with d free. The penultimate z is unused. In its selected position put the literal child

    vⱼ P′ v d e τⱼ,        P′ representing ⟨Uᵢ(L p,X), R p⟩.

Here R in R p means second projection. In the other argument represent Bᵢ(L p,X). In both representations the row functions Xₗ are λs.vₗ ⟨s,R p⟩ v d e τₗ. To keep the representations normal before installation, replace every application M N in these two expressions recursively by e M′ N′. At I this gives exactly the desired terms up to β. Leave the selected child's spine untouched. Thus

    Xᵢ(t) = λs.Zᵢ(⟨s,t⟩)

solves these equations, by computation inside the gate after the literal head steps. More generally the next packet has second projection R P for every P by β.

Here are details of the comparisons affected by the packet. Take **all closed packets**, including nonpairs. Compare calls Zᵢ(P) against an anchor or an installed productive description, or against Zᵢ(Q) with R P and R Q inequivalent. Minimize compressed endpoint size with the same normal atoms as in [Selector feedback §5](selector-feedback.md#5-what-one-selected-argument-suffices-for). Upon reaching the gate binder use the selected-coordinate scores of that section. The required smaller conflict is now on the next position and its packet. No comparison of first projections is required. For a productive description the [open head lemma](selector-feedback.md#2-expressions-to-recognize) gives a gate with both children again productive before reaching any binder. At that gate binder the same scores apply even if its table differs.

At an application endpoint, a pending head after consuming P has only normal atoms left to consume. As in [the pending calculation](selector-feedback.md#stops-before-a-binder), it cannot be a compressed atom. It has fewer leading binders than a half, at least two, with unused penultimate binder. This excludes the generators too. Contracting the next application with a single atom strictly decreases size. At the initial stop the literal spine gives a common reduct of the packets in a two-call comparison. Against an installed productive expression use [restoration of the free head](printed-answers.md#restoring-the-free-head). The only possible surviving marks in this spine are inside P. The other operands and halves are normal and every prefix application can still expose a binder. Restoring marks inside P leaves the driver able to expose a binder for **any** packet, contradicting the required open free head. An anchor cannot have an application reduct. This rules out every conflict.

It follows by application at I that each original cycle component determines t. Reinstalling the other rows yields the injection into the full solution tuples. Together with §4 this finishes the failure case.

## 6. What is visible in the state

In (1) the second iterate is independent of s openly. More directly the first J payload on Y(I) is closed up to β, by expanding X once under λb. Indeed the further state is ⟨b,c⟩ under the next λc. This is a successful test without terminals. In (2) each J explicitly stores the current state, first the free input and subsequently a pair ending in the latest fresh variable. The path therefore never stops. For pointwise agreement take the list repeating all closed pairs with contractivity as in §1. Applying any fixed X to a closed state gives J on a closed argument. There is no such collapse on opening the binders.

**What a terminal can do.** With updates and terminals both unrestricted take any closed D and put

    X₁ = λs b.X₂ ⟨I,X₁⟩,                  X₂ = λs c.D ((R s) I I I).

Even the tree with no J test terminates. But u = X₁ I I I satisfies u = D u. Conversely X₁ = λs b c.u with X₂ the displayed constant row solves the system at every such u. These maps are inverse up to β since the equations give X₁ = λs b c.D u. Thus the exact count for every D occurs in this unrestricted case. At D the identity, termination alone would give a false uniqueness verdict.

Consequently the open question about single operators cannot be reduced to eliminating recursive paths of the displayed kind while ignoring the programs at their ends. Even interpreting a state transition as data transport requires a check on its eventual use. Can the no-stop argument survive when a constructor **applies** its recursive child before storing it? That operation can consume the binder that protected the comparison in §4.

## 7. A decidable case

Give each row finitely many state fields, at least one. Its body is J on a Church tuple of selected state projections and one expression λb.Xⱼ U per outgoing edge. Use I in place of an empty tuple. U is a tuple for j with entries from the old projections, the fresh b or I. Copies are allowed. Use ordinary Church projections even on an arbitrary initial state.

Mark the positions read by a row as follows. Start with all positions at all rows. Update simultaneously, keeping at i the explicitly displayed fields and those sent by some edge to a currently marked field. Iterate to stability. Equivalently a position can reach a display by following copies, or can be copied along an infinite path. This is the greatest fixed point of the update by finiteness and monotonicity.

Start at each row with **all positions active**. On an edge the new active positions are copies of active positions and occurrences of the fresh b. Stop at a row iff none of its active positions is marked. Test for an infinite path without a stop by cycle detection on the finite graph of rows and subsets. It exists exactly in the infinite case.

Indeed at a particular visit test the current J with all its enclosing names free. Only active positions can refer to them. In deeper expressions the **new** b's are bound relative to this test. In a finite unfolding with fresh unknowns at the frontier, a dependency on an enclosing variable remains precisely if an active position is copied to a display or to a frontier state. To see this, reduce projections of constructed tuples first. A projection of the original free state has that state at its head. Frontier calls have free heads, tuples preserve every field, and the wrapper argument in §4 works for each free letter separately. By §3 and substitution of Y(I) into the free unknowns, loss at Y(I) is equivalent to loss at some finite depth. Finite branching gives exactly the marking criterion. Open the binder on moving to the next visit, which now counts b as active. Every reached terminal is a display with no unrestricted solution input, meeting §2.

In the [two-field check](../results/separate-inputs/check.json), 16,132 of 70,720 systems had infinite count even though no path kept any original field forever. Infinite persistence of a particular argument would miss all of them.
