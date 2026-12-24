# One common fixed point and all equations over a binary operation

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830536964) · [Words](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831011641) · [Systems](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831038526) · [Cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831147754) · [Checks and objections](../reviews/common-arguments.md)

Take two closed injections f,g. Each has the **same unique periodic point p**. Even require their images to intersect just at p. Can f after g have other fixed points? Here it has a closed injection of **all** closed β-classes at each positive least period. In fact we give one binary H whose different rows can do this, and count every finite system using this H, arbitrary closed constants, and variables repeated arbitrarily. A strict cost comparison uses both arguments of H. Tracking only its second argument would leave an unbounded cost.

All statements concern finite untyped terms and pure β. Write equality for conversion unless literal syntax is specified. A closed injection is a closed λ-term respecting and reflecting equality on all closed terms. For tuples use Church coding with a fresh head and a field for each coordinate. The equations allow divergent solutions with no prescribed observations. We give ordinary proofs and [conditional Lean tests](../experiments/captured-arguments/common_lean.py). The unrestricted [Problem 25](../research/problem.md) is open.

## 1. The claims

Use δ=λv.v v, Ω=δ δ, I=λv.v, and ⟨u,v⟩=λs.s u v with s fresh. A row is H_z(x)=H z x. Let U₀,U₁,… be a uniformly computably enumerable sequence of sets of closed terms, saturated under β. There are two forms of the construction.

**Prescribed rows.** There is a single closed binary H, with one specified closed p, such that

1. H_z(p)=p for every closed z. On all closed classes

       H_z(x) = H_w(y)    iff    x=y and (x=p or z=w).                    (1)

2. For each enabled z, meaning z∈⋂ᵢ Uᵢ, the only periodic class of H_z is p. For every other z the row has a closed injection at each positive least period. At period l this means an injection on pairs of an l-way selector and an arbitrary closed label, with the operator acting by cyclic permutation of the selectors.
3. A nonempty composition of rows has p as its only periodic class if all keys are the same enabled class. In every other case it admits such injections at all periods. Even for a word of maps x ↦ H_(qᵢ x)(x), with **arbitrary** closed qᵢ, the injection conclusion holds if the qᵢ p are not all one enabled class. No converse for these maps is asserted.

**An operation on which all finite systems can be counted.** Use instead a version with exactly the following enabled keys.

    p,       Ω z    for z∈⋂ᵢ Uᵢ.                                        (2)

Equations (1) and all the row and word conclusions still hold. Taking each Uᵢ to be the set of z convertible to a numeral e for which some n satisfies a decidable predicate R(e,i,n), with the same R at every i, gives arbitrary Π₂ schedules on the keys Ω ē. Here Π₂ means defined by ∀i ∃n R(e,i,n). In particular choose two distinct enabled keys to obtain f,g in the first paragraph.

Consider a finite system of simultaneous equations on **closed** classes with one expression for each unknown, built by binary H, the unknowns and arbitrary closed constants. Constants can themselves refer to the finished program. There are no constraints on equality among inputs. Then either there is exactly one solution or there is a closed injection into the set of solutions. The criterion in §5 uses only the finite graph, equality of the constants, their membership in the enabled classes and comparison with p. This is a mathematical criterion. It is not an algorithm for the latter tests.

For systems with no cycle made solely of assignments Xᵢ=Xⱼ, in the first case there is only one periodic point, in the second there are injections at all positive least periods. This includes x ↦ H_x(x). Unlike H_p, it admits all these injections despite having the same key at p. The point p is fixed by all the rows. No inverse of H on arbitrary terms has been assumed.

The construction extends [Stopping printers §§1 and 3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/stopping-printers.md#3-a-prescribed-set-of-parameters-with-one-solution). That construction has a key-dependent base value and uses the first projection of its kernel. We deliberately lose that projection at p. We also use a different argument from [the count for copying and unordered trees](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/diagonal-absorption.md#4-exact-counts-for-systems-of-trees). Here a live argument can have infinitely many distinct sources of unbounded comparison cost even at a specified target. In particular a syntactic cycle with an argument preserved by an injection need not give more than one solution.

## 2. A list with one exceptional block

### Comparison and syntax

For closed terms write d(X,Y)≤i if X reaches a common reduct with Y in at most i parallel β rounds from X. There is no bound on the path from Y. Advancing X cannot increase d. To change Y to Z one may add d(Y,Z). These statements follow from [the parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean) and allow idle rounds. We never change a right-hand spelling for free on the basis of conversion.

Use the [C021 list](../research/claims/C021.md) with literal installed abstraction L(v), and set

    p = L(Ω),           H_z(x) = L(⟨z,x⟩).

The latter specifies the literal body after applying H to the two inputs. For C021 the kernel on closed terms is the equivalence generated by β and the printed links. The additional [directed projection](../formal/FrontierResearch/Directed/Project.lean) says that d(L(v),L(w))≤i implies d(v,u)≤i with u literally w or a **raw** list end. This covers intermediate binders, not just completed expansions.

Number closed syntax effectively. Use the closed interpreter spellings Dᵢ=Eval(ī) on canonical Scott numerals, β-equal to the terms numbered i. Fix the following particular terms using the text of the final list.

    a = D_{#p},         E = D_{#(λy.L(y))},        R_k(v)=E ⟨k,v⟩.

There is a common finite b₀ with

    d(a,p) ≤ b₀,           d(R_k(v),L(⟨k,v⟩)) ≤ b₀                       (3)

for **all** closed k,v. In the second inequality lift a comparison of E to the displayed abstraction through application, then pay one more round to reach the installed body. In particular no uniform cost is assumed for arbitrary spellings of p.

### What is printed

Print Ω against each ⟨k,a⟩ with k=Dⱼ ranging over all such codes. These are called anchor links. Also print trial links, each with one end Ω. Failed checks give Ω against itself.

In the prescribed version a trial at level m≥1 gives a key k=Dⱼ and finite certificates of membership of k in U₀ through Uₘ. In the version (2) allow the one literal key a unconditionally. All other trial keys are Dⱼ for terms whose **numbered syntax** is Ω z, with the membership certificates required of z. This gives the needed programs even though p is computed from the list being specified. No other representative of p is used as a trial key in (2).

In either version the trial also gives a nonempty finite cycle of indices and finite comparisons, with subscripts s read cyclically. Write Vₛ for D at the s-th index. Require

    d(Vₛ,L(⟨k,Vₛ₊₁⟩)) ≤ m          at every s.                            (4)

For each valid trial and **each** phase s install the link

    Ω   ~   ⟨k, R_k^m(Vₛ₊ₘ)⟩.                                           (5)

The spelling on the right matters. The m layers are inserted even if s+m wraps many times. By (4) it has second component equal in class to Vₛ.

These are simultaneous specifications by finite syntax, as in [the literal dispatch](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/stopping-printers.md#the-list-and-what-a-comparison-sees). To spell out the implementation, number trials with a selected phase, including every possible set of finite evidence. Use even and following odd addresses for a link, with odd addresses also linked to themselves. A program given a trial-checker index can construct the text of the compiled list with that index in its evaluator, hence p, E, a and the terms in (4). Apply the ordinary program recursion theorem to obtain the checker index with this behavior. This compiles fixed finite code. Checking a proposed reduction is syntactic. There is no need to run the code being checked. Membership witnesses are likewise finite. All trials terminate. There is no quotation of a runtime argument of H.

Require the **first binder** on deterministic weak head reduction of a raw end to be exactly its displayed pair, or the end to convert to Ω. Here are details to ensure that an arbitrary computation delivering a code leaves no pending work around the required numeral. For Scott zero and successor use 0=λz s.z and S(t)=λz s.s t by insertion. With Turing's Θ use

    Θ (λr n t f.n (f t) (λu.r u B(t) f))

on a computed count, initial accumulator and continuation. For B(t)=S(t) starting at 0 this passes a canonical numeral to the continuation. At each step the head examines the count with two exits, never the accumulator. For a count merely convertible to a numeral, first reason with fresh exit names as in the cited construction. The selected exit is forced by confluence and head factorization and any remaining predecessor represents the predecessor numeral. Then substitute the actual exits. Accumulate the syntax indices for E, k and V in this manner, putting Eval on the resulting literal numerals **without calling it**. For the m layers start at Vₛ₊ₘ, take B(t)=E ⟨k,t⟩ and finish with λu s.s k u. Use the same device for the two codes of an anchor. Choose the branch by continuations, so no earlier head stop lacks its required arguments. The unnormalized indices of C021 still compute the prescribed addresses. This is why the right ends may be used even in the presence of arbitrary reductions under binders.

### Kernel and enabled rows

The anchor links give H_z(p)=p. At any valid trial (4) gives Vₛ=H_k(Vₛ₊₁). By (5), H_k(Vₛ)=p for **every** s, so every Vₛ=p. This is a statement in the finished list, with no prior claim that a trial cannot involve the program itself. Thus every link is either reflexive or joins Ω to a pair with second component p up to β. All such pairs are covered by the anchor links. Pair cancellation and the distinction of Ω from abstractions now give (1). The [Lean calculation](../experiments/captured-arguments/common_lean.py) also derives the forward direction of (1) by directed projection given the links, (3), (4) and first-binder format.

Given an enabled key, select **one allowed spelling** k of that class for which every level is available. In (2) the alternatives are disjoint since Ω z cannot reach an abstraction. Every actual finite periodic orbit of that row can be numbered by closed representatives and read in reverse order. For the decoded Vₛ the comparisons (4) then hold at some common finite m by confluence. Take m≥1 and supply all its membership witnesses. The trial conclusion makes the orbit p. Conversely for a non-enabled key there is a common finite bound on all trial levels with a convertible key. For the first version use the first missed test. For (2) use cancellation on Ω z, or absence of any such trial key. No bound on the number of aliases or on the costs of converting them is needed.

## 3. Comparing a guarded call to p

### Simultaneous calls

Use a finite list of rows with literal outputs Tᵢ(x)=L(⟨Kᵢ(x),Yᵢ(x)⟩). In the uses below Yᵢ is a closed constant or one child call and Kᵢ can even use the child as an argument to arbitrary closed code. Keep one formal field xⱼ per required child, making separate copies in the list if necessary. Field j refers to row d(j) at an updated tag σⱼ(t). Each σⱼ is normal on a free t, by insertion. There are no assumptions on the reductions of closed t.

Use selectors πᵢ for the rows and a closed normal code C for Q with C I →* Q. For example recursively prefix every application of Q by the same fresh variable, and abstract it. For a delay h use

    Q = λe x₁ … xₙ.e T₁(x) … Tᵣ(x),
    Jⱼ(r,d,t) = r Iʰ r d π_{d(j)} σⱼ(t),
    U = λr d e t a.d I e J₁(r,d,t) … Jₙ(r,d,t) a,
    N = λu₁ … uₕ.U,              Xᵢ(t) = N Iʰ N C πᵢ t.

The u names are unused and Iʰ indicates h separate arguments. Jⱼ denotes inserted syntax, and the row-index function d(j) is static in this display. The code, selectors and halves are normal. When deterministic head reduction consumes the last argument, the first binder is literally

    Vᵢ(t)=λa.C I πᵢ x₁ … xₙ a,           xⱼ=X_{d(j)}(σⱼ(t)).

On free fields Vᵢ reduces to Tᵢ by decoding, selecting and applying the row abstraction to its fresh formal a. There is no η. Take c₀ bounding these finite open paths for all rows. It is independent of h. In particular Xᵢ(t)=Tᵢ(x) openly. We use h>max(b,c₀), with b≥b₀ specified below.

If d(Xᵢ(t),L(z))≤i the first h nonidle rounds on the spine are compulsory. Until the h dummy binders are gone, one parallel round can remove at most one. Its only other work is in the tag, which may diverge. After these rounds advance the left side through its release. There is t′ with t→*t′ such that

    d(Tᵢ(x′),L(z)) ≤ i−h,         x′ⱼ=X_{d(j)}(σⱼ(t′)).                  (6)

Here i≥h, and any extra rounds before the last dummy contraction can only reduce the available allowance. The same conclusion holds after first extending a comparison to the right target L(z) at a stated cost. In [the test](../experiments/captured-arguments/common_lean.py), `lastTick`, `cost` and `release` keep the tag changes and the exact parallel bound before the final release, for arbitrary normal head programs.

### The rank condition

Mark a collection of calls by their row and allowed tag families, closed under reduction of the tag. One may also mark constant leaves already known to differ from p. Give each marked position s a rank r(s,k)≤b for every trial key spelling k. Require the following **only at a proposed hit Xᵢ(t)=p**.

* In (6) the second component Y of the exposed pair is again marked, say at position d. This includes a marked constant. The current key is K.
* For every trial of level m>b with K=k up to β, either r(d,k)<r(s,k), or K itself is a marked value and k is **literally a**, the one code of p. In the latter case we can use the first field instead.

If these conditions hold, every marked term differs from p.

To prove this, at each marked s allow the following right targets, all equal in class to p.

* a.
* R_k^j(V) for any phase V of any valid trial with level m and key k, provided

       m ≤ b    or    j > r(s,k).                                         (7)

There is no bound on m. In particular a fresh print in (5) qualifies since j=m. Suppose a marked value equals p. It compares to a at a finite cost. Minimize the directed cost i over all these comparisons at all marked positions, tags and allowed targets. A marked constant is impossible by its class.

Append a comparison of the right target to an installed list at cost at most b. At a use (3) with p=L(Ω). At a positive j use (3) on the outermost R only, with literal input ⟨k,R_k^(j−1)(V)⟩. At j=0 we have m≤b by (7), so use (4) with its own next phase V′. Apply (6). The new comparison of installed lists costs at most i+b−h<i. Now apply the directed projection to the **left** pair.

1. An old right input Ω is impossible. An old right pair gives both field comparisons at the new cost by stripping a binder and a neutral spine. Thus K=k up to β. For m≤b the second field is again allowed, including V′ at j=0. Otherwise we either decrease the rank when j falls by one, preserving (7), or use the marked first field with target a.
2. For a raw end the projected comparison reaches a binder. On the right this binder descends from its deterministic first binder. This follows by exact [weak head factorization](../research/claims/C019.md) and determinism. Ω is impossible. Strip the displayed pair. The second field gets target a or **a new full expansion** of length m′ at level m′, both allowed.

This contradicts minimality. In particular the right path may reduce every guard, erase parts of its prints and pass through arbitrary pending binders. We charged the change to an explicit installed list by the rectangle **before** projection. We did not read off a sequence of matching head events from the right path. The proof in Lean uses `split`, `prepare`, `cheaper` and `outside` on this actual directed relation, with the specified dispatch, link, rank and release hypotheses.

### Separation

Suppose a comparison d(Xᵢ(t),Xᵢ(u))≤i is between inequivalent allowed tag classes at a marked row. At an application endpoint the last argument is a reduct of both tags, impossible. Until the head consumes it, restricted steps can only reduce inside that argument. Once consumed, the result is a binder. This also follows by exact factorization. At a binder endpoint on the right we have a reduct of Vᵢ(u). Append its decoding at cost ≤c₀. Apply (6), now comparing to Tᵢ on the right. The new cost is ≤i+c₀−h<i.

If the left second field is marked, a raw source in the projection is impossible. Indeed all such second fields are p up to β, contrary to the preceding result. Therefore we obtain **both** old-field comparisons at the new cost. We can follow a designated child in either field if it is supplied literally. For updates preserving tag inequality this gives a cheaper comparison at that child. On any directed cycle of such marked edges, minimize over rows of the cycle and all unequal allowed tags to get a contradiction. Separation propagates to any marked predecessor with a path to the cycle. See `old`, `lastApp`, `contact` and `recover` for the two possible endpoint shapes and the one-step comparison. They do not assume that β-equal tags have a canonical representative.

Use arbitrary closed tags with the identity update for fixed points. For period l>1 take all terms equal to pairs of an l-way selector and an arbitrary closed label. A rotation by e positions is represented on a free t by

    t (λi v s.s (i π_e π_{1+e} … π_{l−1+e}) v),

with the subscripts modulo l. Identity is also allowed by just using t. All these updates preserve and reflect equality of the indicated tag classes, even for nonnormalizing labels. Thus a closed abstraction over a label gives the claimed injection whenever the cycle argument applies. In a system the tuple at phase i uses the tuple at phase i+1 on its right sides, so the operator acts by the inverse rotation.

## 4. Words of rows and arbitrary feedback

Write Fᵢ(x)=H_(qᵢ x)(x). For a nonempty word of length n take n rows arranged in a cycle, each using the next row y, with literal output L(⟨qᵢ y,y⟩). Mark them all. Use the identity update on all edges except the last, where we use one rotation (or identity at period one). The first row alone will realize the desired periods for F₁∘…∘Fₙ.

At a hit Xᵢ(t)=p the right child y must be p by (1). This holds again for every reduct t′ of the tag. The key at that node is therefore qᵢ p in class. For each non-enabled key among the finitely many qᵢ p, include a bound on all its trial levels in b. Also take b≥max(b₀,n). If these keys are not all one enabled class, at any trial level m>b the edges with key equal to its trial key k cannot form a cycle. Give row i rank equal to the length of its initial run of consecutive such matches, with zero if it does not match. For a key whose trials all have m≤b use zero throughout. The rank is bounded by n and decreases upon a match at large m. The rank condition holds. Separation follows along the right cycle. The first row realizes every least period with injection on the labels, and the rows are jointly realized by closed programs.

For constant qᵢ this proves the remaining cases of the claim in §1. If all such keys are one enabled class, a periodic point of the word is periodic for that row and hence p. No such implication has been used for arbitrary qᵢ merely agreeing at p. The cost comparison tracked y as an argument of the row. It did not cancel qᵢ.

## 5. The graph rule for arbitrary repetitions

Use the version (2). Start with flat equations Xᵢ=H_{Aᵢ}(Bᵢ) where each operand is a variable or an arbitrary closed constant. Draw left and right edges according to Aᵢ and Bᵢ, with constants as terminal vertices. No choices of representatives are made at unboundedly many inputs here.

### Which variables can differ from p?

A marking of variables is a proposed set of coordinates different from p. Mark the constants exactly when different from p. Use the following two tests.

1. A row is marked exactly when its **right** target is marked.
2. At a marked row call its key specified if the left target is a constant, in which case use that constant, or an unmarked variable, in which case use p. If the left target is a marked variable leave the key unspecified. **Forbid** a cycle of marked right edges whose keys are all specified and equal to one enabled class.

Every solution passes. The first test follows from (1), the second by periodicity for that enabled row. A marked variable actually has an abstraction reduct, so if realized it could only have a non-enabled class by (2). The test itself does not assume realization.

There is a greatest passing marking S. For instance take the union of the markings of all solutions and of all passing proposals. A solution exists by the simultaneous fixed point theorem. The right-edge test commutes with unions. A forbidden cycle in the union would be marked throughout in one of its contributing proposals, by following the right edges from one marked member. An unspecified key there stays unspecified in the union, so the same cycle would already be forbidden. Equivalently one can check all finitely many proposals. No test asks for a bound on arbitrary fixed-point proofs.

### Every passing marking is realized

Fix **any** passing proposal. Assign p to unmarked variables. All their equations then hold because their right targets are p, regardless of their keys. Use the simultaneous calls of §3 at marked rows only. Literal operands are the indicated child calls, constants, or p at unmarked variables. Use identity updates first. Mark all these row calls and all non-p constant leaves.

Choose b≥b₀ at least the number of rows and at least the bounds on trial levels for each non-enabled specified key. For a spelling k having trials at levels greater than b, consider the right-edge graph restricted to sources which are marked rows with specified key equal to k. It is acyclic. A cycle would be monochromatic, and a specified key supporting a trial above b must be enabled. Take r(s,k) to be the maximum number of consecutive edges in this restricted graph starting at s. It is at most the number of rows and falls at each such edge. Use zero for other k.

At a marked row the right child is marked by test 1. A trial match at large m with a specified key decreases rank. With an unspecified key, the first field is **itself a marked child call** having a binder reduct. It cannot match any Dⱼ for Ω z. The only remaining trial spelling is literally a. To be precise, each such marked variable is a call of §3 with some updated tag. Finishing the h dummy steps, supplying the normal seed, code, selector and tag exposes Vᵢ regardless of the tag. Thus it has a binder reduct and confluence excludes equality to any Ω z. Marked **constants** need no binder test. They give specified keys. Now the comparison of the first fields has left cost at most i+b−h, strictly below i. It is a comparison to a of a new marked call, even if that call is of the same row or uses a changed tag. Thus the second option in §3 is available. This is the place where having just one spelling of the key p in trials is important. Anchor links may use arbitrary key spellings since their other field is always a. The argument proves that every proposed marked value is different from p, without assuming the result for any of its children. It still works with the tag rotations of §3.

### Counting the tuples and their coordinates

Use the graph induced by S on the variables, including **both** edges when their targets belong to S. At an unmarked variable every solution has p. At a marked variable with no path to a directed cycle in this graph, ordinary evaluation in dependency order gives a unique class even across solutions having different markings. At each remaining variable follow a path to a cycle. Use the realization of S with all tags. Separation in §3 follows the chosen left or right field. It gives a closed injection in the value of **each** such variable, simultaneously in the same tuple. This proves the exact one-or-infinite assertion. It also holds within each fixed marking using its own induced graph.

For example the single row X=H_p(X) has no marked proposal. In X=H_X(X) the marked proposal passes. It is the first field of the genuine old pair which pays at every possibly expensive trial match. More generally, an equation X=H_X(c) for a constant c≠p has its only dependency in its first field. Every value must be marked and separation follows that left edge.

### Nested expressions, aliases and periods

For an expression with nested H introduce auxiliary names for its subexpressions. At fixed points these equations have unique prescribed expansions, and projecting away the auxiliaries is inverse on classes. Eliminate constant rows and chains of pure assignments first. A cycle consisting only of assignments admits arbitrary common input, giving a closed injection by solving the remaining equations with that parameter by ordinary simultaneous fixed points. No claim of all periods is made for such cycles. For instance the identity has only period one.

Without such a cycle, each reference expands along finitely many assignments to a constant or a row headed by H. Use the resulting flat graph for the fixed count. To obtain exact period l when it has a marked cycle, give each **original** dependency a rotation of one position and edges used only to define subexpressions the identity update. Combine rotations by addition along eliminated assignment chains. At a leaf this means advancing the tag once for a reference to an original variable, plus once per pure assignment followed to its definition. Section 3 allowed separate occurrences, also for different rotations to the same row. Restore the original assignment rows at their corresponding offsets. For Xᵢ=Xⱼ put Xᵢ(t)=Xⱼ(σ(t)) with σ the one-step rotation. Iterating gives the stated offset along the whole chain. For example X=H_(H_A(X))(C), with A,C constants, uses Y(t)=H_A(X(σ(t))) and X(t)=H_(Y(t))(C). The reference to Y within this right side has no rotation. In general evaluate a subexpression at t with each original variable reference evaluated at σ(t). Induction on its syntax gives exactly the auxiliary value at t. The tuple at tag t is then the original operator on the tuple at the next tag. A cycle cannot be contained just in proper subexpression descents. Hence an original coordinate separates the tags. This gives the specified injection and least period l. With no variables the tuple has just one class.

For the converse take a periodic tuple of any positive period. Keep every phase, giving each auxiliary the value of the corresponding subexpression at the appropriate phase. Mark a flat coordinate if it differs from p at **some** phase. The right-edge test follows because each edge shifts by a permutation of the phases. On a forbidden cycle all the keys at all phases would be the specified common enabled class. Going around sufficiently many times returns to the starting phase, so every such value is periodic for that row, a contradiction. Thus this marking lies in S. If the induced graph of S is acyclic, evaluation forces the very same values at every phase. This proves the periodic claim in §1.

In particular all closed terms are included when the system acts on Church tuples by reading projections and returning a tuple. Every periodic term is in the image up to β. At such terms projections and reassembly are inverse. Equality on a family of closed observations has not been substituted for equality of terms.

## 6. Scope

The [tests and review](../reviews/common-arguments.md) distinguish three arguments. The installed list with its guarded links gives the exceptional block. The bounded rank and directed comparison exclude a hit to p, even if recursive calls are duplicated elsewhere. Only after that exclusion do both literal fields of the old pair become available for separation. The second step is essential. Ordinary joint cancellation off p alone gives no lower bound on how many solutions avoid p.

This is a class of equations with arbitrarily complicated constants, including repeated inputs, and with a programmable set of one-point rows. A general closed λ-term need not be given by these equations. Even in the feedback case the argument has a remaining gap when all the qᵢ p agree at an enabled key but there is no rank or first-field return. The precise question is what extra information from a second solution could force a bounded comparison to a marked child in this case.
