# Can the last instruction be protected by the order of contractions?

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7859669210) · [First result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7859782938) · [Checks](../reviews/instruction-order.md)

The [one-list program](meeting-prefix.md) has one or two closed fixed classes. Can a proof identifying the two proposed classes be shortened by eliminating its most expensive instruction? We examine this in pure β, allowing reductions under binders and divergent terms.

* From **one fixed contraction** at a spelling of M we can project to any parallel selection of redexes at any reduct of M. In the actual program we can use one fixed right arm of a negative trial to reach any such selection in **any closed spelling of the default**, even simultaneously in several spellings. The opposing arm varies. This obstructs assigning a permanent instruction bound to each contraction.
* Two fixed parallel rounds cannot realize all pairs of rounds. We give a bound on how many different selections the second can make after copying. And the universal one-step right arm necessarily stops adding work under pure repetition with **one** opposing arm. The reason extends to arbitrary developments that leave only old redexes.
* With a different fixed comparison we realize the large alternative of [Terminal forks §5](terminal-forks.md#5-the-alternative-actually-reached-at-a-first-disagreement) using **only approved instructions**. Its early operand can open quadratically many copies of the very same D D, leaving the tags in positions that can be selected in finished fields. On one selected path the rate can be any prescribed integer. The normal code supplied after D D is different from the protected Q.

These are ordinary proofs. The last example meets a necessary history bound without supplying the required shortest display to literal D D Q. The [spectrum](../research/problem.md) is **open**.

## 1. The order test

Use finite multisets of natural numbers, added by multiplicities. Compare at the largest index of disagreement, with fewer copies smaller. This is a well-order, for example by writing the corresponding sum of decreasing powers of ω. Write [j] for one copy of j.

Here is a sufficient test specifying what a proof by this order would need. Take the [routes](release-balance.md#1-the-terms-and-the-paths) reaching the protected call P, continued by its canonical choices. Suppose each such route at a raw print or a trial input has a multiset cost. Under a merger there are such routes at raw prints by [the threshold argument](meeting-prefix.md#4-the-first-exit-of-an-approved-input). Require the following two properties under that hypothesis.

1. From a minimum raw cost m one obtains an approved negative trial of index j and a route at its input of cost c with c+[j] ≤ m.
2. Follow that trial's actual comparison, returning to the input at the designated choice or passing to a raw print at another choice. At each transfer the new cost is at most the previous cost plus some multiset supported strictly below j. Allow arbitrary finite additions there, even depending on the route.

These requirements exclude a merger. The designated route is excluded by the negative certificate. After finitely many transfers a raw print is reached. Its cost is at most c plus a multiset supported below j, hence strictly below m. In particular no estimate on the number of repetitions is needed. Property 1 includes any work needed to extract an instruction from a display. No such property for arbitrary costs follows from the depth estimate alone.

A natural way to try to get 2 is to assign each contraction a finite maximum instruction index, preserved as an upper bound on all its residuals. Put each trial beyond the maximum of the supplied proofs. To get 1 by charging a compulsory step of each activation, these indices need to be unbounded at the actual activations. We test this proposal even allowing the maximum to depend on the **whole term and position**. Section 4 explains the distinction between transporting steps and scoring whole histories.

## 2. One contraction gives every parallel choice

A parallel choice is a subset of the redexes present at the start, developed inside first. The subset may be empty. We use ordinary residuals. At coincidence a step disappears. A redex in an operand is copied at each use, one in the body survives substitution, and disjoint redexes commute. In a square the projected choice consists of the surviving copies. Iterate the squares to project over a path. For a path p across q write p/q, starting at the end of q.

**Theorem.** For each finite M there is a term Z of the same free variables with a single specified step b, Z =β M, such that

    M →* T,   H any parallel choice in T
        ⇒     ∃ a : Z →* T with b/a exactly H.                            (1)

In particular the final **whole source** of the projected choice is T. There is no decoding left to do at T.

Choose c fresh and translate variables and binders unchanged, translating each U V to c U* V*. Use

    A = λu v.(λz.u z) v,           A′ = λu v.u v,
    Z(c) = (λc.M*) c,              Z = Z(A).

Here c on the right of the application is the formal argument, distinct in scope from the binder. Take b to be the inner contraction in A. In a, supply the unreduced A. Each translated application has its own copy of this marked contraction. A literal application U V is restored at its outer site by the two supplies to A and the contraction of the marked (λz.U z) V. These three steps do no work in U or V.

First simulate the given path to T. At an original redex restore just its outer application and then perform the original contraction on the translated parts. Translation commutes with capture-free substitution. All the marks outside that single application pass to precisely the corresponding sites of the next translation, including erasures and multiple copies. Induction gives the translation of T with one marked contraction in each A.

Restore T inside first. At an unchosen application use the three steps above. At a chosen redex (λx.U) V the first two steps give

    (λz.(λx.U) z) V.

Contract (λx.U) z **under** the binder, leaving the marked outer application. Its operator is just λx.U up to renaming. No operand V has yet been substituted. This retains exactly the desired marks even at nested choices. The residual of the original single step is their development, proving (1). In the opposite projection the last inner step acts on V in place of z and contracts the chosen redex. Labelled squares commute with the actual administrative steps included. Dropping those steps need not preserve numerical labels.

For example, with a step grade g and a rule g(r) ≤ g(b) for any single residual r over an arbitrary path, (1) bounds **every** step at every reduct of M by this one g(b). More generally, if a whole parallel choice has a grade nonincreasing under projection, the grade of the whole choice has this bound. This uses no rule on taking subterms.

## 3. Two rounds have a copying restriction

Fix any X with two successive parallel choices S₁,S₂. Write X′ for the complete development of S₁. Project this pair over any path X →* T. Suppose the first projected round contracts just the root

    T = (λx.B) Q → B[Q/x].

Mark the applications of the second projected choice. Among the copies of Q replacing x, read the sets of relative positions of all marked applications inside each copy, including its root. Then

    number of different sets ≤ |X′|,                                      (2)

where size counts syntax nodes. This bound does not depend on T or on the path. The same conclusion holds at a designated inner redex if the first projected round contracts just that redex.

**Proof.** Carry the first choice forward along the top path by residuals. At each prefix develop this remaining first choice, and on the resulting bottom term carry the second choice by residuals along the opposite projection. Trace the final selected redex backwards to one selected occurrence r at each top term. A surviving redex has a unique predecessor in this calculation.

At a prefix write r = (λx.B₀) Q₀. In the bottom term keep track of the whole result of developing r, and within it of the copies inserted for x. For precision put an inert unary constructor around r and a different one around Q₀ before developing the first choice. Neither obstructs a step of that choice. Develop inside first. Each surviving whole result has its own family of marked operand copies, with the same substitutions for enclosing variables throughout that result. Its number of different second-choice patterns is initially at most |X′|, since erasing the constructors gives X′.

Here is the check that on going forward **one whole result at a time** this number cannot increase. Use the two constructors also when projecting the next top step. It cannot be at r. It has its own old application and binder, so cannot use a binder across either constructor. Retain all copies of the constructors during this square. At the top next select just the tracked descendant of r. Forget the other constructor pairs with their copies. No step merges two whole results.

* A top step in B₀ treats x as a variable. In the projection it can copy or erase inserted operands and preserve or remove marks outside them. It cannot inspect an inserted operand. A step in Q₀ acts in the same relative positions of each inserted operand.
* For an exterior step regard r as an inert expression f(v₁,…,vₜ) with its free variables as arguments. Developing around it just substitutes terms for those variables. This representation commutes with the surrounding contractions by the substitution law. A projected step above f can copy or erase a whole result, or supply one common substitution throughout a resulting copy. A projected step inside a parameter is replayed at the same relative positions for that parameter in **every** inserted operand in that result. Each operand has the same unmarked representation with the same parameter positions. This last case matters if a step originally outside r enters it through an enclosing selected substitution.

In each case two equal patterns stay equal in any one surviving whole result. In the internal operations the same old positions undergo the same erasure, copying or cancellation. In a new common substitution the newly inserted marked material is the same for every copy there. For nested projected steps perform the development inside first. If the top step itself belonged to the first choice its opposite projection is empty. These arguments also justify ignoring constructors on copies other than the tracked one. At the last top term the first choice is a singleton so the inserted operands are exactly the copies being tested. This proves (2).

Counting occurrences of x **before** the first development instead would fail. With Q = I I, select the root and the inner step in (λx.(λy.h y y) x) Q, and project over the inner step alone. In h Q Q the second choice may select just the first Q. One may take h to be a closed zero.

**Consequence.** There is one closed M for which no X and no fixed pair of parallel choices have the analogue of (1) for all pairs of rounds. Put I = λu.u, Ω = (λu.u u)(λu.u u), and

    L = λd x.Ω x (d d x),       R = λr.Ω (I I) (r r),
    M = (λx.L L x) (R R).

Unroll n cells under the binder and n cells in the operand, leaving the two tails alone. First choose only the root. In the ith of the n displayed operand copies choose just the ith displayed I I for the second round. Choose nothing in the tails. There are n patterns, contradicting (2) for n > |X′|. This concerns a fixed pair of source rounds. It gives no bound when an unbounded number of extra source rounds may cancel.

## 4. The contraction in an actual trial

Use precisely the tagged [program admitting every negative trial](meeting-prefix.md#2-finite-data-and-repeated-choices). Recall that at the installed normal generators f,g its literal field and protected term are

    B[x] = λa.a D (f f g a t₀ (a x) (g f g a t₀)),          F = λx.B[x],
    P = D D Q,        D = λr q.q J I I I (q J C K I r (r r q)),

where J = λu v.u v, C = λu v w.u w (v w), K = λu v.u, and Q is the normal four-operator application tree of the specified decoder. The default S = L L I with L = λl v.B[l l v] satisfies S →² B[S]. Address tⱼ is λh.h I … I with j+1 operands. Its successor is λh.tⱼ h I before normalization.

Each completed front block moves the old wrapper a x to the first child at the next address and installs a new print. A back appends a child. Every old wrapper persists once, with work in its payload independent of the exterior. Write

    Cⱼ[p,v]

for the field obtained by j+1 fronts successively at the old slot of B[v], normalizing indices, leaving all earlier prints raw, and putting p in place of the new print at j. For a successful instruction at j with input M that raw print reduces to

    B^dⱼ[M],               dⱼ = 10 + Nⱼ.

Here and below B^d[M] means d literal nestings. In particular

    B[v] →* Cⱼ[B^dⱼ[M],v].                                               (3)

The ten original layers and the decoded padding are retained. A claim that the raw print reaches M itself would be false already for M = S, since the print is an abstraction.

A trial at x supplies

    a : x →* E[U] ←* B[x],                 b : x →* U,

where E is finished and b is the restriction on the old x in the right arm. A negative trial supplies also a finite walk along the repeated choice, with negative tests for reaching literal P at the prescribed early inputs. In the examples below we give all repetitions. This supplies the finite data whatever the computed bound. A closed input is approved somewhere iff it represents S, by [the common return proof](route-order.md#3-one-frame-for-many-returns) and the opposite expansions in the program. The equivalence is valid before separation. We use the direct trials when possible.

Use §2 at M = S. The input Z(A) has a trial by reducing to S and then opening S on the left, with just the path to S as b. After that path the repeated squares use the two-step opening and an empty restriction. The early input is always S, which cannot reach P because its last argument I persists until the binder and differs from the normal Q. Take any resulting address j. Write

    Y = λy c h.Cⱼ[B^dⱼ[Z(c)],y y A′ h],
    x = Y Y A Ω,                   U = Y Y A′ Ω.

Take b to be the single inner step of A in the argument of x. On a expose the field by three steps, leaving precisely U in the old position. In the other indicated position take the path of (1) to any T with S →* T and chosen H. The right arm is (3) followed by that path in Z(A) and b in x. This gives the required comparison. The projected b/a performs **exactly H in T** and nothing elsewhere. The two copies of Y and all the padding stay literal. This follows from the single use of c and the projection in (1).

The repeated squares use the same three heads on U, with the given work on Z(A) projected over its inner step. The restriction is empty. The early input is U every time. Until the field appears the last operand Ω cannot supply Q. These squares and cuts give actual negative trials. One may also stop the opposing arm at the untouched Z(A) and then vary just the continuation inside this slot.

**Uniformity.** Given finitely many closed spellings Mᵢ of S, expose them all as separate payloads in a single reduct T of S. For example take as many old S steps in depth as needed and at each level use (3) for one Mᵢ. Keep all of that print's padding and continue along the original old S. Each of the selected spellings is therefore at the end of a finite sequence of genuine wrapper choices. Apply (1) to any union of prescribed parallel choices in those copies. Thus x and b above are independent even of the number, size and choices of spellings. The construction never uses a proof of a merger.

**What this excludes.** Suppose a finite grade on a parallel choice can only decrease upon projection over such a trial arm and upon restriction to the indicated payload after any number of finished choices. Then on the whole class S it is bounded by the grade of this one b. Even just on reducts of S, this covers steps at arbitrarily late instructions with their actual redexes and surrounding syntax. For the raw prints themselves use the wrapper containing the freshly installed print. Every reduct of the raw print can be reached there. If the grades instead bound individual residuals, choose singleton sets. Thus permanent per-step bounds of this kind cannot charge arbitrarily high instructions by compulsory high events. If a rule additionally adds the grades of disjoint chosen payloads as a lower bound for the total, repeating the same choice arbitrarily many times forces its nonnegative integer grade to be zero. This last argument uses addition.

This does not refute a price on a whole dependent sequence, a rule comparing two particular paths to P, or a bound computed **after fixing** both arms.

## 5. Which repetitions can keep adding work?

On a fixed comparison let

    e₀ = id on x,             eᵢ₊₁ = b followed by (eᵢ/a)|_U.              (4)

Use actual residuals with a consistent inside-first order and no extra work in U. The paths are nested as prefixes by induction, ignoring empty rounds. To repeat a split the other side is a/eᵢ. Exterior completion can leave the old child intact. It does not change (4).

**Finite case.** Assume b uses only a development of old redexes of x, possibly partial, and *every* redex in U is a residual of one of those originally present in x. Then all eᵢ are partial developments of the old set. Indeed colour all the initial redexes. An old step projected across a path uses only surviving old redexes. This follows stepwise in the residual squares, since the application and its binder of any surviving redex persist together. After restriction the projected path is a development of a subset of the redexes originally in U. Those all have old marks also via b, so the appended steps remain in a development at x. The tree of such developments has finite computable height. Thus (4) eventually adds only empty groups. This bound on the number of nonempty groups is independent of a. A fixed a is used for prefix nesting.

For an explicit bound assign positive integers to variables. Value a variable at its assignment, an ordinary application at the sum of both values plus one, and a binder at one plus its body value with the bound variable set to one. Treat a marked redex as a special constructor with value

    w((λv.M) N) = 1 + w(N) + w(M, v := w(N)).

The valuation is nondecreasing in every parameter. Capture-free substitution of N for v has the value obtained by assigning w(N) to v, by structural induction, keeping any newly created applications unmarked. Thus any marked contraction decreases the value, including in the operand of an erasing step. Start with all variables at one. This also proves finiteness of the full finitely branching search without any normalization assumption on x.

In fact if b is **one step** universal enough to give all the singletons in §4 then it must be in this finite case. Any step (λv.M) N creating a new redex has M or N literally an abstraction. A new use of the operand as operator requires an abstraction. Exposing a binder to an enclosing application requires M an abstraction or M = v and N an abstraction. Either abstraction persists in its position in every surviving residual. Now open S and perform just the first five of the six front steps in its field. The last step has an abstraction whose body is an application, and its operand g f g a t₀ is also an application. A creator cannot project to that singleton. This argument allows the grade and the initial universal source to be wholly arbitrary.

**Application at a minimum.** For a schedule as in [Terminal forks §5](terminal-forks.md#5-the-alternative-actually-reached-at-a-first-disagreement) also pad beyond the maximum size of any auxiliary in the following finite calculation whenever b passes the old-redex check. Enumerate partial developments e from x, project e over a and finish the exterior of the field without changing its old payload. Include the initial field. This is a total calculation on the supplied data. The field on the a side was already finished, so use the ordinary finite completion to finished forests for each projected path. Equivalently supply the finite list and these completions in the certificate. The steps to finish a field need no normalization inside any old payload. The check on b is decidable by retaining old marks on the given finite path.

These completions can be used throughout (4). The right restriction in each square is exactly the one in (4), and all choices still follow the same designated route by labelled transport. The estimate of Terminal forks applies to these prescribed comparisons even if different completions were used in the finite negative walk. With N at least the length of b and larger than the computed maximum, the necessary size N+k+2 after the first k shared choices is impossible. Thus **no such trial can minimize N+δ(x) in a merger**. Here δ is the least display depth to P. This effective increase of padding preserves the upper bound of two since every successful set of finite data can still be scheduled. It imposes no new eligibility check on other trials.

## 6. One comparison giving large alternatives without an unfiltered seed

We now keep both arms fixed. Return to the unrestricted [Meeting prefix](meeting-prefix.md) schedule. The construction also works with the padding increase of §5. All trials below pass the negative test. We use the deferred stream idea of [§5 there](meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed), with an approved call and a second fixed input making every stored entry available on an actual choice of route. There is no change to either generator, its raw print, or its decoder.

### A second code using exactly D D

Take fresh i and put

    Lᵢ = λe x a.a e (i f f g a t₀ (a x) (i g f g a t₀)),
    Q′ = λj c k i.k I (λu.I) Lᵢ,                    W = D D Q′.

These expressions use the installed normal f,g. The two codes are distinct normal forms. The body of Q has the first operator variable at its head since the encoded tree starts with application. The body of Q′ has the third variable. Now Q′ J I I I reduces to I, whereas Q′ J C K I reduces to L_I. Thus W →* B[W]. This uses the same D D opening as at P, passes the bare D to e and uses the two I guards of L_I. In particular at each new field the first binder of the rigid tag has acquired an argument bracket from that opening.

**W does not reduce to P.** Before supplying the code the last argument is Q′. During the first traversal the last argument is the suspended second traversal with its two arguments, convertible to B[W]. During the second it is W itself until the field binder appears. These latter two terms have no normal form. Indeed on the literal field the stage has no abstraction reduct and its head keeps taking front blocks, with a fresh stage at each completed block. Weak head factorization therefore precludes normalization. At a two-operand stop for P the last argument would have to reduce to the normal Q, which none of the listed terms can do. This uses exact head factorization including possible work away from the head. The application at the start is included in the check.

Take the literal opening with empty b as the trial. The early descent has the old W intact. In particular the head steps in the traversals pass the whole recursive argument to the literal a x, and the two guard removals of L_I do not touch x. Repeat. This gives the first approval, say at j, and W =β S regardless of separation.

### A fixed input exposing each stream entry

Fix any integer u ≥ 1. Use pairs ⟨v,w⟩ = λc.c v w and selectors K and K′ = λp q.q. Define

    D₀ = λd w.⟨w,d d (B^u[w])⟩,       Z(w) = D₀ D₀ w,
    z = Z(W),                         J₀(y) = ⟨W,y⟩.

Let vᵢ be the first i cells W,B^u[W],…,B^(u(i−1))[W] followed by the tail Z(B^(ui)[W]). Thus v₀ = z, and vᵢ reduces to vᵢ₊₁ by opening the last tail once. Also J₀(vᵢ) reduces to vᵢ₊₁ by opening W exactly u times in every old cell and in the tail seed. The new first cell stays W.

Use

    R = λr y h.Cⱼ[B^dⱼ[y K],r r (y K′) h],          Y(y) = R R y Ω.

The fixedness comparison on Y(z) opens its three heads, takes z K to W and z K′ to Z(B^u[W]). Use (3) on the right. The old restriction b opens W in the argument of Z exactly u times. This gives the same child Y(Z(B^u[W])) as on the left.

For the repeated squares at input Y(Z(B^(ui)[W])) take the same heads and pair selections. This yields B^(ui)[W] at the chosen stream entry below the fixed padding, and Y(Z(B^(u(i+1))[W])) in the child. Advancing the argument of Z by u openings before the two projections or in the two copies afterwards is exactly the substitution square. Powers B commute here only in the sense of adding literal layers on the same old path. The terms at the early descents can still have K′ projections pending in that argument. They have the same three-head form with last operand Ω. So no early root can reach P. These are all the needed negative tests. Take an approval of Y(z) at l.

### The growing fork

Finally put

    R₀ = λr y h.Cₗ[B^dₗ[Y(y)],r r (J₀(y)) h],       X(y) = R₀ R₀ y Ω.

At X(z) take as a the three heads and J₀(z) →* v₁ inside the child. Take b to be z →* v₁ in the register. The other arm uses (3) for Y(z). Thus X(z) is fixed with old child X(v₁).

The prescribed fields, starting at i = 0, are

    X(vᵢ) →* Cₗ[B^dₗ[Y(vᵢ)], X(vᵢ₊₁)].                                (5)

These are the actual repeated squares. Copy the i tail openings from z →* vᵢ to the two uses of y. In the auxiliary keep them. In the child the paths J₀(z) →* v₁ and J₀(z) →* J₀(vᵢ) complete at vᵢ₊₁. From v₁ take i tail openings. From J₀(vᵢ) take the u openings in the copies of the seed. The latter are the residuals of the steps taken inside the original Z argument. These projections agree with labels as well, since each unrolling copies its argument into the head and under u more layers at the tail. The old restriction is now the path from X(v₁) to X(vᵢ₊₁). No arbitrary extra expansions are needed.

From X(z) the early old child after k choices is X(J₀^k(z)). This follows by taking the three controller heads before the register work at every cut. The old payload is literal in the field template. All early terms, including when starting the negative walk at X(v₁), have last operand Ω until a binder appears. Thus X(z) itself passes the negative test. In particular its own comparison uses only the two earlier approvals. Their existence did not require running this trial.

After k old choices take the auxiliary in (5). The prescribed path from its **early** spelling to its final spelling is

    B^dₗ[Y(J₀^k(z))]  →*  B^dₗ[Y(vₖ)].                                 (6)

In cell i for 0 ≤ i < k it opens W exactly ui times. It opens the last seed uk times. To see the counts, at each descent the prepended cell is fresh and the new child path prepends the next u openings in all the preceding cells and the tail. Use the projections just checked. Starting empty on the early spelling in (6), at least

    u (0 + 1 + … + k) = u k(k+1)/2

different tag positions have nonempty histories at the endpoint. Each complete opening retains the r argument bracket of D D in its permanent tag. The earlier tags are never traversed by a later opening of the seed. The occurrences in distinct stream cells are disjoint. In particular, for the one fixed finite approval and its actual padding N even the individual alternative can exceed N+k+2 for all sufficiently large k.

These tags can be read on real continuations. Under the outer padding, open Y by i old choices, then take the indicated auxiliary at j. Its payload reduces, just by the pair projections, to B^dⱼ[B^(ui)[W]] on the right of (6) and B^dⱼ[W] on the left, for i < k. The tail seed is obtained at i = k by one extra unrolling. On the right follow those ui fields by their old slots. This realizes any prescribed linear rate on a single selected path, and the quadratic count across the family. The successive appearances of D D here are with Q′.

### Why this trial cannot give the minimum

Let h be the least display depth over raw prints, allowing infinity. Then

    δ(W) = 1+h,           δ(Y(z)), δ(X(z)) ≥ 1+h.                         (7)

Here is a direct check which does not require separation. Consider W, the terms X(J₀^k(z)), Y(J₀^k(z) K′ … K′), the reads J₀^k(z) K′ … K′ K, and finite B powers of any of them. In both occurrences of the sequence of K′ take arbitrary nonnegative lengths. A tail reached on the X path has the indicated J₀ shape when the heads are taken first. In Y each old choice appends K′ and its auxiliary appends K, under the indicated padding.

No member of the family can hit literal P at the root. For W this was proved above, and for X,Y use Ω. For a read, until the last projection is supplied the last operand is K. In selecting the cell, the remaining tail operand has no normal form since it is a pair stream with a W or a B power of W in its head cell after unrolling. Each earlier attempted head stop with that operand therefore fails as well. Selection then exposes W or a B power of W. In this calculation K and Q have distinct normal forms. Literal B powers with positive exponent are abstractions.

For a positive-depth display factor out the weak head steps to the first binder. For W, the two I guards on the stage and terminal must be taken before those calls can reach their required operators. They leave the old wrapper intact. For the reads use the same head calculation. For X,Y the first binder already gives the indicated finite field. Apply the [finished field argument](finite-without-return.md#reading-a-finished-forest) with these payloads. Every first choice is a reduct of a term in the family or of a raw print. The explicit earlier fronts left untouched in Cⱼ and Cₗ are raw as well. Taking a minimum finite display depth over the family, its first choice must therefore allow a display from a raw print at one less depth. This gives the lower bounds even if h is infinite. For W the literal B[W] permits any raw choice in one field, giving equality.

Thus even in a merger these three approvals cannot minimize N+δ among instructions, since h ≥ min(N+δ)+5. The large alternatives really are attained, but the display which would have to use one first is missing here.

## 7. Remaining distinction

A single contraction can supply all single-round tests in §4 yet cannot keep supplying new work in (4) with that arm fixed. Two rounds already have a restriction on some nonuniform choices after a duplication. The large alternatives in §6 use genuine creation and can realize the tag count without any unfiltered release. Their count alone loses the distinction between the two normal codes.

The next question is whether a minimizing display using **Q itself** forces a constraint on the distribution of the copies used by successive projected steps, beyond just their number. A proof must deal with arbitrarily many intervening steps and with the possibility that all copies are used uniformly. The current examples and the order test give neither a merger nor a separation.
