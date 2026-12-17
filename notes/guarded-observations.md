# What one guarded observation forces

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7791998009) · [Two readings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7792133985) · [Review and checks](../reviews/guarded-observations.md)

In [Paired guards](paired-guards.md) a closed operator fixing both names of one coordinate had infinitely many fixed classes. Here the names need only be **observed**. This also allows the input to supply a binder, change arguments, or have an infinite tree.

**Theorem.** Let F,H be closed. Suppose X,Y are points on complete backward histories of F and at one coordinate of [Fixed guesses](fixed-portfolios.md),

    H X = Aⱼ,                H Y = Bⱼ.

There is a closed injection of the entire closed β-quotient into the fixed classes of F. The formula depends only on F. Either history may in particular be periodic. More generally one answer may be any positive name and the other a different name or any low installation as defined in §4.

The proof works by following the two changes in a collision, including when one recursive call is in the tag of another. The resulting common term must be obtainable from each answer by a controlled enlargement of forward reduction. The positions compared in this term need not be positions visible in any finite head view.

Everything is in finite untyped syntax up to bound renaming. Equality of terms means pure β unless specified. We use no η or normalization hypothesis. This is an ordinary proof. We do not have a way to obtain this observation from arbitrary distinct fixed points. [TLCA 25](../research/problem.md) remains open.

## 1. Reading a collision twice

Take normal closed R,Q with R z Q →* F z at free z, for instance R = λs q.q (λa b.a b) s and Q the normal program obtained by prefixing each application of F with a fresh variable and abstracting it. Put I = λx.x. Write D for five dummy binders and let a bar denote the five arguments t,I,I,I,I in that order. All binders here are fresh.

    V(t) = λv D h.h (v v t̄ R Q)
    N(s,t) = V(s) V(t)                   U(t) = N(t,t) t̄ R Q
    P(x) = λD h.h x

Thus N(s,t) → λD h.h (N(t,t) s̄ R Q) = P(U(t)), since the next unfolding discards the five arguments. Also P(x) t̄ R Q = F x. Hence U(t) is fixed. Take a hypothetical collision U(a) = U(b) with a ≠ b, allowing arbitrary closed a,b.

In a finite reduction from a U, mark just its initial N. Copy or erase whole marks by substitution. In a mark only the labels can reduce, except at the root, which installs a new N of the next generation as in the displayed step. The labels always belong to the original class. In a join of the two U's, possibly under H, opposite marks cannot coincide or overlap except by strict containment in a label. Indeed the only other parts of a half are normal code and variable spines. Within each side the surviving marks are disjoint.

A complete history at X is a sequence X₀ = X, X₁,… of closed terms with F Xᵢ₊₁ = Xᵢ. Reading every surviving mark at generation g as P(X_{g+1}) gives X up to β at the original call. This follows at an unfolding from the history equation, and at ordinary steps by substitution. Likewise reading each such mark as P(F^{k−g−1} z) gives Fᵏ z, for k greater than every generation used. This last cut works for a mixed initial N(s,t) too, giving P(Fᵏ z) there with the exponent adjusted to k−g at surviving marks. For that version take the initial mark at generation zero. Labels can even have external free variables under surrounding binders. Exterior substitutions then update the labels, with no effect on the cut.

### Finite views

Recall the [C004 views](../research/claims/C004.md). A hole requires nothing. One may ask for a binder, including over divergence, or for a variable with an exact argument count, and ask recursively at the children. Success means that a finite β-reduct displays the view. The displayed syntax persists. Keep any external names free.

In any context each mixed N(s,t) has the same finite views as P(U(I)), even when the context binds names of its labels. In a witnessing finite reduction the surviving marks must be in holes, since their heads are redexes. Cut at any sufficiently large k. Thus the view holds on inserting P(Fᵏ z) with z fresh and therefore at P(U(I)). Conversely do the same thing from N(I,I), which equals P(U(I)), and fill z by U(t), using fixedness. With labels in local scope, first regard the context hole as a fresh function applied to the enclosing names, abstracting the insertion over them. Equivalently start the forward cut with N(I,I) and specialize its free terminal **at the original site** by this abstraction applied to those names. All its substitutions travel along the cut.

Under the collision, U(I) and **every X on a complete history** have the same finite views in every closed context C.

* A view of C(U(I)) holds at C(Fᵏ z) by cutting the call. Fill by Xₖ.
* Suppose C X shows a view. Join C(U(a)) and C(U(b)). Read all a marks for X, giving C X. The still intact **maximal** b marks, maximal among both groups, are mixed calls N with possibly changed labels. Thus at these sites we may instead insert P(Fᵏ z) for sufficiently large k and a fresh z, retaining the view. In detail use the finite cut simultaneously on the finitely many initial sites in this reading. No a site within them is needed. We now have the original join with just its maximal sites replaced. At the a sites the fillings are the appropriate P(X_{g+1}), at b sites the fillings have fresh terminal z. The reverse reading gives the same view with the groups interchanged and terminal w.
* Choose a common k. Use the same term with **both** terminals free, w in the a sites and z in the b sites. To recover the first view, give each a site its own terminal X_{g+1+k}, and likewise for the other view. Formally use a separate variable per site from the outset, grouped into two tuples by projections. By [perpendicularity for views](../formal/FrontierResearch/BohmView.lean#L278) the view holds already without either specialization. Indeed each projected computation permits exceptions only at spines headed by a variable of its own group. After joining the projections the two exceptions cannot apply at the same required constructor. No exceptional name is requested by the view. Finally fill every terminal by U(I). Up to finite views this restores the original maximal marks, so C(U(a)) shows the view. The label independence just proved gives it at C(U(I)).

Extra free parameters in the context are allowed by abstraction. In particular, in an open expression the following **edit**, at any site, preserves each finite view in both directions.

    N(s,t)  ↦  P(X)              X on a complete history of F.             (1)

Here s,t are arbitrary, possibly open or unequal, with none of the displayed binders capturing them. X is closed. This is an auxiliary rule, with no assertion that the two terms are β-equal.

## 2. A common descendant of the literal observations

Call β and (1) together extended reduction. An edit under a binder is allowed. We never use confluence of this reduction.

Join H(U(a)) and H(U(b)). At each maximal site of the union replace the mark by P(X_{g+1}) on side a and P(Y_{g+1}) on side b. Call the resulting term T. Read just a first, including sites hidden under b. This gives an expression equal in β to H X. The maximal b sites are still mixed seeds, including when the two tags are no longer equal. Editing them simultaneously for the indicated points gives T. This works in reverse from the reading equal to H Y. We need **forward** paths from the given representatives of the observations.

For either reading take a β-join with the given representative. Track just the remaining seeds chosen for edit through its path to the join. Start each with the assigned point, pass to a predecessor on unfolding and keep the choice on copies. Substitutions in the tags are harmless. By the same calculation as in §1, the simultaneous edit on the survivors now gives a β-equal version of T. We therefore have an extended path from each given representative to an expression β-equal to T. Join these last two expressions by pure β. This proves the common descendant assertion.

This argument uses the flexibility of the labels twice, first to change an inner site before the outer one and then to allow arbitrary reduction of the labels on the path to the join. A ground rule only for the two initial closed seeds would not justify it.

## 3. Exact head calculation with edits

An abstraction at the head of a β-redex will be called short if it cannot show seven successive binders. A short abstraction cannot become V(s) by extended reduction, by §1. We use the following factorization.

> Suppose every contraction on the ordinary deterministic weak head path, up to the desired stop, has a short abstraction. Any finite extended reduction can be made by taking an ordinary prefix of this path first. Either one has reached the desired stop and can continue by extended steps, or only steps inside the current head abstraction and its operands are needed to reach the exact endpoint. On an infinite such path the second conclusion holds.

Here are details ensuring that moving the head steps first terminates. Group the path into n parallel rounds, for instance initially one per step. Each round uses the usual parallel β rules plus a single-site clause (1) taking no other steps inside that site. A round expands to a finite extended path. Parallel substitution still holds. In the new clause substitution in the source changes only the labels, and the target is closed.

Charge a variable zero, a binder the cost of its body and a retained application the sum at its two children. Charge an edit one. For a β-contraction with parallel work on its parts charge

    1 + cost of body + (uses of its binder in the resulting body) × cost of operand.

This is [the indexed parallel proof](../formal/FrontierResearch/WeakHead.lean#L85) with an extra clause. Under simultaneous parallel substitution its new cost may be taken to be the old cost plus the sum, over the free occurrences in the **target**, of the costs of the substitutions there. Induct on the round. The edit adds no target occurrences. For a contracted application the remaining free occurrences of the argument are repeated once per surviving use in the target body, exactly as in the charge.

If the next deterministic head step is needed, take the first round r consuming the current head redex. If no such round exists the path is internal as claimed. The redex can only have been contracted by β, since its abstraction remains short. Bring this head step first. In each earlier round use parallel substitution of the changed operand into the changed body, also retaining work at any further operands. In round r do this once more, reaching the **same target of that round**, with cost smaller by one. Later rounds are unchanged. This strictly decreases the list of costs in lexicographic order from round n back to round 1. The number of rounds stays fixed, so this procedure terminates. This proves the factorization, including for an infinite deterministic head path.

Similarly in a finite prescribed prefix, before the last pending operand is taken the result still ends in a reduct of that operand. This follows in the internal case by the description of the spine. A binder or a variable head already displayed permits only internal work, since the extra rule is at an application of two abstractions.

## 4. Which terms cannot have that common descendant?

Use **one** coordinate j. Recall the literal spelling of [Fixed guesses §§1–2](fixed-portfolios.md#1-the-printers-and-their-certificates). Denote its operator by G to distinguish it from F. Write Ω = (λx.x x)(λx.x x), τᵢ = λx.x^{i+1} x with i+1 applications, Z = Ω τⱼ and [u] = λh.h u. Locally set

    G = λu.Z L([u]),      W = λd t.[Z L(d d t)]
    Yᵢ = W W τᵢ,          Bᵢ = Z L(Yᵢ).

Here local B₀,B₁ are respectively Aⱼ,Bⱼ of the statement, and L means the literal installed list. A low expression p on free letters f,b₀,b₁,… reaches fᵏ b₀ or has β-reducts showing arbitrarily many successive unary f heads. This is determined entirely by finite views. A low installation p* substitutes G for f and Bᵢ for bᵢ. All other names are bound. The printing program at a key exposes **[p*] with p low**, including for all fallback entries. This is where we use [no first wrong approval](fixed-portfolios.md#4-no-first-wrong-approval). It is the decoder expression before evaluation, applied to the free letters, that we can use as p. Its β-equality to the chosen open expression suffices. We need no decision of low.

### Checking the machinery

For clarity the [C021](../formal/FrontierResearch/Stages.lean#L53) generators under the list binder c are as follows. Use successor s on keys, partner d and printer E of the indicated implementation. Put Θ = D₀ D₀ where D₀ = λr x.x (r r x). Write

    C = λl g r u v.l r (c (E r)) ((l (s r) u (g (s r))) v)
    D = λl g r.l (s r) (c (E (d r))) (g (s r)) (g r)
    l(g) = Θ (λl.C l g)
    g = Θ (λg.D l(g) g)                  l = l(g).

In the definition of g the displayed l(g) uses the bound g. With r the literal key at level i and T a tail, a stage is l r (c M) T, an initial item uses T = g r, and L(M) abstracts c at the initial item at level zero. The following head steps give the complete blocks.

    l r (c M) T  →⁸  l r (c (E r)) ((l (s r) (c M) (g (s r))) T)
    g r          →⁶  (l (s r) (c (E (d r))) (g (s r))) (g r).

There are at most five leading binders at every contracted operator **including after further reductions under its binders**. For Θ and its next step the counts are two and one. The functions supplied to Θ have a single binder followed by the partial applications of C,D. For the former the body exposes three binders and then has its bound l as head. For the latter the body exposes one binder and then an application headed by the installed stage generator which runs forever. In C,D the initial counts are five and three. After supplying l the remaining body under the binders is again headed by a fully supplied stage generator, hence divergent. The infinite stage run repeats the eight steps for arbitrary data and tails. At the printer E = Θ (λe r.[decoder(strip r) G(e) B₀(e) B₁(e)]) the corresponding bound on its supplied function is three, and at W it is three too. Thus §3 applies through exposure of a pack, with **no bound** on computation inside that pack.

Two consequences concern exact endpoints.

1. Every extended reduct of Yᵢ is an application ending in τᵢ or [M] where M is an extended reduct of Bᵢ. The tag itself is normal. Every extended reduct of a print E r or E (d r) is an application ending in a term showing at least two binders, or [M] with M an extended reduct of a low installation. Indeed the [literal keys](../formal/FrontierResearch/FiniteTemplates/Program.lean#L18) have the two-binder view and the [printer prefix](fixed-portfolios.md#1-the-printers-and-their-certificates) has the stated pack. A tag has just one binder before a variable head. Thus pending cases are disjoint between an anchor and a print, and between different anchors.
2. Suppose L(M) and L(N) have a common extended descendant. There is a **strict subterm** in it reached by extended reduction from M and also from N or a print. Follow the chosen M by the [unfinished stage comparison](fixed-portfolios.md#positions-in-an-unfinished-list). We include the checks for extended reduction next.

After any number of whole front blocks, the chosen M is still the current payload or the input of an item in the tail. Each block moves the old wrapper intact into a new item. The same description holds on the other side, allowing prints there. By §3 the final stage stop either has immediate operator an application ending in the current wrapper, or has an abstraction as operator waiting for the tail. In the first case compare the current wrappers when chosen. In the second open the abstraction at a fresh variable and compare the two bodies, each a stage with its preceding payload now in the first tail item and the fresh name as tail end. This handles a current choice. For a choice already in the tail, in either case compare the two final arguments. All those calls work at strict subterms. A wrapper c M changes only inside M.

A nonempty tail is an item applied to the rest. Its operator has no binder reduct even with edits by §1 and the infinite stage computation. So the two parts change separately. A terminal on the other side has to split first to match this. Before step six its immediate operator still has a binder view. Factor at just this finite block by §3. A tail variable stays itself. Thus at a split compare the corresponding two items or the two remaining tails as appropriate. These recursions use strict subterms until a wrapper comparison. They do not assume untouched generators in an unfinished endpoint.

### Keeping the installation visible

Suppose p is low and an extended reduction from p* reaches Z V. Then V is an extended reduct of L(Y₀) or of L([q*]) for some low q.

We first address scope. In a **reading only**, allow an edit of the same shape as (1) even if the arguments written as s,t in the two halves use the half's own binders. This preserves all successful finite views in the forward direction. Indeed from any witnessing path involving this mixed seed, cut as in §1 to P(Fᵏ z). At the root unfolding the surviving second half is duplicated whole. The substituted first label is supplied in an ignored position of the next replacement P, so the same calculation works even when that label mentions v,D,h. Steps in labels can be ignored, including ones under binders. Choose k beyond all generations used and fill z by U(I), then use the view agreement of §1 with X. In this direction z is filled by a closed term throughout. We use neither a β-equality to P(U(t)) nor a reverse implication for these enlarged patterns.

Now lift using [the A110 projection](finite-templates.md#projection-at-the-guard). Mark installed letters, reading them by the free letters of p. An extended reduct of G is active and reads f, one of Bᵢ reads bᵢ. The guard Z is rigid even with edits. Read a completed application as f v and record that its actual term is an extended reduct of Z L([v*]). Completed and anchor marks have that literal guard as operator. A mark can hide inner marks. Outside marks the reading is ordinary syntax. Use the same binders for exterior syntax and keep the letters distinct from them.

At every position of the outer reading the installation of its expression reduces by extended steps to the actual subterm. A reduction within a mark just extends the record. When an active mark takes an argument with reading v, install v* in the original active body, replay its internal reduction under substitution, and reduce the inserted arguments as needed. This gives the completed record. Ordinary exterior β-steps replay in the reading, with substitutions also in the records. Substitutions can first use the installations of the argument readings and then reduce to the actual arguments in each copy. The actual edit rule is stable under substitution.

For an exterior edit each mark within its redex must be inside a label. The normal code contains no mark, since every mark contains Ω. Nor can a mark cover a spine of the template. A completed or anchor mark has operator Z, whereas those applications have variable head or are the outer redex. An active mark has one binder followed by the literal guard application, absent in all the template binders outside labels and normal code. Thus restoring the reading gives the pattern just treated. A restored label might mention a half's binder even when the actual label does not. This is the reason for the separate forward argument. The result of the edit is ordinary closed syntax P(X), read literally.

At Z V the open reading is still low. It must have a whole mark, since no mark fits in Z and an ordinary application with literal operator Z has no f head or exit. The mark therefore reads b₀ or f q with q low. Its record proves the assertion.

### The contradiction

Fix i positive. Take a smallest common extended descendant of local Bᵢ and any low installation or different Bₘ, if one exists. On the Bᵢ side we have the literal guard. On the other side use the preceding lift or the other name directly. Thus the two lists have a common extended descendant. Follow the chosen Yᵢ by item 2. Its opposing payload starts at Yₘ with m different from i, a packed low installation, or a print. By item 1 a common endpoint is possible only at a pack. Comparing the contents gives a strictly smaller counterexample.

This rules out the common descendant forced in §2, including for representatives only β-equal to the answers. Hence the original collision is impossible. The single closed map t ↦ U(t) supplies the promised injection. This proves the theorem.

## 5. Tests of the implication

**Which selectors?** Apply the theorem to F = G itself and the identity observation. Every ordinary selector p(f) satisfying p(f) = f(p(f)) openly returns local B₀ at G. Indeed use it at two coordinates and apply [Fixed guesses](fixed-portfolios.md#4-no-first-wrong-approval). The same holds for all productive p(f) returning periodic values at two coordinates. In contrast, for every normal decoding pair R,Q of §1 for G the single family U separates **all** closed labels there. A normal program for a particular operator is a genuine additional input to the proof. The collisions on uniform selectors do not imply the collision in §1.

**Two interpretations.** Suppose for two coordinates one open observation p(f,b₀,b₁,z), with z supplied by a point on a complete F-history, gives a periodic result at each coordinate after installation. If two such points give different named results at one coordinate, the theorem already gives the injection by using just that coordinate as a closed observation. In fact the two-coordinate hypothesis gives a shorter obstruction to finite count in this case. A positive answer forces the open expression with z supplied to equal fᵏ b₁, by Fixed guesses. Abstract the three letters in the observation. This normal result forces constancy on all complete histories under finite count by [C013](../research/claims/C013.md). The single-coordinate theorem requires no second test and no open exit.

**Hidden arguments.** In §2 a common extended descendant of M N and M′ N′ with both operators having no abstraction reduct forces common extended descendants of corresponding children. Neither operator can supply a binder by §1, nor can the extra rule fire across either application. Thus before applying the theorem we may also follow a common finite path of such application projections. This is an implication of the proof. The projections need not be implementable by λ-terms.

For example put D(u) = Ω Ω u. Any operator with D(B₀),D(B₁) on complete histories admits the injection. The two points are distinct by cancellation. Yet **no closed observer of those two points** returns B₀,B₁ in either order. Indeed such an observer gives, by marking its inputs, reducts of the names agreeing except at disjoint positions occupied by reducts of the corresponding inputs. To see this, join each application to its answer and lift outside the marked zeros to reductions of the open observation. Join the two open reducts, then replay on each side with the actual copies. The marks never supply binders.

Compare the positive side with the other, initially low, using the [old-position argument](paired-guards.md#2-an-open-path-to-an-argument). No mark fits in Z or covers a whole guard application Z L′, since it has literal operator Ω Ω. A closed mark cannot cover a list position with the local c free. A pending positive payload cannot be a mark since it reaches a binder. Its normal final tag cannot contain a mark. Hence at the selected old position the two pending alternatives would again be incompatible. The only possibility is two packs, neither covered by a zero mark. Inside, the same comparison continues between a reduct of the positive name and a reduct of a low installation. This gives an impossible strict descent. In particular observation by an ordinary program at the original names cannot be inferred just from two inequivalent points. The same argument for the absence of that observation applies to D(u),D(v) with arbitrary closed fillings.

**Why different histories alone are insufficient.** In [Two readings §3](paired-readings.md#3-applying-the-test-to-the-two-lists) use the same gate and second field, but let the first field accept **all** positive fixedness proofs with no negative tests, printing the candidate against Ω. Keep the special link and repeat the addresses. Then every fixed point is in the one default row and the entire closed count is one. Yet the protected point is fixed by the gate calculation, so arbitrarily many distinct first-field addresses can print that very point. At any two such addresses its old position can change by the first case of [the address test](paired-readings.md#1-the-address-test) with a sufficiently large allowance. The test can be repeated independently inside occurrences of that same class. This control changes the program. It neither settles separation in the original program nor permits an extra class to be inferred from the change of positions.

**What remains.** Can the common-descendant argument work without an a priori list spelling of the answer? In particular, for a given pair of different closed terms can one always choose a normal decoding of the proposed F for which two changes as in §2 cannot yield a common descendant? A bound on the head abstractions in the two starting terms alone would miss redexes created by substitution. No such general separation has been proved.
