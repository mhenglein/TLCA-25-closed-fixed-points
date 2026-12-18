# What an open controller can certify

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7826748147) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7827136120) · [Review](../reviews/protected-evaluations.md)

We test a proposed way to protect the computation that decides which fixed inputs to identify. Require the submitted proof to work with the controller still a variable. Use **one normal controller** in the ordinary list, with no extra controller tag in the field. A proof may choose its own representative of the fixed class. There is no bound on its price, on program size or on the time it spends in a delayed argument.

**Result.** There is a single open operator F(z), with only z free. From any computably enumerable W ⊆ ℕ one can effectively obtain a closed normal controller Z. Consider the classes at F(Z) having a representative X(Z) for some X(z) with

    F(z) X(z) =β X(z)                                                     (1)

openly, z the only allowed free variable. The number of such classes is exactly

    1 + |ℕ ∖ W|.                                                          (2)

In particular we get every positive finite count on this promise. It includes **all** ordinary fixed-point combinator answers at F(Z). One can prescribe which members of a single sequence of open solutions survive separately, the rest going to the default. All other open solutions go to that same default. The sequence is independent of W.

**Full count.** There is a closed injection of the whole closed β quotient into the remaining fixed classes of F(Z), outside *all* instances of (1). This includes arbitrary divergent inputs. Thus each of these operators has count ℵ₀. There is no inference of (2) for the unrestricted problem.

Section 6 gives a further necessary condition on the **unrestricted** programs of [Nested cuts](nested-cuts.md). Each fixed scale must have a single input expensive both to reach any specialized open answer and to compare in the specified way with every other input.

The injection uses a different way of passing the very same normal controller. It is reconstructed by an inspected closed program. The two ways of passing it can be distinguished in a finite reduct even if the code is copied under a binder. Compare [Printer prefix](printer-prefix.md), which replaces the tail of an infinite stream, and [First back](first-back.md), which uses an internal delay to escape a price bound. Here a single finite normal form is installed for a variable and every open proof at that variable is allowed. All the mathematical claims below are ordinary arguments in finite λβ. The original [TLCA 25](../research/problem.md) remains **open**.

## 1. The operator

Use the [single list](nested-cuts.md#1-the-list-and-the-new-terminal). Write application to the left. Use I = λx.x, K = λx y.x, K′ = λx y.y, J = λx y.x y and C = λx y v.x v (y v). Before installing p and q put

    t₀ = λh.h I                            s(t) = λh.t h I
    G(t) = q p q a t                       H(t,u,v) = p p q a t (a u) v
    B[u] = λa.H(t₀,u,G(t₀))
    Mχ(t) = t I z χ t                     Vχ(t) = B¹⁰[Mχ(t) I]
    f_z = λp q a t w v.p p q a t (a V_K(t)) ((p p q a (s(t)) w (G(s(t)))) v)
    g_z = λp q a t.H(s(t),V_K′(t),G(s(t))) G(t).

Here χ is K or K′. Use a fresh local a at every insertion of B. Write B_z for B with p=f_z and q=g_z, and F(z) = λx.B_z[x]. The superscript on a context counts literal nests. The occurrences in Vχ use free p,q before installation. Define

    S(z) = A_z A_z I                      A_z = λl v.B_z[l l v].

Then S(z) →² B_z[S(z)]. At either free z or any closed normal Z the generators are normal. At a supplied numeral tⱼ the term tⱼ I reduces to I. A raw print in the open list therefore represents

    B_z¹⁰[z χ t̄ⱼ I]                                                       (3)

where the bar denotes the normal numeral. The innermost term is neutral, with head z. No controller is executed in (3).

We recall the field facts used below. A finished field has a binder over a six-argument stage with literal generators, normalized index and wrapper a u. Its tail is the four-argument G or another stage applied to a tail, recursively with the appropriate indices. From an unfinished reduction one can complete to such a field. Old wrappers move whole and separately under later completion. Each additional wrapper has a reduct of a raw print as payload. Indeed each whole front block puts a new front at that stage and sends the former front down into the first child. Each back block at a terminal adds another child. Factoring to the six-operand stops and recursing at the permanent tail applications gives the reading on an arbitrary reduction, as in [Nested cuts §1](nested-cuts.md#1-the-list-and-the-new-terminal). The [link](delayed-register.md#1-no-extra-stage-argument) at j gives B on the front raw equal to B on the back raw. Use one front on one side and one back on the other at the chosen address, lifting through earlier fronts.

Keep enclosing names free at a choice of payload. A spelling means any term convertible to the indicated input with those names free. At an open fixed input any choice in any finished presentation gives another spelling of that input or one of (3). At a positive power r in (3) the alternatives are the next smaller power or a new (3). To see this, join to the literal field and retain all the old wrappers. Call a term guaranteed through l levels if l = 0, or it admits a finished field and every choice in every such field is guaranteed through l−1 levels. In the open list each fixed input is guaranteed through eleven. In contrast, the rth power on the neutral, 0 ≤ r ≤ 10, has a path to a neutral at depth r, so cannot be fixed. These assertions use no normalization of a general payload.

**Recovering the controller.** If B_U[x] =β B_z[y] even with arbitrary U, then U →* z. Finish a join on the z side. On the other side factor to that six-operand target. The deterministic head blocks reinsert f_U at every six-operand stop, without reducing in U. Hence f_U →* f_z. In this generator the occurrence of U in t I U χ t I is under neutral t and outside any intervening redex. Its reduction to z follows. In particular a field at a closed Z cannot be a field at free z.

## 2. Two ways to supply a controller

For an SKI expression G write data(G) for the normal Church tree taking four arguments for application, C, K, I. The [forward bracket compiler](../formal/FrontierResearch/Generator.lean#L52) gives an expression reducing to any specified closed term. Let R compile λk x.B_k[x]. Write E = C I I I (K I I) as an expression. Put

    Q_n = data(Eⁿ⁺¹ R)                  D = λr q k.q J I I I (q J C K I k (r r q k))
    P_n(z) = D D Q_n z.

Here E acts repeatedly on the expression following it. These normal codes are distinct by size. Firing D D creates a new D D under q,k. The outer all-I traversal gives I. Each E in the second traversal gives I, and decoding R supplies the indicated two-argument operator. Consequently

    P_n(z) →* B_z[P_n(z)].

At a closed normal Z also form R* = data(E R₀) where R₀ compiles **λk x.B_Z[x]**, ignoring k. Set

    T(v) = D D R* v.                   T(v) →* B_Z[T(v)].

The second traversal now supplies the controller internally. The last v is still passed to the next call. The path uses no contraction inside v. Both openings extend full development of the call, provided we also develop v in the second one. Thus exterior waves with one such opening per wave overtake any finite reduction, by the parallel triangle. A **display** to a terminal is a reduction to d nested finished fields with one chosen wrapper at each and that literal terminal at the end. At d = 0 only the literal target is required. For the target family T allow any last operand, even open under the surrounding binders.

### Reading the input of a call

We give the argument at a literal root now. If D D Q u reduces to D D Q′ u′, where Q,Q′ give these prescribed openings on the same list with a parameter unchanged down the old slots, the original self-application has not fired in the cases below. In particular

    P_i(z) →* P_j(z)  implies  i = j,             T(v) →* T(w)  implies  v →* w.   (4)

Consider each assertion separately. Mark the first D D, and at every firing mark its successor inside r r q k. Other steps move, copy and erase whole marks. The halves are normal. Choose N positive, greater than every generation reached, counting from zero. Replace generation g by L_{N−g}, where c is fresh and

    L₀ = c,                    L_{i+1} = λq k.q J I I I (q J C K I k (Lᵢ q k)).

Every marked contraction becomes literal equality. Every other step replays, since the replacements have no free names other than c. The modified source reduces to Bⁿ[c Q u] with n=N and B the indicated installed or open field. At the target, no D D fits inside a normal half or the normal code. Thus marks are possible only at the root self-application or inside the last operand. Write u′ₙ for that operand after replacement. If the root application is unmarked, open the target N times to Bⁿ[D D Q′ u′ₙ]. If marked at generation g, it gives Bᴺ⁻ᵍ[c Q′ u′ₙ].

In the comparison of these two powers, the path to c Q u on the source side must always continue through an old slot of the target as long as both powers last. The remaining power on c Q u cannot equal a fresh print, since it retains the fresh name c in every finished continuation and the print is independent of c. This can also be checked by finishing a join and following the old wrappers. An unmarked target would put a term with a binder reduct against the neutral c Q u. A positive g puts a neutral on the target side against a binder on the source side. Thus the mark is original. Its firing would have left only higher generations, so it never fired. Normality gives (4).

On the open list no power down to the neutral in (3) can have a display to P_j(z). All its possible endpoints still belong to those nonfixed classes. From S(z) a depth zero hit is impossible by arity on its weak head path. In any positive display take the two head steps first and use field reading. Only the old S(z) could work, giving a shorter display. For P_i(z) a prescribed opening may include more steps than those to the first binder. We compare through a join, to avoid any unproved decrease in display depth.

**Comparison through a completed join.** If two of the P calls are convertible, complete a join on the second side by canonical waves to d fields with that second call at the end. Every other slot along this route is a raw reduct. Apply the generation replacement on the first arm to this actual endpoint with N also greater than d. The d displayed fields remain fields. The marks cannot lie in normal components or over a wrapper with variable head. The possible self-applications on the exterior spines have a six- or four-binder operator, whereas D has three. Through those d fields the source c-path must use the indicated wrappers. Indeed, if it chose a different slot, putting D D back for c would equate a raw reduct with the fixed class of the source. Every Lᵢ so restored is convertible to D D. At the terminal compare Bᴺ⁻ᵈ[c Q u] with the translated second call as in (4). No mark at its root gives the same neutral versus binder contradiction after N−d openings. A root mark of generation g forces N−g = N−d and c Q u =β c Q′ u′ₙ. Hence Q=Q′. This proves pairwise inequivalence on the open list. Any equality to S(z) would give a display from S(z) by the same cofinal waves, already excluded.

This completed-join proof also applies to T(v), T(w) as soon as **no raw reduct equals T(v)**. In that case it gives u =β u′ₙ by the rigid c head. Restoring D D for c gives v =β w since the last operand of the completed second call is a reduct of w. This treatment allows arbitrary redexes and even extra self-applications in the last operand.

## 3. Root reflection and the open decision

For a spelling Y(z) guaranteed through four levels on the open list we have

    Y(Z) →* P_n(Z)    implies    Y(z) →* P_n(z).                         (5)

One guaranteed level already excludes Y(Z) →* T(v) for any v. These assertions allow additional free names. Z can be any closed normal term.

### Head tests

Use exact [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). The open head path to the field binder also works after substitution, since it never calls the free variable z. Any reduction to the prescribed call stops on this path with three operands left and a binder as operator. At the stop the four components reduce separately after substitution. Compare the first three openly to D,D and the required normal code. Test weak heads recursively under the open binders and at the exact arities of variable heads. Keep all names distinct.

At the first point of disagreement in such an open test that succeeds after substitution, the only possible obstacle is a term with head z. Indeed an infinite head computation which never reaches a variable or a binder persists under substitution, and any different binder or other variable at a requested head persists too. Thus we can reach the requested components with some subterms replaced by z-headed terms. In the decision argument below a hole with no weak head form is also possible. Such a hole stays blocked on any substitution for its local names. A z-headed hole stays z-headed on substituting for the local names with z free.

We spell out the demands on this damaged call. Use the [two-traversal test](nested-cuts.md#2-the-root-test).

1. The activation spine must expose the two traversals. The all-I traversal reads every node of the Church tree down to each application prefix and leaf. At a binary node J passes the second child to the first, which acts as I before the second is needed on the continuation. A hole anywhere on this computation prevents even the field binder. Every leaf kind occurs, so the J and three identity arguments used here are tested too.
2. In the second traversal the leading E tests the supplied J,C,K,I before giving the identity. This is the [forcing prefix](return-components.md#which-cuts-stop-the-program). The discarded second argument at K does not hide part of the code, already tested by the first traversal. Additional E prefixes leave this calculation valid. Decode the intact R or R₀ before supplying the final two arguments. The whole second traversal with its two applications must be present. A hole in the last, recursive **operand** itself need not yet have been tested.
3. For R₀ the field now has the closed controller Z, impossible by §1. For R the supplied k argument must reduce to z, also by §1. A hole at the bare k occurrence cannot do this unless its entire neutral head is z with **zero** arguments. But that bare z at an originally required k cannot have specialized to the locally bound variable k, since Z is closed. The actual last argument of the original call, in contrast, can and must reduce to z.
4. Continue in the original wrapper. The next call needs the spine of r r q k, its operator r, the supplied code q and the new supplied k. The same argument at k excludes a hole at its bound occurrence. The operand r is needed as operator one call later. The initially passive D is first active in call two, so the same checks through call four suffice. Guaranteed levels justify these continuations. They give the required field at each step by joining and retaining the indicated wrapper. No claim that an arbitrary open neutral remains inert after installing Z is used.

This proves (5) and the assertion for T. For an open decision at a **fixed candidate n**, run the component tests in parallel at each of the finitely many stops, including a test of the last operand against z. On a finite discrepancy reject that stop, and on complete agreement accept. Otherwise the outermost outstanding subtests on the finite normal targets would have no weak head forms, contrary to the same demand argument. Thus the decision terminates on the stated promise.

**Three levels would be insufficient.** Write the closed normal controller as Z = λx₁…x_s.x_j V₁…V_l. Set m_z(r) = z U₁…U_s with U_j = λu₁…u_l.r and all other U's I, choosing fresh binders. Thus m_Z(r) →* r. In the second half only, replace r r q k by r (m_z(r)) q k, obtaining D′. Then D D′ Q_n z specializes forward to P_n(Z). With z open its first three old tails are

    D′ D′ Q_n z,
    D′ (m_z(D′)) Q_n z,
    m_z(D′) (m_z(m_z(D′))) Q_n z.

The third has rigid head z. The preceding three layers give three guaranteed levels, since all other choices have ten. The term cannot have four, so cannot hit P_n(z). This uses just one change in one of the halves.

### Infinitely many codes

At each stop first compare also to the limiting tree of Q_n, together with D,D,z. After the four data binders this tree has an endless right spine of application nodes with left child the encoding of E. Run the finite observations fairly. A finite discrepancy excludes all sufficiently large n, effectively by the length of the tested paths, leaving finitely many fixed-candidate tests. Without a discrepancy, every demand in a finite prefix finds either the indicated node or a permanently blocked hole. In the all-I traversal a blocked demand precludes a binder. Otherwise the traversal must pass arbitrarily many copies of E before returning to the continuation. More explicitly the outer J and the left E at each new level must act before the tail can finish. This forces arbitrarily many head steps on the original path to the field binder. Weak head factorization justifies reading a demanded portion as needed, without first normalizing the remaining tree. Thus a discrepancy must occur. The procedure decides a root hit at **any** n and gives the index if one is found.

### One depth allowance for all codes

On the promise (1) there is a partial computable classifier, total there, with answer n at P_n(z) and a single answer ⊥ elsewhere. To verify it, join X(z) to B_z[X(z)], with the latter finished. Write U for the original payload after that reduction. We have X →* U and X →* E₀[U] for this finished field E₀, and U is fixed. Find also U →* Z₀ ←* B_z²[U]. These finite comparisons are obtained by proof search. Take K₀ ≥ 1 bounding the ordered binder word sizes contracted on the U arm of this last join, as in [Meeting prefix §2](meeting-prefix.md#2-finite-data-and-repeated-choices). Use the bound

    M = max { right depth of V | U →≤2K₀ V }

over individual β steps. It is independent of n.

Use the [interval argument](nested-cuts.md#6-an-operator-with-a-conditional-count) at each P_n. Here are the hypotheses and the changes. Every presentation of a fixed input has exactly one fixed slot, since all the other slots are nonfixed stalls or their powers. In any completed join these choices must coincide. If U =β P_n(z), cofinality gives a shortest display at U to that literal terminal, of some depth d. Project the U arm of the second join across the display. At Z₀ the first two fixed choices are forced, leading to a reduct of U. Thus two marked openings must occur, since otherwise replacing the unconsumed self-application by a fresh c gives a completion to at most d+1 fields, with the single new terminal c Q_n z in case of one opening. Restore D D as in [Meeting prefix §3](meeting-prefix.md#3-proof-of-the-prefix-bound). Pulling back the suffix would contradict minimality. The first contracted binder has the displayed left D history, the second contains the displayed right D history via the first r in r r q k. There is no redex in z or the normal Q_n.

The [old operand argument](splitting-heads.md#getting-an-old-operand-edge) now yields V in the bound with a display at depth d and intact right edge of D D. Append this same display to the two paths from X. Join with additive weights and continue to canonical waves to reach at least d+1 levels and a final P_n(z). The final D D descends from the indicated one in each arm. Indeed all selected slots agree by uniqueness. If the final P_n(z) were unmarked on one arm, it would have no mark at all by normality of the other components. The open replacement of §2 on that arm, to a generation beyond this finite join, would force a fresh neutral down its old choices inside the unmarked terminal, impossible. Project back from the final right D binder. The extra k does not affect the path back via the second r. Put one unit on each of the first d+1 wrapper edges into its payload. As in the cited argument the two copies of the path above the intact edge in V have equal widths of sum d, shifted by one. [Noncrossing](gate-intervals.md#1-noncrossing-without-a-normal-form) gives d ≤ M.

Run the root decisions through depth M, following the fixed choice at each [early cut](nested-cuts.md#4-all-earlier-operands-at-once). These choices are available by fresh fixedness joins, with enclosing names free. Each early descendant is again a spelling of U. Any hit proves membership in the claimed class. A positive display can use only the fixed slot. The early cut therefore preserves a display one shorter, so the bound proves completeness. Distinctness in §2 makes the answer unique. The result concerns the **open** equation before installation.

## 4. After installing a program

Suppose at every address and side the program is total, choosing an X(z) with proof (1) and a number N ≥ 100. Require Mχ(tⱼ) after installation to reduce to the normal code

    λi.Ŷ                  Y = B_Zᴺ[X(Z)],

where the hat replaces every application u v recursively by i û v̂ for fresh i. Supply I and contract the inserted identities inside first. These take two parallel rounds together with the initial substitution. Every installed raw print therefore represents its specified fixed input. Use S(z) on the back throughout. By the links of §1 every approved instance X(Z) equals S(Z).

**Separation lemma.** Use one of the following targets.

* P_j(Z) for an index j such that no instruction has input in the open P_j(z) class.
* The family T(v), including any last operand.

For the first target let X(z) be any open fixed point outside P_j(z). For the second let X(z) be any open fixed point. Then X(Z) has **no display** to the target.

We give the details of how substitution before a computation is handled. Let h be the minimum depth of a display to the target over raw prints. Write δ for minimum depth of a display, with infinity allowed.

### Two costs independent of the instructions

We use the [normalization projection](normal-inputs.md#1-a-projection-for-any-literal-target) and [early cuts](nested-cuts.md#4-all-earlier-operands-at-once). The necessary terminal hypotheses are as follows.

* One parallel round across a display adds at most one field. The only possible initial opening is D D. Work in a last operand v remains permissible.
* Normalizing any disjoint set of normalizable subterms at once adds at most three. For this apply the [box proof](nested-cuts.md#3-the-terminal-in-a-normalization) with the additional argument k. The marked next D D is still r r, under the two waiting binders. If four marked openings in succession are possible, the operator occurrences are unblocked forever, since by then the right half and both its r occurrences have been used. Such a decorated call cannot have an internal normal form. In a purported normalization there could be no remaining mark, and the generation replacement of §2 deeper than that normalization would force a fresh c in an old slot, a contradiction. Otherwise the first blocked generation is at most three. At that generation make the open replacement and join to the prescribed fields, then restore D D. This needs at most three choices. Extra boxes on k and work in a last operand do not affect the recurrence of the two halves. For T, after erasure of the boxes one may keep any reduct of v. No normalization of v is assumed.

In the early cut, the additional operands of D D all leave its upward operator spine capable of a binder. A step prescribed on the permanently binderless stage or tail spine cannot strike this redex. For T a step in v does not undo membership in the target family. Thus, for a **positive** display of depth l at any spelling with a specified finished comparison, either one of the early payloads has a display of depth l−1, or a raw print has one of depth at most l+2. In the second case the three units are for normalizing the exterior before subtracting the first choice. In the first case the marked wrapper gives the exact earlier descendant as in the cited cut.

### Minimum over the raw prints

If h is finite, at a minimizing raw the ten literal old choices are compulsory. Any departure would give a shorter raw display. At the remaining Mχ(tⱼ) I normalize the operator and spend the two rounds. Thus δ(Y) ≤ h−5. Its N old choices too must be taken by the same minimum argument. This proves

    h ≥ 5 + min over instructions (N + δ(X(Z))).                          (6)

One may take the unnormalized numerals in h since the other versions are their reducts. Conversely any finite display on a specified X(Z) gives a finite raw display by ordinary decoding and old choices.

### A short display would lift to the open list

Take any X as in the lemma with a display at X(Z) of depth d satisfying d+20 < h. Carry the display through the following descent. The current input Y(z) is an open spelling either of this X(z) or of a power with 0 ≤ r ≤ 10 on the neutral z χ t̄ I of (3). The current display is at Y(Z). Permit enclosing names.

1. If the current input has four guaranteed levels, a depth-zero hit is excluded by §3. In the P case it would put an open fixed spelling in the wrong class or make a stall power fixed. In the T case one level is sufficient.
2. For positive display depth at a field, take the early cuts **openly**, with the chosen field obtained from §1. They are still valid supplied cuts after substitution. The spine steps, permanent field head, generator arities and rigid wrapper heads survive substitution. At the indicated stops the component paths specialize and Z itself is normal. The fresh alternative above is too expensive. Descend with depth decreased by one to an actual earlier payload. It has one of the asserted open classes by §1, since its open reduction to the specified payload is part of the cut.
3. At r = 1,2,3 with depth zero one can first open the terminal once, using its old slot, and then use step 2. The new depth is zero. A return to r = 10 is excluded by step 1, and otherwise r decreases.
4. At r = 0 we have Y(z) →* z χ t̄ I by normality of that open term. Start with (λz.Y(z)) Z, which has the given display by prepending. Normalize **the operator before substituting**, costing at most three, then spend one round to reach Z χ t̄ I. This is a reduct of Mχ(tⱼ) I for that instruction. Prepending the ten literal layers gives h ≤ d+14, impossible. No claim about replacing unreduced portions of an installed controller is involved.

There cannot be an infinite descent. Positive depth decreases until reaching zero, unless the neutral is reached sooner. At zero the only extra descents decrease r. This proves that no such short display exists.

If h were finite, (6) would give an instruction with just such a display, since its input satisfies the open condition in the lemma. Hence h is infinite. Now every finite display under consideration is short. This proves the lemma.

In particular S(Z) differs from each omitted P_j(Z), and two different omitted indices still differ. Any equality would give the forbidden display by joining to canonical waves. The same argument rules out equality of **any** instance of (1) to T(v). This includes every raw reduct. The completed-join argument of §2 therefore proves the unrestricted injection.

## 5. Installation and count

Given the enumerator of W, enumerate all open fixedness proofs and run the §3 classifier on them. Approve every ⊥ answer and every numbered answer that enters W. Use any total computable allocation of these approvals to front addresses with the other addresses defaulting to S(z). For example an address codes a proof and a finite time bound, with finite replay of the computations. Use N = 100+j at address j on both sides.

There is no circular request for the controller before writing its own code. Given an index for a two-input printing algorithm, write a closed normal λ-term Z = λχ t.… implementing it on the two flags and the spine numerals. Use the [sentinel conversion](key-projection.md#3-replaying-a-comparison-at-a-free-base) and the forward interpreter of [Nested cuts §5](nested-cuts.md#5-a-computable-test-for-the-threshold). Under the two binders one can guard every application in the program by t I, neutral there and equal to I at every supplied numeral. This produces normal syntax without running the algorithm. From the index, side and address compute the finite allocation above, form the syntax of X(Z) with that very controller, and return the code of the specified guarded normal form. Apply the ordinary [program recursion theorem](certified-histories.md#1-install-a-reader-at-each-address) to obtain the required index. The proof checking and classification concern F(z), independent of the index. The back needs only the default. Hence every instruction is total and the forward reductions of §4 apply.

Every instance of (1) is fixed by substitution. For an index in W the corresponding input is approved, and so is every ⊥ input. They all equal S(Z). For each unapproved index, substitution of open equality puts the instances of that class at P_j(Z), and §4 separates it from all others. This proves (2). In particular for an ordinary fixed-point combinator Y with Y f =β f(Y f) openly, take X(z) = Y F(z). The displayed injection v ↦ T(v) and countability prove the unrestricted count. The quotient in the domain of the injection is infinite already on closed normal numerals.

## 6. A necessary condition on the unrestricted instructions

The argument gives a test on **any** total program of [Nested cuts §5](nested-cuts.md#5-a-computable-test-for-the-threshold), including its original two controllers. The inputs here need only be actual closed fixed points. Give each side and address i an input xᵢ, a normalizing operator for its guarded code as in §4, and Nᵢ ≥ 10. There is no open-proof requirement. Also allow the one-controller syntax of §1. In the two-controller case write z for two independent variables, replacing the normal terms T in t I T p q t. On the open side the neutral of (3) becomes

    zχ f_z g_z t̄ⱼ I.

This is still normal. Recover both parameters at a full stage using f and g. Call a term a **specialization** if it is literally Y(Z) for some proof (1) at the corresponding open template. The billing below applies to actual terms. Allowing any convertible spelling in the definition of specialization without charging the conversion would not give the test.

Fix n ≥ 2. In a finite chain allow the following operations, each starting at the current term.

* Take up to n parallel β rounds for one unit.
* Normalize any disjoint collection of normalizable subterms for four units.
* Take any number of β expansions for free.

Suppose that **for each** i one of the following holds, with potentially different chains and targets. Write c for the cost of that chain.

1. From xᵢ reach a specialization with c ≤ Nᵢ+1.
2. From xᵢ reach B_Zʳ[xⱼ] with c ≤ Nᵢ+5 and r > Nⱼ−Nᵢ+c, allowing any j and r ≥ 0.

Then the full count is ℵ₀ via a closed injection. In particular at a finite count, **for every n one input must defeat all of these comparisons at once**. The first alternative includes any fixed-point combinator answer with its syntax specialized to this list. Compare [First split §6](first-split.md#6-counting-the-solutions-including-divergent-terms), which used S itself in the first price test, and [Bound arguments §3](bound-arguments.md#3-a-condition-forcing-infinitely-many-fixed-points) for prices involving a second input.

### Slowing the rival

Use R* for the actual closed list and Iⁿ in application for n separate arguments. Replace T by

    Dₙ = λu₁…uₙ r q k.q J I I I (q J C K I k (r Iⁿ r q k))
    Δₙ = Dₙ Iⁿ Dₙ                    Tₙ(v) = Δₙ R* v.

The added binders are unused. This still gives a forward opening and the root exclusion for T in §3. At a proposed stop use n+3 operands and ignore the dummy arguments. The dummy binders leading to r are necessary. In the first demanded traversal the same closed controller is forced, irrespective of what survives in the recursion. Additional dummy arguments in the recursive code do not affect this obstruction.

Use the family of all last operands for the terminal. As in the [delayed prefix argument](first-split.md#6-counting-the-solutions-including-divergent-terms), transporting any display along a chain costs at most c further choices. The first n rounds in the prefix can only contract the successive dummy redexes, since each next redex is new. Complete one opening as needed. For simultaneous normalization, mark the entire Δₙ, including intermediate phases with dummy binders remaining. Its new spine is generated by r Iⁿ r, and both new halves come from the operand. From the second generation onwards the interior spine and the sites for both r occurrences always come from the original right body. A newly blocking box from those sites stops generation two or three at latest. In a finite internal normalization truncate one generation beyond the first blocked generation, completing the surviving dummy phases and the r application after erasure. The same fresh variable proof then gives at most four choices. In the always unblocked case truncation beyond every used mark rules out an internal normal form as before. This verifies the hypotheses of the cited argument with the inspected code. The early-cut alternative now costs at most l+3 for a new print from depth l, or gives the same exact l−1 for an earlier payload.

For the completed-join comparison treat every intermediate dummy phase at generation g by the same replacement as Δₙ itself. At the displayed terminal with head Dₙ a proper intermediate phase cannot sit over its head redex, since the remaining binder count would be smaller. Marks can otherwise lie inside the last operand. In a finished exterior a marked prefix with a dummy binder left would have a head redex taking I, whereas the f and g redexes take f. With all dummy binders gone the operator would have three binders, different from six and four. The fresh variable proof thus gives the same injection if the raw minimum h for Tₙ is infinite.

### Prices at a minimizing input

Suppose h is finite. Normalization costs four and the two decoding rounds together cost one. The ten preliminary and all N literal choices at a minimizing print are still forced. Thus h ≥ L+5 ≥ 15 for L = minⱼ (Nⱼ+δ(xⱼ)), and L is finite. Choose i minimizing L, which need not minimize h. Then

    δ(xᵢ) ≤ h−5−Nᵢ.                                                     (7)

No specialization can have a display of depth d with d+3 < h. Indeed use the descent of §4, with the one-level root exclusion for Tₙ. No zero-depth extension at a field is needed. A neutral can first be reached after at least eleven descents, one to a raw and ten down that raw. At such a spelling Y, normalize the operator in (λz.Y) Z for four units. With two variables abstract and supply both. The resulting one or two head steps are free for this comparison. A positive display can take them first by head factorization. A zero-depth display also must take them, since the terminal has n+3 operands and the stops here have at most two. Thus the neutral instance gives h ≤ d−11+4+10 = d+3 by prepending its ten layers. This is impossible.

The first alternative would now transport (7) to a specialization at depth at most h−4. The second would give depth at most h at the literal power. All r choices must be old, so

    r + δ(xⱼ) ≤ δ(xᵢ) + c,
    L ≤ Nⱼ + δ(xⱼ) ≤ L + Nⱼ − Nᵢ + c − r < L.

This contradiction proves h infinite, as required. No conclusion about the number of unrestricted inputs follows from very high comparison prices alone.

## 7. What repetition alone fails to protect

Here is a control on the attempted extension from (1) to arbitrary closed comparisons. It concerns genuine residuals, with no new work in unrelated slots. Keep B fixed, take

    H = λr.(r r)(r r),        Y = H H,        V(y) = L L y,
    L = λu v.B[u u (v v)],    Φ(y) = y y.

At X = V(Y) take b to contract just Y, giving U = V(Φ(Y)). Take a to perform the two V head steps, giving B[U]. This is a fixedness comparison. In the repeated squares of [Meeting prefix §2](meeting-prefix.md#2-finite-data-and-repeated-choices) one may take sᵢ = V(Φⁱ⁺¹(Y)). On one arm expand the innermost Y's in parallel and then take the two head steps. On the other replay these expansions in the two copies made by the head steps. These are literal substitution squares. All the early work by b can thus have exponentially many later copies in one argument. Even the ordered histories modulo the equations identifying corresponding a and b labels in U do not count the repetitions. On the two pairs of H binders in U the a histories are the original left and right binder letters. On b they are the corresponding four substitutions of the right half with the argument brackets of the left binder. These equations identify every later left binder word with the first one, by induction on the binary expansion.

This control does **not** fire a later selected controller. It rules out a simple bound on all the inherited work from the number of initial contractions or their classes under those equations. The [late split](meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed) also cannot by itself give the fully authorized computation. Treating an actual closed controller as a new variable loses an entire injection by §§2–5. Freeze that attempted coverage argument. The next question is whether any program with only finitely many fixed classes can meet the simultaneous, per-input lower bounds of §6 once the inputs themselves have to authorize the harder comparisons. This is still a question about the list family. There is no reduction here from general operators to that family.
