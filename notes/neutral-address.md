# A single closed test of the controller

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849519629) · [Address](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849542381) · [Closed test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849672220) · [Checks](../reviews/neutral-address.md)

Use the one-controller list F(z) of [Protected evaluations §1](protected-evaluations.md#1-the-operator). Put θ = (λx.x x)(λx.x x). For a closed normal controller Z, count the following classes.

    [W(Z)]   where F(Z) W(Z) =β W(Z)
             and F(θ)ᵐ W(θ) =β W(θ) for some m ≥ 1.                       (1)

Here W(z) is any finite term with at most z free, powers mean iteration and the two equalities are independent closed conversions. Equivalently use arbitrary closed operators W applied to the two arguments. Count a class if **any** representative qualifies.

**Claim.** For each computably enumerable R ⊆ ℕ we can install Z so the count in (1) is exactly

    1 + |ℕ ∖ R|.

The count stays the same with m = 1, or with an open fixedness proof required. But the unrestricted count for every such Z is ℵ₀. In fact **every** total installation printing only trials as in (1) with the padding below admits an injection from the whole closed β quotient outside (1). For this obstruction we may replace periodicity at θ by any infinite history, without effectiveness. All arguments here are ordinary proofs about finite pure β, including nonnormal terms. [TLCA 25](../research/problem.md) remains open.

The first six sections prove this claim. [§7](#7-all-literal-returns-can-be-admitted-and-another-injection-survives) allows all literal forward cycles, [§8](#8-changing-state-at-every-return) tests returns with changing state terms and [§9](#9-all-rates-at-once-including-matches) proves another injection unless almost all of a family of unsolvables occur at finite Böhm-tree positions in the states. These extensions concern the unrestricted count for the indicated programs.

## 1. Open addresses

First a shorter price estimate for the motivating test. In [Spine addresses §1](spine-addresses.md#1-notation-and-statement) replace h+6 by **h+4**, or h+3 when h > 0. This paragraph uses that note's V = t I C f g t I and P = Q D, only here.

Take the open finished comparison of §3 there, keeping the old x, with each print exposed to a free head followed, after some operands, by C, f, g, t, I. The free head is forced because even two distinct numeral instances are possible, as proved there. At a closed instance the prefix before C reduces to I, and the penultimate operand to the supplied numeral. Make the [early cuts](nested-cuts.md#4-all-earlier-operands-at-once) openly down to each wrapper, leaving its payload Y reducing openly to the specified value. This works also with unnormalized indices. The operator arities, rigid heads and permanent applications used at the cuts remain valid, and indices need normalize only after closing. After substitution the first choice either gives a fresh print with depth ≤ h+3 or an early payload with depth h exactly. This uses the marked argument in that cut and the [three-choice terminal bound](normal-inputs.md#2-three-choices-suffice-at-the-terminal) for Q D. A step on a permanently binderless spine cannot hit Q D at the end of a display.

For x, expose the free head x with no arguments. For a print take the open weak head steps of Y to the free head. By factorization the components still reduce separately to the required operands. These same steps work on closing. A display of positive depth needs the first binder, so it can still be taken after those steps by head factorization. At depth zero first open Q D once, choosing its old operand. Now normalize **together** the whole prefix before C to I and the last five arguments to the stated values with the index normalized. This costs at most three, and the actual print reduces to the result. For x the head steps alone give the input. This proves the estimate. In particular the proof avoids thinning an already developed terminal. We turn to a parameter for which we have only closed proofs.

## 2. The two tests

From now on use [the exact single list and terminals](protected-evaluations.md#1-the-operator). Recall

    G(t) = q p q a t                   H(t,x,v) = p p q a t (a x) v
    B[x] = λa.H(t₀,x,G(t₀))           F(z) = λx.B_z[x]
    Vχ(t) = B¹⁰[t I z χ t I]
    f_z = λp q a t w v.p p q a t (a V_K(t)) ((p p q a (s(t)) w (G(s(t)))) v)
    g_z = λp q a t.H(s(t),V_K′(t),G(s(t))) G(t).

Use p=f_z, q=g_z for installation, fresh field names a, t₀ = λh.h I, s(t) = λh.t h I, and write Nⱼ for the normal numeral at j, with j+1 copies of I. Each generator has exactly one controller occurrence. A finished field has normalized indices, a six-argument stage under its binder and a tail which is G or another stage applied to a tail, recursively at the prescribed indices. At a front expansion the old wrapper moves to a child and a new wrapper is installed. At a terminal expansion a child with a new wrapper is made. All earlier wrappers persist whole. Use [the field reading](nested-cuts.md#1-the-list-and-the-new-terminal), with enclosing names held free throughout. Call a field payload the operand of such a wrapper.

**Active side.** A total installation uses a closed normal Z. For each actual numeral and flag the operator t I Z χ t reduces to the normal code of B_Zᴺ[x] with N ≥ 100 and x an actual closed fixed point. The code is λi.Ŷ for the indicated Y with all applications u v replaced recursively by i û v̂. Two parallel rounds suffice after supplying I. Use S(Z) for every back, where S(z) = A_z A_z I and A_z = λl v.B_z[l l v]. The [front/back link and decoding](protected-evaluations.md#4-after-installing-a-program) give that every raw print and every approved input equals S(Z). This uses actual fixedness, without any preservation or separation result. Every payload of any finished field of a fixed point is itself fixed. Join to its literal unfolding and finish on that side. Each old wrapper on the first side reads a wrapper on the second, holding a reduct of the fixed point or of a raw print. In particular arbitrarily many successive choices are possible on **every** path.

**Disabled side.** At θ the only steps in generators are stutters. A raw print at j is equal to a stall of height ten, where the stalls are

    Lᵣ = B_θʳ[θ χ Nⱼ I],                  0 ≤ r ≤ 10.

Flags and indices may vary between stalls. L₀ has no binder reduct. At r > 0 every choice in a finished presentation gives Lᵣ₋₁ or a new L₁₀ by the same reading. No stall begins an infinite history

    Xᵢ =β B_θ[Xᵢ₊₁]                    (i ≥ 0).                           (2)

Indeed at any fixed field of X₀, completing a join puts each slot against X₁ or L₁₀. To see directly that stalls cannot have (2), use induction on r. If Lᵣ had (2), its literal old slot Lᵣ₋₁ would have to be X₁ or L₁₀. It cannot be L₁₀ since the latter permits **every** path through ten levels, while the former has a path ending earlier. The other case contradicts induction.

It follows that every finished presentation of X₀ has exactly one history slot, representing X₁. For existence, a continuation of that presentation can add only stalls, and after joining to the right side of (2) the right old slot must be represented. The same argument gives uniqueness. A periodic point provides such a history by going round the cycle backwards. We impose no periodicity on arbitrary histories.

## 3. Recovering open fields from two closed reductions

Here is the lifting step. Allow extra names held free. Suppose W(Z) is fixed, and W(θ) is either at the start of (2) or equal to Lᵣ with r > 0. Write Y for X₁ or for Lᵣ₋₁ respectively. Then for some U(z)

    W(z) =β B_z[U(z)] openly,       U(θ) =β Y,       U(Z) =β W(Z).          (3)

For r = 0 instead we have W(z) →* z χ Nⱼ I.

**A mixed field.** Permit each literal occurrence of f or g in a finished field independently to carry θ or Z. Use the arities and indices of the ordinary field. Expansion of a head uses its own controller and the supplied generators p,q in the ten templates. It forwards p and q unchanged. The old wrappers still move whole.

If such a mixed field is equal to an active fixed point, all its existing payloads are active fixed points, and the same holds after every finite expansion and finishing. For precision, join the mixed field to an ordinary active presentation and continue to a finished field on the ordinary side. Factor to that target on the mixed side. A stage still has no abstraction reduct. The deterministic head stops with six operands still occur exactly at whole blocks. At a stop, the operator and the two generator operands are rigid up to stutters. The wrapper and tail reduce separately. At a terminal, a four-operand g stop can give G, and a nonempty tail requires opening the terminal, then reading the two sides of its permanent application. Thus every earlier mixed wrapper occurs at an ordinary wrapper with its payload reduced internally. The ordinary reading proves the assertion. The same reasoning applies to a mixed field occurring as any such payload. No uniform choice of p and q across the field was assumed.

Consequently **no** exterior generator in this field can contain θ. To test a stage operator or a terminal operator, fire that head. To test p passed at a stage, fire the stage and then the new stage head. To test q there, open the terminal in the newly made first child. At a terminal first fire g and use the new child stage for p or the new terminal for q. These reductions are available before the join. Firing a disabled head makes a payload which reduces to ten fields using the received p,q, around θ χ Nⱼ I. Follow the old wrapper ten times. This would put a binderless term in a fixed class. This is impossible even if all other generator occurrences use Z.

**The comparison at θ.** Join W(θ) to B_θ[Y]. On the right continue to a finite finished presentation with one old box containing a reduct of Y. Outside the box require that every other payload is fully laid out as a finite tree of finished fields ending at literals θ χ Nⱼ I. We justify this extra requirement. Start on the right. Take waves extending parallel full development, doing a whole block at each existing exterior stage and terminal and normalizing indices. In each newly generated raw print expose its ten literal fields with the endpoint reduced to θ χ Nⱼ I. There is no need to unfold these new fields further in the wave that creates them. In later waves apply the same prescription inside existing trees, including to all newly created slots of earlier waves. At the old box do a full development of its contents in each wave. Only finitely many operations are used per wave. The result still has one old box, and all leaves elsewhere have the stated form. Each wave extends full development since the initial generators have no changes except stutters, and all old slots are retained. By the parallel triangle enough waves overtake the finite right arm. The common presentation is therefore a reduct of W(θ).

**Replaying at z.** Mark the θ's supplied by substitution in W(θ). Every contraction replays openly, omitting a stutter in a mark. An intact mark has no other internal step and cannot serve as a lambda at an outside redex. Thus W(z) reduces to the same presentation with the surviving marks replaced by z. At each exterior generator or leaf there is just one possible θ site, and no occurrence can straddle that site or the old box. Indeed outside the box the only applications of λx.x x to itself are the displayed sites. In the marked replay installed at Z the exterior therefore consists of mixed fields, and the leaves there begin with Z or θ. Apply the mixed-field argument recursively. Every exterior site must have been marked, including every leaf since θ χ Nⱼ I is binderless. At height zero the comparison is directly to the literal leaf, giving the alternative in the statement.

The box contents after lifting give U(z). They have no free occurrence of a newly introduced field binder since the contents at θ are a reduct of Y and substitution of closed θ preserves other free names. Hence the whole presentation can be obtained from B_z[U(z)] with no work inside U. Use the very same exterior expansions and the reductions of the guards to the free heads. On the active side the retained operand U(Z) is fixed by the mixed-field argument. Thus B_Z[U(Z)] =β U(Z). This proves (3).

**Two useful consequences.**

* Iterating (3) gives arbitrarily many open predecessor fields in the history case. In the stall case it gives equality openly to B_zʳ[z χ Nⱼ I]. In the history case every open presentation has one slot continuing the history at θ and the others equal openly to ten-layer stalls with free head z. This follows by joining to (3), retaining wrappers and using the disabled reading to exclude loss of the history slot. In particular there are four guaranteed levels in the sense of [Protected evaluations §3](protected-evaluations.md#3-root-reflection-and-the-open-decision) for every history, and at least r for a stall. This is a guarantee for **all** choices in any finished presentation, including new prints. It does not assert open periodicity.
* A specified finite disabled display to D D Q_j θ lifts to an open display to D D Q_j z at the same depth if W(Z) is fixed. Here D,Q_j are defined below. Indeed at the displayed fields mark and replay just as above. Even if off-path operands are arbitrary, the exterior generators of each displayed field must all be marked. The final θ must be marked too, since D D Q_j θ opens to a field with disabled generators. D and Q_j are normal. Conversely specialize any such open display. At the active instance every retained operand is fixed, but a selected covered slot could in principle have been a new print. For the stronger conclusion W(Z) =β D D Q_j Z when W(θ) =β D D Q_j θ we use the unique history choices below.

## 4. Recognition with no open proof

Use the two-traversal calls of [Protected evaluations §2](protected-evaluations.md#2-two-ways-to-supply-a-controller)

    P_j(z) = D D Q_j z,                T(v) = D D R* v.

The closed normal D = λr q k.q J I I I (q J C K I k (r r q k)) uses J = λx y.x y and C = λx y v.x v (y v). The normal Church tree Q_j encodes the forward bracket compilation of λk x.B_k[x] prefixed with j+1 copies of the tested identity. R* instead uses one prefix and λk x.B_Z[x]. These give canonical openings to B_z[P_j(z)] and B_Z[T(v)] respectively. A display at depth d is a reduction to d nested finished fields along chosen wrappers ending at the literal call. Depth zero means simple reduction to the call. At T allow any last operand, also with enclosing names free.

**An equality reflects.** Under active fixedness,

    W(θ) =β P_j(θ)     iff     W(z) =β P_j(z).                            (4)

Indeed P_j(θ) opens canonically despite θ. The waves in the cited proof still extend full development since the only extra steps are stutters. So the left equality supplies a display by completing a join. It lifts by §3. Its choices at θ must all be the history choices. A stall cannot have a display to a fixed terminal since its successive choices give only stalls. At each open field the selected slot is therefore equal **openly** to the operand in (3), by joining to that presentation. Iterating gives W(z) =β B_zᵈ[P_j(z)] =β P_j(z). The converse is substitution. In particular the disabled P_j are pairwise distinct by open separation, and S(θ) differs from all of them.

**Computable recognition.** Given (1), one can compute the unique index in (4) or return that there is none. Totality is claimed only with the promise. We give details of the bound since a positive search for open fixedness need not finish.

Let x = W(θ). Obtain by joining x to B_θᵐ[x] a reduction from x to a finished route of length m with old operand U, also x →* U. Every additional slot along the route is a stall. U is m-periodic. Find also

    U →* L ←* B_θ²ᵐ[U].

Use fresh ordered binder histories at U as in the [prefix bound](meeting-prefix.md#2-finite-data-and-repeated-choices), and let K₀ ≥ 1 bound the sizes of contracted binder words on the finite U arm. Set

    M = m · max { right depth of V | U →≤2K₀ V }

using individual β steps. This is computable by a finite enumeration. If (4) holds there is a display of P_j(θ) from x of depth ≤ M.

Here is the adaptation of [the one-depth allowance](protected-evaluations.md#one-depth-allowance-for-all-codes).

1. Take a shortest such display from U of depth d. Project the U arm across this display. It must open the marked call at least twice. With zero or one opening the projection can be continued to a display of depth ≤ d+1, replacing the next marked self-application by a fresh variable and restoring it after exterior completion as in [the prefix argument](meeting-prefix.md#3-proof-of-the-prefix-bound). Work in the θ argument only stutters. The other arm already supplies 2m fields whose history choices must agree through their common length. With fewer than 2m displayed choices the terminal would have to be literal at an already exposed binder. Otherwise removing 2m choices gives a shorter display from U.
2. The two contracted words contain the left and right D histories at the displayed call via the first r of r r q k. Thus the [old operand argument](splitting-heads.md#getting-an-old-operand-edge) used in that allowance gives V within 2K₀ steps retaining a depth-d display with intact right edge of D D. Stutters can change the labels inside θ but need no preparation. If the projection takes such steps the last argument remains literal. Neither the two histories nor the edge connecting the halves uses that argument.
3. Use this **same** repaired display on both paths from x via U. Join with additive labels and continue by canonical waves to a common endpoint with at least d+m history choices and the final P_j(θ). The final D D descends from the displayed one on each arm. As in the cited generation replacement, an unmarked root would leave no mark in this call. The two halves and Q_j are normal and θ contains no D D. Replacing the marked generations through a sufficiently large finite number of openings would then put a fresh neutral against a binder along the forced history path. The path is forced even after replacement, since restoring D D excludes every exit to a stall. Equivalently, use the [completed-join comparison](protected-evaluations.md#reading-the-input-of-a-call) with the last argument now allowed to stutter.
4. Project the path to the last right D binder backwards, putting one unit on the first d+m selected wrapper edges and zero elsewhere. Each additional canonical generation traces the right half through the second r. The edge at the displayed D D is intact back to V, so the intervals of sum d above it in the two copies of V agree with a shift **m**. By [noncrossing](gate-intervals.md#1-noncrossing-without-a-normal-form) none has width greater than m. Thus d ≤ M. Prepend x →* U.

For the decision run the [open root tests](protected-evaluations.md#3-root-reflection-and-the-open-decision), including the limiting tree, down through M choices starting at W(z). At each step we can find a finished open comparison and the history slot by finite proof search. On the disabled side search for the known predecessor class in the cycle. At x this is B_θᵐ⁻¹[x], then B_θᵐ⁻²[x] and so on cyclically. By §3 the search succeeds and every such choice is unique in the given presentation. Use its **early** operand from the open cut, with the other component reductions retained. It is equal openly to that payload. It has the same two promises with the cycle shifted, so the root test has its four guaranteed levels. Any positive open display must follow the history choice. The fresh alternative in the early cut cannot occur since a new open print specializes to a stall at θ. The marked early choice therefore preserves a display one shorter. This proves completeness by the bound and display lifting. A hit implies (4) by folding up the history choices with (3). No test of whether a general term without a weak head form reduces to θ was used.

## 5. What these programs cannot collapse

Call W **eligible** if W(Z) is fixed and W(θ) starts an arbitrary history (2). Suppose every installed input x is a reduct of W(Z) for some eligible W, possibly different for each input. This includes the defaults. No proof has to be supplied to the program for this implication.

**Separation.** No W(Z) for eligible W has a display to any T(v). Furthermore, fix j and assume that for each input we can choose such a witness outside the disabled class P_j(θ). Then no W(Z) for eligible W outside that disabled class has a display to P_j(Z).

To prove both assertions fix the indicated target. Let h be the minimum display depth over all installed raw prints, allowing infinity. When h is finite, [the raw minimum argument](protected-evaluations.md#minimum-over-the-raw-prints) gives an input x with a display of depth d satisfying

    N + d + 5 ≤ h.

It needs no open proof. From a minimizing raw the ten old choices are forced, since a departure gives a shorter raw display. Normalize t I Z χ t to the normal code for a cost of at most three at the terminal and decode with two parallel rounds. All N further old choices are forced by the same minimum. This gives the inequality. The normalization and round bounds there apply unchanged, including the unrestricted last operand v.

There is no display of depth d with d+20 < h from an eligible instance meeting the indicated exclusion. Follow such a display, starting at W(Z). Keep a current open spelling U(z), with U(Z) fixed and U(θ) on a history or in a stall. In the P case keep the history away from P_j(θ). This holds for all its successors along (2) since equality to that fixed point would propagate back to the beginning.

* At depth zero with four guaranteed levels, open root reflection excludes T(v) and sends a hit of P_j(Z) to an open hit of P_j(z). Specializing to θ contradicts the exclusion or the stall reading.
* With positive display depth at an open field use [the cut after substitution](protected-evaluations.md#a-short-display-would-lift-to-the-open-list). By §3 the open comparison exists, and the specialized comparison uses the same binderless spines, arities and normal generators. The fresh alternative gives a raw display of depth at most the current depth plus two, impossible. Descend to the early operand retaining the exact display with depth decreased by one. It has a fixed active instance by the field reading. At θ it gives the next history point or a fresh L₁₀, or in the stall case Lᵣ₋₁ or L₁₀.
* At depth zero with r = 1,2,3 first open the target once in its old field and then use the previous step. The depth returns to zero. A fresh L₁₀ is excluded by the first case, otherwise r decreases.
* At L₀ we have U(z) →* z χ Nⱼ I by §3 (here the subscript denotes the stall address). Prepend the head step from (λz.U(z)) Z. Normalize its operator before applying it, at cost at most three, then use one round for the application. The result is a reduct of the indicated raw's innermost term. Prepending the ten old choices gives h at most the current depth plus fourteen, a contradiction.

Every descent terminates. If h were finite, prepend W(Z) →* x for the input from the inequality. This would give the excluded short display. Thus h is infinite and the exclusion now covers **every** finite display in the assertion.

By cofinality, equality to a target would supply a display. In particular no raw reduct equals any T(v). The [completed-join argument](protected-evaluations.md#reading-the-input-of-a-call) now gives T(v) =β T(w) only if v =β w. It allows arbitrary last operands because the root D D survives on the selected route in the marked comparison and restoring marks recovers the last operands up to conversion. Thus λv.T(v) injects the whole quotient into classes outside all eligible instances. The forward requirement W(Z) →* x in the hypothesis matters. A mere equality would not let us prepend that path.

## 6. Exact count with periodicity

Install a controller for the given enumeration of R. A front address codes a closed trial W, a positive m, two finite joins for (1) and a finite time bound. Check the joins against the actual installed syntax. Replay recognition in §4 up to the bound. Approve a completed negative answer, or a positive answer whose index has entered R within the bound. Use W(Z) itself on approval and S(Z) on a failed or unfinished test. Use S(Z) on every back and N = 100+j at address j on both sides.

Here are the dependencies in order. From a numerical program index the finite normal syntax for Z, F(Z), S(Z) can be written without running the program, as in [effective installation](protected-evaluations.md#5-installation-and-count). The inputs are obtained by the spine numeral reader, the output is the guarded normal code of the finite term B_Zᴺ[x], and every application in the controller body can be guarded by t I under the two binders. Use the program recursion theorem to supply the index. For **every** address the time-bounded test terminates, whether or not recognition is correct yet. Each nondefault trial already has the two checked joins. Hence every input is actually fixed and eligible. This proves the total installation hypothesis of §2 and now justifies §3 and recognition. Unboundedly many time allowances are available for each valid trial and pair of joins.

Every class in (1) with a negative recognition answer or index in R therefore equals S(Z) by the link. Every remaining trial equals its P_j(Z) by (4). Each such index occurs by the open P_j itself. No instruction uses a witness in that disabled class by correctness of recognition, including defaults. Apply §5 separately for each omitted index to distinguish it from S(Z) and from all other omitted indices. This gives the claimed count. Each surviving representative has an open fixedness proof. Countability and the injection of §5 give the full count ℵ₀.

The closed periodic test need not be used as a universal test on **classes**. For instance an arbitrarily deep finite disabled prefix can be supplied in every fixed class by B_zᵏ[x] with x hardcoded. In contrast no T(v) class in §5 admits even a single representative with an infinite disabled history. The distinction is between a possibly different representative at each finite height and one representative for all heights. Can one allow inputs which lose the disabled field after a finite height, without letting their internally reconstructed controller also merge the intended survivor?

## 7. All literal returns can be admitted and another injection survives

The entire family T(v) missed the disabled test. Each member nevertheless reduces to **literally** B_Z[T(v)]. Compare the increasing argument in [A015](../research/approaches/A015.md#why-literal-repetition-fails) and [Growing inputs](growing-inputs.md) on a different two-field construction. Here we combine an internally reconstructed controller with markings in the actual finite syntax of the return. We now allow every fixed input x for which

    x →* B_Zᵐ[x]                       for some m ≥ 1.                   (5)

There is no bound on m or on the cost of the reduction. There is no requirement that this reduction be by a head strategy. Also allow all inputs which are forward reducts of instances in §5, in the **same** program. Then the unrestricted count is still ℵ₀ via a closed injection outside **both** sets of classes. This result does not require a program separating any of the earlier P_j. In particular it allows printing them all.

### A call which grows at each use

Use δ = λx.x x, θ = δ δ and write θⁿ u for n **nested** applications with operator θ. Define

    L = λr b.θ (r r b)                     V(b) = L L b
    D⁺ = λr q l k.q J I I I (q J C K I k (r r q l (l l k)))
    A(u) = D⁺ D⁺ R* δ u.

Use exactly the inspected normal R* ignoring k of §4. The new half is normal. We have

    V(b) →² θ V(b),             A(u) →* B_Z[A(θ u)].

Thus A(V(b)) is fixed for every closed b. Call u admissible here if it is β-equal to some V(b) for closed b, allowing local names in u with equality holding openly. Each such u has no abstraction reduct. In fact V(b) reaches θ V(b), whose outer application remains with operator θ. Also

    V(b) =β V(c)      implies     b =β c.                                (6)

To see this, all reducts of V(b) have one of the forms

    X(t) ::= M t | θ X(t),          M ::= L L | λs.θ X(s)

with t a reduct of b. Every form features t once. The grammar is closed under contraction by substitution at the displayed binder, including reduction under the binder. L itself only stutters. The data are read uniquely by stripping outer applications of θ and taking the operand at the first M. A join proves (6).

We record two facts about the new call. The first holds for **any** total program under §2, with no separation hypothesis. At a fresh free name c,

    A(θⁱ c) =β A(θʲ c)      implies      i = j.                           (7)

The second uses displays to A(u) with any admissible u as terminal. If no raw print has such a display, then

    A(V(b)) =β A(V(d))      implies      b =β d.                          (8)

Here and below the price h refers to **these** displays.

### Proof of (7) and (8)

Canonical waves with one opening per wave at the indicated call and full development of the last argument overtake finite reductions. In (7) the free c persists in every reduct by those waves. In (8) no call with an admissible last argument can equal a raw reduct, by the same waves and the no-display assumption. Thus in each case a call on the distinguished route differs from every raw reduct. At the free c this uses closed raw prints, and at the admissible inputs the family of such inputs is preserved under θ and reduction.

Use the [marked completed join](protected-evaluations.md#reading-the-input-of-a-call). We give the details for the changing argument. Write u,v for the two starting arguments. Complete the second arm by canonical waves with d selected fields, ending at A(θᵈ v′) where v →* v′. On the first arm mark the original D⁺ D⁺ and track its successor r r at every firing, also under pending binders. Replace generation g by Jₙ₋g, with n larger than d and all reached generations, where a fresh a₀ is used and

    J₀ = a₀,       Jᵢ₊₁ = λq l k.q J I I I (q J C K I k (Jᵢ q l (l l k))).

Each marked contraction becomes literal equality. The translated source reduces to

    B_Zⁿ[a₀ R* δ (θⁿ u)].

The d fields remain finished since no mark fits in normal components, at a rigid wrapper head or as an exterior redex. In particular the four-binder terminal g consumes f_Z, with six binders, unlike D⁺ consuming D⁺. Through the first d choices the route to a₀ aligns with the displayed route. A departure would equate a remaining power with a translated raw reduct. Restoring D⁺ D⁺ for a₀ makes each Jᵢ convertible to D⁺ D⁺, so this would equate an actual call with a raw reduct, excluded above.

At the final call a mark can occur at its root self-application or inside the last argument. Denote its translated last argument by w. With no root mark the last call can open n−d times and once more, giving a binder against the fresh neutral. Through these extra powers alignment is forced by a₀, which the fresh prints do not contain. With a root mark of generation g the remaining openings give

    B_Zⁿ⁻ᵍ[a₀ R* δ (θⁿ⁻ᵍ w)].

Again the routes to the fresh neutral must align and their lengths agree. So g=d, and restoring the marks in the rigid head comparison yields θⁿ u =β θⁿ v′. Application of θ cancels by confluence since θ only stutters. This gives u =β v. For (7) different powers ending at a free name differ by their literal spines. For (8) use (6).

### A literal return cannot follow a root hit

Suppose that for some m ≥ 1, e ≥ 1 and arbitrary W,x, keeping local names free,

    W →* B_Zᵉ[x],                  x →* B_Zᵐ[x].                          (9)

Then W cannot also reduce to A(u) with admissible u. This assertion uses no minimum and works even if some A(V(b)) has already merged with S.

Suppose for a contradiction that it does. By exact weak head factorization take the four-operand stop giving A(u), keeping separate reductions to D⁺, D⁺, R*, δ and u. Call the actual last operand at this stop u₀. It is admissible. The competing path to B_Zᵉ[x] must expose the first binder so can take this same prefix, still reaching its **literal** endpoint. Now replace the one operand u₀ by a fresh free c at the stop. One reduction gives A(c).

The other reduction replays, tracking copies of u₀ and skipping steps inside them. No copy can provide the operator abstraction of a redex outside it. At the endpoint each mark covers a subterm convertible to the same V(b). None can occur outside the literal x. Here is the exclusion for the exact syntax of B_Z.

* A binder, normal component or variable-headed application cannot be such a reduct, by confluence with θ V(b). A proper stage or terminal prefix with insufficiently many operands has an abstraction reduct.
* A full stage or terminal, including one containing x, retains the local field name a at every completion. Indeed in finished continuations it is present at the stage, the wrapper or the newly made child. The cofinal waves thus exclude even a reduct losing that name. This precludes equality to a **closed** V(b) with the local name held free. This also excludes a mark crossing from x to the exterior. Choose all field names fresh for u₀. In this literal case the free name test also follows directly since the surviving marks are reducts of u₀.

Consequently the open result is B_Zᵉ[x₀(c)] with x₀(c) obtained by marking disjoint subterms in the **literal** x. Comparing to A(c) unfolded e times gives

    x₀(c) =β A(θᵉ c).

Indeed at each layer the old wrapper on the call side cannot meet a newly printed value since c persists. Both old slots must agree by finishing a join. Starting now at the literal x with these marks, replay x →* B_Zᵐ[x] by the same rule. The marks again only occur inside the returned literal x. Thus by induction at every j ≥ 0 some marking xⱼ(c) satisfies

    xⱼ(c) =β A(θᵉ⁺ʲᵐ c).

The finite syntax x has only finitely many such markings. This contradicts (7). The proof permits arbitrary work inside a marked operand during each actual replay. Its contents can change by reduction. The **positions** of the marked subterms of x are all that is used.

### From a positive display to the root test

The two transport estimates of §5 still hold. In one parallel round only the first D⁺ D⁺ can open, besides work in the last operand. Complete that opening to an admissible successor if needed. In a simultaneous normalization of disjoint subterms, [the three-choice analysis](nested-cuts.md#3-the-terminal-in-a-normalization) still uses just r r in the two halves. A new marked self-application sits under the q,l,k binders. The operator r in r r must pass the left half, then the right half, and the operand r from the right half must also reach the operator by the fourth opening. If that is possible internally the same self-applications continue under the pending binders, which is incompatible with internal normalization by the fresh replacement above. Otherwise the blocked generation is at most three. Replace there as in the cited argument, complete and restore. The additional data l and l l k enter neither half of r r. On erasure the argument after j openings is convertible to θʲ u and hence is still admissible. In the early cut a residual step on a binderless spine cannot strike the terminal self-application or a prefix above it since these all have binder reducts. A step inside u preserves admissibility. Thus the raw inequality and cut used in §5 apply.

At a finite raw minimum h the minimizing input x has a display of depth d with d+N+5 ≤ h. If (5) holds, take a multiple b of m strictly greater than d. Use x →* B_Zᵇ[x] and the [nested early cut](nested-cuts.md#nesting) down to d. The literal prescription has one wrapper per field. A fresh exit at level j would give a raw depth ≤ d+3−j < h. Otherwise the exact early operand W at depth d reduces to A(u) and also to B_Zᵇ⁻ᵈ[x]. This contradicts (9). At d=0 use W=x directly.

For an eligible predecessor under §5 the same descent as for T applies. At a putative call A(u) the first activation through R* still forces the closed controller Z, impossible at one guaranteed open level. More precisely at the four-operand stop use the two traversal tests of [root reflection](protected-evaluations.md#head-tests). The q traversal and the application to k and the recursive operand have exactly the earlier demands. The extra binder l is between q and k, so damage to either required binder or its intervening body blocks before the field. No inspection of l l k inside the recursive argument is needed. The first activation reduces the intact decoded operator to λk x.B_Z[x] and ignores k. Hence a successful activation with those open demands gives a closed-controller field. At a neutral use the same operator normalization and ten-layer comparison of §5.

Both sources of a minimizing input are impossible. We get h infinite, and with it (8). The argument with infinite h also excludes a display from **any** spelling satisfying (5) and any eligible specialization, whether printed or not. If one were equal to A(V(b)), canonical waves would supply the forbidden display. Thus λb.A(V(b)) is the required injection outside both promises.

### Scope and next test

There is no circular assumption that (5) implies fixedness. Each trial must separately be fixed, which follows directly at m=1 and can always be supplied by finite joins otherwise. We can print all such trials and all the trials of (1) by bounded replay as in §6, taking R = ℕ. The class of S then covers both promises and the complement contains the injection. This is an example with the full count ℵ₀.

In a general fixedness comparison the return may be to a **reduct** of x with no literal cycle. A marking of this reduct need not come from any marking of x. In the new call the actual seeds V(b), θ V(b), θ² V(b), … are equivalent and visibly accumulate new possible positions. This is precisely why a finite number of **classes** cannot be substituted for a finite number of marked spellings in (9). Can the marks be brought back through a comparison to a reduct when a finite list of fixed classes is assumed exhaustive and the marked V(b) varies over all b?

## 8. Changing state at every return

This section tests exactly how much of (5) is needed. There is a two-step obstruction. Set x = A(V(b)) and y = A(θ V(b)). Then x →* B_Z[y] and x →² y with both steps in the last operand. Printing all such fixed inputs collapses the entire §7 injection to S. Thus a bounded change to a reduct in (5) already matters. Compare the directed bounds for the different two-field program in [Growing inputs §§3–5](growing-inputs.md#3-a-bounded-comparison-cannot-recur).

Here is a test allowing unbounded change. In any one-controller installation as in §2 give each input **either** the eligible witness of §5, **or** the following data, separately for each input. Use a finite tuple of distinct variables, possibly empty, and terms X,Hᵢ in these variables. Require

    X(z) →* B_Zᵐ[X(H(z))]    openly,              m ≥ 1,
    Hᵢ(t) =β tᵢ,           x = X(t) literally,      F(Z) x =β x,             (10)

for a closed tuple t. Each tᵢ must have a normal form or have **no abstraction reduct**. We call the latter terms zeros. The inputs themselves have no such restriction. Equation (5) is the empty tuple. Write t(n) for the literal n-fold application of H to t, so t(n) =β t componentwise. No bounds are imposed on the time to do the open calculation or on the size of these terms.

For each integer s ≥ 1 replace l l k in D⁺ by s nested applications of l l to k. Write Aₛ for the resulting call. It opens to B_Z[Aₛ(θˢ u)]. Use any closed b and the initial term Aₛ(V(b)). This is again fixed. In the following graph the number of copies per field, s, is held fixed.

* Use one vertex for each **occurrence** of a state variable in X. Write p for their number. For a vertex α using variable j and a vertex β using variable i, examine each occurrence ρ of variable j in Hᵢ. Fill all other variables including the other occurrences by the actual t, and put a fresh c at ρ. Write Kρ(c) for the result.
* Give α → β weight r if Kρ(c) =β θʳ c, retaining just 0 ≤ r ≤ msp. Multiple edges are allowed. This graph may overestimate the connections in the supplied reduction.
* A match is a simple directed cycle of length k ≥ 1 and total weight msk. For a match at b require also that every tᵢ on that cycle equals V(b) modulo β.

**Necessary condition.** If none of the given graphs has a match at b, Aₛ(V(b)) is distinct from S(Z) and every printed class. All the pairs (s,[b]) passing this exclusion are mutually distinguished. In particular absence of a match even without testing b, for a single s in every input graph, forces a closed injection outside the printed classes. At finite count **all but finitely many pairs** (s,[b]) must have a match somewhere among the inputs. A fixed finite collection of graphs supports only finitely many such pairs even when the weight tests are made with no cutoff.

### A mark can be reduced to a single occurrence

For s,b take as terminals Aₛ(u) with u =β V(b), and minimize h over raw prints as before. All the transport arguments in §7 are the same. In the normal half only the last argument of r r q l has changed. In a marked replacement the accumulated exponents are now multiplied by s. Thus for arbitrary i,j we still have

    Aₛ(θⁱ c) =β Aₛ(θʲ c)     implies     i = j.                            (11)

For infinite h the exclusion of raw equality applies on this side of any completed join. On the other side one can use a different s′,b′. A root mark at the completed call requires identical halves, forcing s=s′ by syntax, and then (8) gives b =β b′. To justify the use of marks with different halves, a mark is the entire self-application of the first half to itself. The endpoint halves, code and δ are normal. A mark can occupy only the self-application or a part of the last operand. With no mark at the self-application one obtains the binder against the fresh neutral as before. The path through the initial fields is forced by exclusion of raw equality on the **first** arm alone.

Suppose h finite. The minimizing input cannot have the eligible witness. For (10) take n with mn greater than the short display depth d of that input. Then the literal comparison is to B_Zᵐⁿ[X(t(n))]. Cut to depth d exactly as in §7. Marking the last operand at the resulting root hit yields a marking of X(t(n)) equal openly to

    Aₛ(θʲ c),                         j = s(mn−d).

The marked subterms in the literal instance are each β-equal to V(b). Indeed they are reducts of the early operand at the root hit.

It suffices to keep **one** mark. Give each marked occurrence a different fresh variable, and replay a reduction witnessing the equality to a canonical endpoint on the call side. Such an endpoint has exactly one occurrence of c in its last argument. All other slots are closed. The replay is possible since the marked sites were variables. One fresh variable supplies the occurrence. Restore the actual literal subterms at all other sites and c at this one. This leaves the endpoint unchanged. In doing this substitution one may use fresh field and local names. The marked terms came from an operand outside the comparison, with no intervening binding of its free names. In particular the marks inside the closed X(t(n)) cover closed subterms.

Iterate the open reduction (10) at the marked instance and use this single-mark argument after every return. The steps of (10) can be made with no work inside the substituted states. As in (9) disjoint marks must end inside the next X, and comparison down the m old slots adds ms to j. Each new retained mark descends from the previous one. A mark at a node of the fixed syntax X, outside the substituted states, gives just one open β-class at that position since all other inputs t(n) equal t. By (11) this is possible only finitely often. Hence eventually the mark is inside one state occurrence α, allowing the root of the inserted state.

### The exact weight

Write U(c) for that entire state occurrence after marking. The original state cannot normalize. Otherwise the mark would disappear on normalizing it, since V(b) has no abstraction reduct and its reduct cannot occur in a normal form. The same replay with c would give the identical normal form, whereas the open answer retains c in every reduct. Thus the original state is a zero by hypothesis. So is U(c), since a binder would persist on restoring the actual marked term.

In a reduction to a canonical endpoint of Aₛ(θʲ c), follow whole copies of U(c). They cannot supply an exterior abstraction. One copy must supply the occurrence of c. This copy cannot cover a field binder or call with a binder reduct. Nor can it cover a stage, wrapper or terminal containing a free local field name, since U has only c free. The only remaining subterms containing c on the indicated path are θᵠ c for q ≥ 0. Consequently

    U(c) →* θᵠ c,                    tⱼ =β V(b)

where j in the subscript denotes the state index of α. The second assertion follows by restoring a term convertible to V(b), using θ V(b) =β V(b).

For clarity write the exponent in the open answer now as e. With all the other states set to t, write Xα for X at the one chosen occurrence left free. We have

    Xα(θᵠ c) =β Aₛ(θᵉ c).

At this vertex the difference e−q is uniquely determined. For two visits increase the smaller q to the larger by substituting an appropriate power of θ on c and apply (11).

In the supplied open reduction each surviving copy of the state at α is passed whole at some occurrence ρ inside Hᵢ for the next vertex β. The selected mark is inside one such copy. Even if several copies land in the same new state, all the others are restored. Thus the new power q′ satisfies

    Kρ(θᵠ c) =β θᵠ′ c.

The right side reduces only to itself. For q > 0 mark the substituted θᵠ c on the left. It can only stutter and cannot supply a binder. A copy must supply the unique c on the right. Thus q′ ≥ q and replacing that copy by c gives Kρ(c) →* θᵠ′⁻ᵠ c. This holds directly for q = 0. We have an edge of weight q′−q before imposing the cutoff.

Continue to the first repeated vertex in this suffix, using the portion between the two visits. Its length k is at most p. The change in e is msk and the change in q must agree. All weights are nonnegative, so each is at most msp. This proves the required match. It also proves the pairwise and finite-count conclusions, since with no match h is infinite and no call in that family equals S(Z). For the latter use any back print. Finally each occurrence ρ can have at most one weight by rigidity, each graph has finitely many simple cycles, and (6) determines at most one [b] per cycle.

### A computable version of the graph

Suppose first all the states in (10) are supplied with tᵢ =β θ tᵢ. One can then compute the entire bounded graph, **without** deciding equality to V(b). Let L = msp. For each occurrence ρ, filling c by tⱼ gives Hᵢ(t) =β tᵢ. Find a reduction of this term to θᴸ⁺¹ v for some v by a join with θᴸ⁺¹ tᵢ. Mark just the indicated tⱼ. Replay with c. A marked copy cannot be a proper piece of θ, since those pieces normalize. It cannot be θ itself since θ is not fixed by θ. Thus if a mark covers a suffix after r ≤ L prefixes, the open term has reduced to θʳ c. Otherwise it has reduced to a term with at least L+1 leading θ's. This rules out every allowed weight by confluence. These are finite searches on the stated proof inputs.

The same test works for any supplied positive θ-periods. Take a multiple of the target period greater than L. A periodic source is still a zero different from θ. Normalizing states can be mixed in. By filling c, any edge gives tᵢ =β θʳ tⱼ. Between the two kinds of states this is impossible by cancellation and normalizability. Between normalizing states only r = 0 is possible. Run weak head evaluation on Kρ(c), which must terminate since filling c gives a normalizable term. Accept just the bare head c. An infinite open head run before reaching a variable or binder would persist on filling.

The restriction on the decision is substantial. Take R to be the [waiting computation](binder-return.md#a-waiting-program-with-a-specified-failure-path) returning θ if a given machine halts. R is always a zero, and its cofinal stages on a permanent wait differ from θ, which only stutters. In (10) take H(z)=R z, t=(λr u.R (r r u))(λr u.R (r r u)) b and X(z)=Q Q z with Q=λr u.B_Z[r r (R u)]. Then t →* R t. The single possible edge has weight one exactly when R c =β θ c, equivalently when R =β θ by confluence at the two zero heads. At s=1 existence of a match, even at this fixed b, is therefore halting-hard on the bare zero promise.

In particular one can install trials for **every** (10) with the supplied θ equations and no matching cycle at s=1, including those with arbitrary additional finite code in H, along with (1). Use bounded replay on all proofs and computations as in §6. With X(z) = A₂(z), H(z) = θ² z, t = V(b), the single vertex has weight two before cutoff and the input qualifies. A₁(V(b)) escapes. In the other direction X(z) = A₁(z), H(z) = θ z gives exactly the required cycle and can be printed if that check is dropped. The graph is a necessary condition for a loss of separation, not a proof that a given class merges merely because a matching graph exists.

## 9. All rates at once, including matches

The rate test admits a different call which escapes even if every rate is matched. Allow **arbitrary** closed states in (10) for the following statement.

At a finite position of a term take the term itself, or reach a head normal form λx₁…xₖ.y u₁…uᵣ and continue in one argument with the enclosing names free, finitely often. Call the term at the end the residual at that Böhm-tree position. Allow a final term without head normal form. Its **β-class**, not merely the bottom symbol at that node, is used. The class is well defined when the path exists. A join of head normal forms preserves their arities, heads and argument positions, so the paths and corresponding classes are independent of spelling.

Put Λ(v) = λa.v with a fresh. Define

    M = λr b a.r r b,                U(b) = M M b,
    D′ = λr q k.q J I I I (q J C K I k (r r q (λa.k))),
    Y(u) = D′ D′ R* u.

In D′ the combinator C supplied to q is λx y v.x v (y v) as before. The two reductions are

    U(b) →² Λ(U(b)),                 Y(u) →* B_Z[Y(Λ(u))].

Consequently U(b) accepts any number of arguments without changing class. It has no head normal form and arbitrarily many leading abstractions by reduction. Also U(b) =β U(d) implies b =β d. For precision every reduct of U(b) has the form

    Λⁿ(P b′)       with b →* b′,       P ::= M M | λv.Λᵏ(P v)    (k ≥ 1).

Use induction over the contractions including under the waiting v. After stripping all leading lambdas the final operand is unambiguous. This proves the implication by a join.

**Necessary condition on the states.** As in §8 allow each instruction either an eligible predecessor or (10). For every closed b such that **no** state in these data has a residual β-equal to U(b), Y(U(b)) lies outside S(Z). The calls for all such [b] are pairwise inequivalent. Thus a finite full count requires all but finitely many [b] to occur at these finite positions. If there is no such residual for any b, λb.Y(U(b)) injects the closed quotient into the complement of the printed classes.

This last conclusion applies in particular to **all** the states in §8 together, without any graph or rate condition. A normalizable term has normalizable residuals, and a zero has no proper Böhm-tree positions and is not U(b). One may also use any states with no infinite-order unsolvable at a finite position. This includes finite-order unsolvables that can expose binders, and states with an infinite everywhere-defined Böhm tree.

### Carrying a mark through applications

The completed-join and price arguments of §7 apply with the change of update. At a fresh c,

    Y(Λⁱ(c)) =β Y(Λʲ(c))        implies i = j.                            (12)

Indeed the same replacement now adds one Λ per generation. Equal lengths are forced by the fresh neutral in the replacement, and the argument comparison cancels Λ by confluence under unused abstractions. Put h for the minimum over raw prints to terminals Y(u) with u =β U(b), holding b fixed. For h infinite the completed-join argument as in (8) gives separation from the other calls by the last argument and the injectivity of U. In the two costs, r r again has exactly the same two sites. The extra λa.k is confined to the last argument, whose admissibility is preserved by Λ, including after the restoration in the normalization proof. Root exclusion for an eligible instance still uses just the first forced decoding of R* with the closed controller Z.

Suppose h finite. Choose the input of (10) with short display depth d as in §§7–8. For **each** n with mn > d cut against the literal B_Zᵐⁿ[X(t(n))]. At depth d we again have two reductions, one to the call and one to B_Zᵐⁿ⁻ᵈ[X(t(n))]. Take the three-operand stop for the call before pursuing the second reduction. The actual last operand at this stop is β-equal to U(b).

Mark this one operand on the second route. Ignore work inside a mark. There is now an additional case. A marked abstraction can be applied. Mark the entire result in place of that application, discarding any marks in the argument. The new mark still represents U(b), since U(b) v =β U(b) openly for arbitrary v. Substitution into a mark preserves its equality to this closed term. If a marked copy is inserted inside another mark keep just the outer one. Its replay ignores the insertion. Marks thus remain disjoint. Replay the path replacing the initial mark by Λᴺ(c) with N strictly larger than the number of steps in this finite path. Each such marked application removes one of the unused abstractions. Each final mark therefore contains Λᵖ(c) for 0 < p ≤ N in the replay. N may depend on n.

No final mark can lie in the literal field exterior. Normal components and variable-headed wrappers have head normal forms. A full stage or terminal has no abstraction reduct, and a proper prefix can expose only finitely many abstractions before reaching a stage or terminal at full arity. To see the latter, supply the remaining arguments of that same occurrence. An infinite-order unsolvable would still be one. The field binder itself exposes a body without an abstraction reduct. None is U(b). Thus all marks are inside X(t(n)). At the stop the other route with the replacement gives Y(Λᴺ(c)). Down the mn−d selected literal fields we conclude as in (9) and then retain a single mark as in §8. The result is a term obtained from X(t(n)) by replacing one subterm β-equal to U(b) by Λᵖ(c), and it is equal openly to

    Y(Λᵉ(c)),                  e = N + mn − d,            e−p ≥ mn−d.    (13)

In reducing to one mark we may restore the others by filling their separate fresh variables with U(b). Each resulting Λᵛ(U(b)) equals the original subterm with all local names free. This works even for marks created by application whose literal contents involve those names.

A mark at any one position of the fixed syntax X outside the substituted states gives an equation G(Λᵖ(c)) =β Y(Λᵉ(c)) with the **same** G for all visits, taking the other states up to β. By substituting further Λ's and using (12), e−p must be fixed at that position. This contradicts the unbounded lower bound if such positions suffice for all n. Hence at least once the selected mark is in one state. Write T(c) for the entire modified state at this occurrence. With c replaced by U(b) it represents the actual tᵢ up to β.

### An ordinary finite observation of this state

Keep just this occurrence of the entire state as a free parameter y, so (13) says

    Z₀(T(c)) =β Y(Λᵉ(c)),              c absent from Z₀(y).

An essential fact is that Z₀(y) can reduce to arbitrarily many literal B_Z fields with y still free. Indeed (10) can be iterated before filling any state variables. Give the individual occurrences in the source X separate fresh names through that reduction. No variable can be used as an abstraction. The resulting literal B_Z prefix is unchanged since it had no state variable in it. Specialize all but the indicated occurrence. We need no description of the endpoint after these fields.

Complete the equality to a display of depth l with last call Y(Λᵉ⁺ˡ(c)) by the canonical waves. Prescribe l+1 literal fields at y. Make the nested early cuts openly to depth l, then specialize y to T(c). At a fresh departure the raw would have a display retaining c, impossible for a closed raw. The cut here uses the same three-choice bound with last operand a power of Λ on c, stable under opening. For the exact early case use the marked wrapper in the projection. We obtain an early expression E(y) with a binder reduct openly and

    E(T(c)) →* D′ D′ R* (Λᵉ⁺ˡ(c)).

Use E = Z₀ at l = 0. The weak head steps of E(y) to its first binder work unchanged after specialization. Thus at the three-operand stop the **last argument** is an expression R(y), with c absent, satisfying

    R(T(c)) →* Λᵉ⁺ˡ(c).                                                  (14)

This step is the reason for cutting before asking for an observation. The whole call has no head normal form, so its Böhm tree would not exhibit c.

For clarity, (14) implies c occurs as head at a finite position in the ordinary Böhm tree of T(c). Here is one way to see the elementary substitution property being used. A term whose tree has no c head stays free of such heads on substituting terms with the same property for other names. For the particular head test, use closures consisting of a term, a finite environment of earlier closures and a stack of arguments. Follow head evaluation with fresh bound names. A closure with no head normal form cannot return a head by substitution or application, since its endless head computation never reaches a variable. Otherwise expose its head normal form, supplying actual arguments to the initial binders where available. The head is a variable other than c, and each new operand is a closure on a child with the same property. If this variable is supplied, continue with its closure, otherwise the exposed head is not c. This simulation is just head reduction with substitutions delayed. A finite successful head computation cannot require an infinite chain of variable lookups without contractions, since each such lookup without a new binder supply goes to an earlier environment. Applying the same reasoning at any selected child proves the assertion. It applies also with additional exterior names in R. Since R itself contains no c, absence in T(c) would contradict (14).

Choose a first c head on such a path. All earlier heads are unchanged by substituting U(b) for c, and at the chosen node the result is a finite abstraction over U(b) applied to finitely many terms. This is equal to U(b) even with the enclosing names free. Thus tᵢ has the asserted residual. This contradicts the missing-residual hypothesis and proves the condition.

### Limitation

One state already suffices to defeat this particular obstruction. Take X(z) = Y(z), H(z) = Λ(z), t = U(b), m = 1. The required residual is at the root. Even a single infinite tree can have arbitrarily many such residuals on different branches. The proof does not infer a finite bound on the number of states or of their positions from a finite number of fixed classes. In particular it does not justify replacing the open comparison of (10) by an arbitrary closed join.
