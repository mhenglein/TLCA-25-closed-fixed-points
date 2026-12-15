# What one fixed representative forces under arbitrary feedback

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721132853) · [Pair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721177845) · [View](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721281469) · [Open fields](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721357684) · [Nested cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721480197) · [Times](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7721508630) · [Review](../reviews/paired-feedback.md)

Can a single closed H have just the two common fixed classes of [the reversed equations](reversed-orbits.md#4-packing-the-parameter)? For suitable parameters **every** H fixing both has a closed injection of all β-classes into its fixed classes. No assumption on H preserving the pair structure is needed. There is a more general sufficient condition on **one** representative. Independently, §5 strengthens the earlier observation and time tests. A failure supplies a closed injection, including when the two points have no normal form. These are ordinary arguments in pure λβ, allowing nonnormal terms throughout.

## 1. The test

Use a finite [head view](../research/claims/C004.md) C. It is built from holes, binders and variable heads with a list of arguments that are again views. All displayed head variables are bound in C. Index the holes separately even when they have the same filling. Write sᵢ for the list of enclosing variables at hole i. A filling is an ordinary term with free variables among sᵢ. Its indicated variables are bound on insertion. The resulting closed terms keep the displayed skeleton under reduction. Therefore they agree modulo β exactly when all corresponding fillings agree as open terms, by confluence. No η-law is used.

Suppose H fixes Q = C[X]. First require all Xᵢ to have no weak head normal form, meaning no reduct is an abstraction or has a variable head. This property persists after arbitrary substitutions, by the infinite deterministic weak head computation and [exact factorization](../formal/FrontierResearch/WeakHead.lean#L284).

Apply the following test in **each** Xᵢ. Below every reduct require a further reduct Tᵢ with this property.

* Consider each position in Tᵢ whose subterm is β-equal to **any substitution instance** Xⱼ[a/sⱼ] of any field. The arguments may use local binders at that position. On the path from the root to the position, at each application the operator has no abstraction reduct, even after arbitrary substitution for sᵢ. This requirement includes a step to the operator itself. Local binders along the path stay fresh. The path to the root is empty.

For closed Xᵢ there are no instance parameters or free outer variables to substitute in this test. For open Xᵢ it suffices, for example, if all the indicated operators have no weak head normal form.

**Dichotomy.** If the test holds, either Hᵐ z = Q at a free z for some positive m, or **a closed term injects all closed β-classes into the fixed classes of H**. In the former case there is just one periodic class. Here powers denote iteration and equality denotes β. No effective test of absence of a head form is presumed.

**Extra fields.** One may designate only some fields for the test. Call them active. All other fields are auxiliary. Require each auxiliary filling to be unsolvable (no head normal form, possibly some leading lambdas), and each visible node of C to have a head normal form in Q. For instance, each displayed lambda block may end in a displayed variable head. Test Tᵢ only at active rows, with j ranging over active rows. Also require that **no** subterm of Tᵢ be β-equal to an instance of an auxiliary filling applied to zero or more arbitrary arguments. These requirements are simultaneous at the same Tᵢ.

Then either there is a closed injection of all closed β-classes into the actual fixed classes of H, or every fixed point displaying C has the original active fields. In the latter case §2 gives exact remaining equations on the auxiliary fields. Under finite fixed count every solution displays C, by [A106](visible-recursion.md#1-two-tests-for-infinity). This version puts no restriction on the auxiliary fields of a competing solution.

## 2. Projecting the equations

Choose a common reduct of H Q and Q and advance its active fields to the indicated Tᵢ. Keep this particular reduction from H Q. Initially mark each filling of Q by a formal call callⱼ(sⱼ). More generally we can leave any subset of the active inputs unmarked at their original values. The marked expression is written with calls callⱼ(a) and, for auxiliary calls, an extra list b of applied arguments. The expressions in the lists can contain further calls.

A reading of a call at fillings Z is Zⱼ with its parameters replaced simultaneously by the readings of a, applied afterwards to the readings of b. Keep ordinary syntax outside the outermost calls. In the original reading **each outermost call reduces to the actual subterm there**. In every reading the initial expression reduces to the current reading. To see this, follow the chosen reduction.

* Ignore steps inside a call. They extend the original witness. An exterior step in ordinary syntax is performed literally, including substitution into call arguments. The original witnesses still work by stability under substitution and reduction of substituted arguments. Use fresh bound names throughout.
* If the operator of an exterior redex is a whole call, only an auxiliary call can supply the abstraction. Absorb the operand into its applied list, marking the entire result. Its original reading can perform the required contraction. The expression in any other reading is unchanged.

Solvability cannot be obtained from an unsolvable by substitution or application. For substitution use the infinite head computation under binders. For application either no leading lambda is possible or consuming one leaves a substituted unsolvable body. Thus no call covers a visible node at the endpoint. In the version without auxiliary calls even naked displayed binders are safe since active calls cannot expose one.

This gives an ordinary skeleton C with row expressions Bᵢ. On all allowed inputs H(C[Z]) reduces to C[B(Z)]. Each outermost call in an active Bᵢ is active, by the exclusion on Tᵢ. Its path meets the test since the original reading of the call reduces to that actual subterm. In particular those paths persist under reductions of the original reading.

If an active row still marked at input has **no** call at output, its output is already Xᵢ modulo β, uniformly in the marked inputs. Freeze that input at Xᵢ and replay from the beginning with the smaller set of markings. Earlier uniform conclusions persist on restriction. Simply deleting calls inside an old annotation could miss dependence through the parameters of the newly frozen field.

After finitely many deletions either every active field is frozen or every remaining active output contains at least one outermost active call. In the first case, starting on any filling of C, successive iterations fix the fields in deletion order, in at most the number of deletions. With those fields fixed the remaining equations are precisely Zᵣ = Bᵣ(Z) at the auxiliary indices r in the last replay. Both implications follow by cancellation of C and the uniform conclusions. If there were no extra fields this proves constancy on C.

For the dichotomy assume no such injection. By §5, applied to the fixed point Q and the identity observer, Hᵏ Ω displays C at some positive k, where Ω = (λx.x x)(λx.x x). The same holds at a free z in place of Ω. Internal steps in Ω repeat it, it can supply neither an exterior redex nor a displayed constructor, and copies can be replaced by z. The deletion argument works equally with this extra variable in the fillings. If all fields freeze, a positive iterate is openly constant. A periodic point then equals Q by taking a sufficiently large multiple of its period. The other outcome gives the injection by §3.

## 3. Tying the rows, even with nested calls

Suppose some active rows remain. Take the last replay and renumber all unfrozen rows (including auxiliary ones) from 1 to n. Set

    cᵢ = λb₁…bₙ.bᵢ
    V = λv k.k D₁(v) … Dₙ(v)
    Dᵢ(v) = λsᵢ p.Bᵢ*.

Here λsᵢ denotes the whole parameter block, possibly empty. In Bᵢ* translate each callⱼ(a) with applied list b to

    v v cⱼ a* p b*,

recursively translating the argument lists. The new variables are fresh. For a closed label t write

    Yᵢ(t,u) = V V cᵢ u (λw.t)

with u any tuple of the required length. Call the translated body after supplying V,u,λw.t the exposed body. Head steps take Yᵢ to it. The calls are exactly the Yⱼ at the translated arguments, followed by any applied list. Therefore inserting Yᵢ(t,sᵢ) into the unfrozen positions and the original fillings elsewhere gives an actual fixed point of H. The parameters are **before** the tag, even under binders.

**Weak heads.** For every remaining active row and all open u the call Yᵢ(t,u) has no weak head normal form. Otherwise minimize the length of a successful deterministic weak head computation over those rows and tuples. It must first unfold the call. The original reading of Bᵢ with u substituted reduces to Tᵢ with that substitution, so has no weak head normal form. Compare the two calculations treating outermost calls as holes. Until one such hole is demanded at the head, exterior steps, including substitutions into a hole, are identical. A success without demand would give success in the original reading. At first demand the exposed reading has a Yⱼ at some possibly changed arguments with a possible pending spine. It must reach a weak head form even in isolation, in strictly fewer steps. The closed V and tag are unchanged by substitution. This contradicts minimality.

In particular every operator along the specified paths in the exposed body still has no abstraction reduct. For the original reading with the same u this follows from the property at Tᵢ and confluence. For the exposed reading, a head calculation to a binder would either work unchanged on the original reading or demand one of the calls just excluded. All local variables can stay free in this argument. Thus no step in an arbitrary further reduction contracts an application on such a path. This is where the test on **instances** is used.

**Exact endpoints.** Fix two inequivalent closed labels. Minimize the size of a common reduct of the two Yᵢ at the same remaining active row over all such rows and all pairs of open parameter tuples, if possible. At each unfolding the tag stays last until the final head contraction. If Bᵢ is just one outermost call we pass to its row, with changed arguments and the same tag. This succession of rows depends only on the starting row. It may continue forever.

By [weak head factorization](../research/claims/C019.md#evidence-for-the-reduction-order), a reduct reached before finishing these unfoldings has a reduct of the tag as operand and an operator still capable of exposing a binder. Indeed at a pending stop the head steps on the operator alone reach the final tag binder, and a restricted suffix preserves this possibility by confluence. An infinite chain of single calls gives only such stops. Otherwise the first body with a proper outermost call is an application, since its original reading has no weak head form. Its root operator cannot expose a binder. A stop after entering this body gives a reduct of the body itself with that same property.

Hence two pending stops equate the labels by cancellation of their tag binders, and a pending and an exposed stop cannot match. If both expose the first proper body, follow the same proper outermost call on both sides. All applications along its path persist and binders cancel. There is a strictly smaller common reduct of the two child calls, allowing the enclosing local variables as free parameters and renaming them consistently. This contradicts minimality.

We have proved separation for **every** remaining active row. Inserting the literal expressions into C gives a closed term in the label after abstracting it. It preserves β by congruence and reflects it by cancellation. Any computable β-invariant classifier total on the fixed inputs is constant on this injection by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). It need not identify the original fixed point with any member of the injection.

## 4. Two specified common solutions

Take I = λx.x and the two closed zeros U₀,U₁ of [A151 §5](regular-separation.md#5-the-proposed-general-separator-is-false) with junk I. Write

    E = λe y.Ω (e e y)       X(a) = E E a       Xᵢ = X(Uᵢ)
    ⟨a,b⟩ = λt.t a b.

Then X(a) = Ω (X(a)). It is a zero and [injective in a](stream-labels.md#4-when-the-same-binder-supplies-both-operators), by peeling exposed Ω layers in a common reduct until two pending arguments agree. In particular X₀ and X₁ differ. For any common k there is no separation of ⟨Xᵢ,k⟩ by disjoint forward-closed regular languages even at any common closed observer, by composing that observer with λa.⟨X(a),k⟩ and using A151.

Suppose k₀ is a closed unsolvable such that no application to any finite list of closed arguments, including the empty list, equals X₀ or U₀. Then **every** closed H fixing

    ⟨X₀,k₀⟩       and       ⟨x,k′⟩   with x ≠ X₀

admits the injection of §3. Here x,k′ are arbitrary closed terms. To see this, take the first field active and the second auxiliary in the first point. Cofinal reducts of X₀ have form

    Ωᵐ (E E (D D I P(n,0))),

where Ωᵐ denotes m iterations and D,P are the normal program and packets of A151 §5. Indeed develop E E, consume its argument and repeat, completing the digit as in A151. Only the E E at the end and the digit need work since Ω steps repeat. Equivalently any reduct of X₀ can finish its pending E E steps leaving some reduct of U₀, by induction on the displayed Ω layers.

The only subterms convertible to X₀ are whole suffixes of the Ω iterations. At the packet stage U₀ has an operator reaching a binder throughout its reductions, whereas X₀ has an exposed Ω head after unfolding. Ω itself cannot equal X₀ either. Except for one open body, all other candidates are solvable or can expose a binder. The open unsolvable subterms inside E other than Ω are λy.Ω (e e y) and its body. That body has a variable head in its operand and cannot equal X₀. The paths to whole suffixes meet the test.

Every unsolvable subterm can be closed by substitution and supplied further arguments to give X₀ or U₀. For Ω supply X₀. For E or E E complete the call on U₀. Inside E take e = I and y = X₀, supplying y if still bound. For D D or D D I complete the stage. Whole suffixes and the full stage already qualify. Normal packets and normal D add no cases. Consequently a mark from k₀ cannot occur, since a closing substitution would violate its hypothesis. The second given point rules out freezing, proving the assertion.

In fact **all X(a)** occur as first coordinates. In the first replay there must be an active mark, which occupies a whole suffix. All the Ω's above it are unmarked. Restrict the input first component to an arbitrary closed z independent of t, and write the second as Y t for arbitrary Y. The result is

    H (λt.t z (Y t)) = λt.t (Ωᵐ z) B(t,z,Y)

for the number m above that mark. Taking z = X(a), solve Y = λt.B(t,z,Y) by an ordinary fixed-point combinator uniformly in a. This gives an alternative injection for the pair.

**The required auxiliary.** Every literal L_I(b) of [the gated list program](reversed-orbits.md#3-a-row-with-controlled-exceptions) qualifies, regardless of the data. It is an unsolvable abstraction. With one argument, start after consuming that binder. At each stop of the repeated ten head steps the last operand is a tail, and the operator can reach a binder. A tail has no normal form. The initial G at its index expands to an application whose operator is an endlessly computing stage, and a nonempty tail already has such a stage as operator. This remains true with the actual argument substituted for the observation variable. By exact factorization the last operand therefore cannot join the normal last argument of Ω or the normalizable last argument in every reduct of U₀. The operator excludes agreement with an exposed X₀. The one-argument result is itself a zero. With further arguments the operator is a zero, excluding Ω and U₀. Agreement with exposed X₀ would require that operator to equal Ω, already excluded.

Finally take P the c.e. union of the two β-classes of X₀,X₁ in [the reversed equations](reversed-orbits.md#4-packing-the-parameter). Their common periodic classes are exactly ⟨Xᵢ,L_I(Ω)⟩. Both are fixed by both maps. The argument just given excludes **every single closed operator** with precisely these two classes, including those that use both fields arbitrarily. It does not transfer to an arbitrary encoding of that intersection.

## 5. An injection from a failed observation or time test

Here H is **any** closed operator. If some finite view at a fixed point Q in a closed context never appears on Hᵏ Ω in that context, there is a closed injection of all β-classes into the fixed classes. This includes different finite views at two fixed points. Indeed an observation at Hᵏ Ω lifts to a free input, hence to every fixed point. We also give a quantitative extension.

**Seeds.** Take a normal decoder P and normal program N as in [C003](../research/claims/C003.md), with the forward reduction P u N →* H u. Use [C012](../research/claims/C012.md) on arbitrary closed labels.

    V(t) = λv p y.y (v v t P N)       R(a,b) = V(a) V(b)
    S(t) = R(t,t) t P N.

One step takes R(a,b) to λp y.y (R(b,b) a P N). Thus R(a,b) = λp y.y (S(b)), since the argument a is discarded, and S(t) = H(S(t)). The candidate injection is λt.S(t).

Measure time as the least number of parallel rounds to display a view, allowing infinity. A round contracts a selection of existing redexes, inside first. A conversion changes times by at most an additive constant in either direction, uniformly in context, by parallel diamond.

Changing the labels in R(a,b) arbitrarily preserves **exact** times in every context, even when the labels contain redexes. First show eventual observations are the same at all S(t). On any finite reduction track the initial seed R. A contraction of its halves marks the next seed at generation one higher, reductions inside labels are idle, and exterior steps just move, copy or erase closed marks. At generation d read each seed as

    λp y.y (H^(n−1−d) u)

for n larger than every generation in the path. This respects all steps up to β, by decoding. The initial reading of S(t) is Hⁿ u modulo β. No seed can cover a displayed binder or variable spine. Thus every eventual view at D[S(t)] in any context D holds at D[Hⁿ u] for all sufficiently large n and any closed u. Take u = S(t′) and exchange labels. The equation for R now gives eventual invariance there too. To recover **exact time**, vary one label at a time. Whenever the view occurs it occurs also with Ω at that label, so [rigidity at depth zero](visible-recursion.md#5-recovering-exact-times-at-a-finite-depth) applies. For S(t) apply rigidity to the repeated parameter t in D[S(t)] directly, including its occurrence outside R.

Consequently every view at D[S(t)] in p rounds holds at D[Hᵏ u] in at most p rounds for k ≥ p+1. Replace the label by I at equal time and apply the [finite approximation](visible-recursion.md#2-a-collision-with-a-controlled-finite-approximation) with its normal halves. For exact costs this uses literal unfoldings above a terminal seed followed by parallel diamond. The β-reading alone would give only eventual observation.

**Nesting.** Suppose S(a) = S(b) with a ≠ b. Take finite paths to a common reduct. Track the seeds as above through their respective histories. At the endpoint marks in one history are disjoint. Marks of different colors cannot coincide, since the labels would join. One can lie inside another **only inside a label**. P,N are normal and the remaining applications in the body of a half outside labels and programs have variable head.

Choose n larger than all generations on both paths. Cutting **all** seeds of the first history at the endpoint by the displayed reading with u = x gives Hⁿ x modulo β. Likewise for the other history. Form M(x,y) instead by cutting only **outermost** marks in the union, with the variable of the corresponding color. Use S = S(a). On M(x,S), the cuts of the second color can be restored to their literal endpoint seeds by β, since their half labels are reducts of b and S(b) = S. After this restoration the difference from the full first cut consists solely of changes inside labels of those restored seeds. The time argument makes those changes free in every context. Exchange colors for the other direction.

Consequently M(x,S) and M(S,x) each agree with Hⁿ x on all eventual observations and times up to an additive constant in either direction. The constant can be taken uniform in closed x since the conversions restore fixed closed seeds or specialize fixed open conversions. This does **not** assert β-equality on these two axes.

**Transfer.** Suppose D[Q] shows a view, with Q fixed. Then D[M(Q,S)] and D[M(S,Q)] show it. By finite approximation replace S in both by Hᵏ Ω for the same sufficiently large k. Apply [two-variable projection](visible-recursion.md#4-moving-the-estimate-to-an-arbitrary-point) to D[M(Hᵏ x,Hᵏ y)] at (Q,Ω) and (Ω,Q), using Hᵏ Q = Q. The view holds openly. Fill (Ω,S) to get it at D[H^(n+k) Ω] by the first axis. This proves the missing-view assertion by contraposition.

**Times and depth.** More generally, suppose there is no closed injection into the fixed classes. Then the depth and time conclusions of [A106](visible-recursion.md#1-two-tests-for-infinity) and the [fastest-point theorem](fastest-point.md#1-a-necessary-condition-on-the-whole-list) still hold. Here are details of the dependency on the two axes.

Let D₁ be the intersection of all images of powers of H on closed classes, D₂ the intersection of all Hⁱ(D₁). For Z in D₂ take Q in D₁ with Hⁿ Q = Z. With p the time at D[Z], the two mixed terms above have times at most p+c, for c independent of D and view. For each k ≥ p+c+1 replace S by Hᵏ Ω and write Q = Hᵏ W. Projection at (W,Ω) and (Ω,W) gives the view at D[M(Hᵏ Ω,Hᵏ Ω)]. Apply the [rectangle theorem](fastest-point.md#3-changing-representatives-in-an-image) to Q and S in the image of Hᵏ. The time at D[M(S,S)] is at most p+c. By the first axis and Hⁿ S = S this gives a time at D[S] of at most p plus a constant uniform in D and view. Thus **every S(t)** is fast against every Z in D₂. A single collision suffices for this conclusion, even if another family is injective.

At slope one, finite approximation now gives the following for every Z in D₂. There is a constant b such that

    time at D[Z] ≤ p and p+b ≤ h k   imply   time at D[Hᵏ u] ≤ p+b

for all contexts D, views, k and closed u, with h = 1. To double h apply the same result to G z = ⟨π₂ z,H(π₁ z)⟩. It has no closed injection into its fixed classes either, since these are exactly diagonal pairs on H-fixed points and first projection would give the forbidden injection. The diagonal embedding takes D₂ for H into D₂ for G by G²⟨x,x⟩ = ⟨H x,H x⟩, using larger even exponents for odd requirements, first for D₁ and then D₂. Use the context D[π₁(−)], the input ⟨u,u⟩ and exponent 2k. The starting projection costs a bounded number of rounds and the finite output reduces forward to D[Hᵏ u]. Increase b by the projection cost. This proves the implication at every positive integer h by induction up the pair lifts. The [periodic ratio estimate](visible-recursion.md#5-recovering-exact-times-at-a-finite-depth) uses just this depth bound and rigidity, so it follows unchanged.

Thus a failure of these conclusions supplies a closed injection by the explicit label family at some finite pair lift and successive projections. This is an existence assertion about the choice of lift. It does not decide whether arbitrary labels collide.

## 6. Boundary

**Comparison with earlier results.** For the pair, infinitude alone also follows by [A137](finite-sections.md#1-what-would-a-closed-representative-require) at the first projection. For example the cofinal stages of X₀ cannot contain a reduct of J J Ω with J = λh p.h h p. Such a reduct has a binder-reaching operator and final operand Ω, impossible in those stages. More generally, in the version with all fields active, arbitrary persistent closed payloads would defeat the test whenever there is a field. Take the payload J J Q. Any reduct retains a reduct of Q as final operand below an application with a binder-reaching operator. In the displayed view a surviving copy cannot cover any visible node. It therefore supplies a forbidden instance inside some Tᵢ. Thus under finite count A137 already forces some iterate constant on closed inputs. On the particular input J J Q any surviving mark would again give the forbidden instance, so inert replay even gives open constancy. With no holes the argument uses impossibility of the mark in normal Q. The stronger results here are the **closed injection** in the other case, including the missing-view case, and control of coordinates under arbitrary coupling to extra fields.

The cofinality test really can fail. Put J = λh p.h h p and U = J J I. Put W = J J U. In each deterministic head cycle the argument of W is U, with a binder reachable at the operator. This shows why testing just a selected outer spine for exposed binders would miss a dependency from W to U. At any reduct of W the last operand is a reduct of U and the operator still reaches a binder, by exact factorization. The two leaves together fail §1. This observation does not give a finite example.

The unrestricted [count question](../research/problem.md) is open. Even within finite views the proof leaves calls that survive under applications whose operators can reach binders. Can an actual finite exhaustion force the deletion of such a call, or replace it by a dependency at a rigid position?
