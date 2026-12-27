# B4 coverage | S26-2040/R2 | private handoff to C0

**Verdict: off-key coverage fails, conditional on the inherited single-list and weighted reduction lemmas in the question.** The old hidden and ordered states are admitted off K. A state that also supplies the key gives infinitely many classes in one off-key row. The key varies in spelling only. This is an ordinary proof, with narrow Lean controls. It uses no test of the other B4 obligation.

More precisely, use the actual B4 installation throughout. Write ≃ for β, [x,y]=λh.h x y, π=λx y.x, σ=λx y.y, I=λx.x, L(a)=λw.a with w fresh, S(a)=λk.k a. Define

    D = λm x.m x (L(x σ (x π x)))        C = D σ D
    k(a) = [a,J]                         c = k(C)
    R_e = λs u.F_{k(u I)}(s s (S(L^e(u I))))
    X_e(a) = R_e R_e (S(a))              e ≥ 1.

Here J is either I or π, fixed throughout each row. Inline F_d(t)=Ω d List([d,t]) P, so both occurrences of d use the state. Keep every controller, print and terminal P unchanged. For **each** tag and every positive e, X_e(C) is a closed solution at c, distinct from b(c) and from X_f(C) for f ≠ e. No approved spelling at any key equivalent to c represents X_e(C). At least one of the two c is off K, since projection of a common β-class would identify two different normal tags. Each of these rows has exactly countably many closed fixed classes by the lower bound and finite syntax. No claim that these are all representatives, that every row is infinite, or that Q001 is settled.

## 1. Calibration on the previous states

In the two constructions of hidden-state §2 and ordered-histories §3 use an arbitrary fixed d ≄ K. In this paragraph call their respective state A and their own frame L'. Both satisfy A →* L'^e(A). Write H for their doubled controller, so x=H (S(A)). Use all weights zero. The left arm takes the two supplies and removes S(A) I. The right arm only emits e frames in A. The common term is

    F_d(H (S(L'^e(A)))).

Mask the one closed occurrence L'^e(A) in U. All right weights outside it are zero. The open certificate has one state H₀(z)=H (S(z)), with exactly the same two supplies and removal giving F_d(H₀(L'^e(z))). Take E=F_d, update L'^e(z), and the reflexive key proof. The finite key exclusion cannot reject d. Thus the exhaustive B4 schedule gives an approval and both old families collapse to b(d) at each such key, for all positive speeds. This uses the approved-link calculation of heights §2, independent of weights.

This defeats the use of the ordered-histories theorem here. In its §4 control at e=1 the residual A is inside our mask. Emitting in that A on both sides gives the right-hand mark 13 entries against 3 on the left, even with the stated template annotation. With empty initial histories the same new mark has these counts, since it comes from A, not the annotated frame. Thus the all-continuations comparison at newly created P's is not imposed by B4. The old assumptions cannot all hold on this admitted installation, also by the actual collapse above.

## 2. State, fixedness and the price

D π D →* D in four head steps. D σ D →* L(D σ (D π D)) →* L(C). Two supplies in X_e(C) and removal of S(C) I in both keys and the recursive operand give F_c(X_e(L^e(C))). On the other side F_c(X_e(C)) reaches precisely this term by e emissions in the old state. This is an actual closed fixedness comparison.

Use g(a,j) for the weighted jth leading lambda on a ≃ C, starting at j=1. It is defined by a finite exposure, independent of the exposure by weighted confluence, since exposed leading lambdas persist. For any one such a with arbitrary fixed nonnegative weights, g(a,j) tends to infinity. Indeed hidden-state §1 gives this for every reduct of C after any reset. The ground update on the two D roots is (r,t) ↦ (t,2t+4) with output r+4. A reduct after p parallel rounds can continue to L^p(C) by the triangle and the one-round calculation there. For any a ≃ C first take a common reduct with C, carrying the weights from a. Thus the reset assertion suffices even for a mere β-alias.

For j ≥ 2, arbitrary additions to the root of a leave g(a,j) unchanged. They pass only to the ultimate root under internal work. The frames I t and S(t) I with arbitrary weights similarly leave g(t,j) unchanged from order two on, since removing them only prefixes the root of t. L shifts the observation up by one index.

## 3. Pending syntax and why the price can be copied

Keep the old-site choice in an exposed field, an open reduct of F_d(•) at d ≃ c. It persists under reduction. For work inside pending operators it is useful to split the two key positions temporarily. Use the open skeleton

    Ω κ₁ List([κ₂,•]) P

and its forward reducts with three fresh names. Each hole is unique and inert. The first is under Ω, the other two under the neutral pair head in the old wrapper. This is the linear wrapper argument of heights §4 with both components left open, including the Tail Tail rule. The controller and raw terms have none of the three names. An inserted expression reduces only internally at these holes.

Here are the changes needed to the pending grammar of hidden-state §2. A stack is a composition of L, I t and S(t) I. A half is R_e with any internal skeleton reduct, both keys k(u I) and continuation s s (S(L^e(u I))). A pending Q is a pair of applied halves, or

    λu. E₁[…E_r[Q' (S(A[u I]))]…]            r ≥ 1,

where Q' is closed pending, A has er copies of L, and the two keys in field i, numbered from one, are k(A_{i,j}[u I]) with e(i−1) copies of L in each stack. Use independent removable frames and skeleton reducts. J is normal. In particular **the first visible key of the first hidden field has no L frames**.

Supplying the first half gives r=1. Supplying an inner λ at Q' appends its hidden fields. Each occurrence of its variable applied to I gets S(A[u I]) I. Counts add at each copy separately. The removable frames reduce to I t and then t. All underlying u I are neutral while u is bound. Work in a skeleton or nested Q' stays there. This exhausts contractions, including work under the binders. Removing the frames and unfolding under λ shows Q ≃ R_e R_e by induction on the grammar.

A closed pending terminal is Q (S(a)) with a ≃ C. The supply revealing r fields gives keys convertible to c and a new pending state with er additional L frames. Before the supply the two stacks may differ by removable frames. After supply their contents may evolve independently. The following convention avoids any need to synchronize them.

**Reading convention.** Allow an exposed skeleton with independent closed key spellings both ≃ c. This avoids inferring a common ancestor from a common reduct. Every ordinary field qualifies, and plugging independently into the first two holes has no bearing on the old slot, list-name occurrences, or raw programs. The raw comparison only needs the second key in the selected closed pair to have the right class. Each such field is openly β-equal to F_c(•). The B4 certificate itself still has its original, stricter syntax. The wider convention is used only for the proof.

A reading selects h such exposed fields ending at a pending terminal. At order n ≥ 2 its price is

    g(a,n+eh).

Every continuation preserves the reading and price, allowing increased depth. At a supply of r fields the final stack shifts the index by er, and the other copies go to separate keys. Variable and result prefixes on the state affect roots only. A free continuation preserves depth. The operator that exposes fields has one λ with a field body, its operand S(a) has one λ with a nontrivial variable head, and neither is I. A pending terminal cannot be a field because its operator has a λ reduct whereas the field operator is a zero. It cannot be an unopened default, whose last half has a field body. Stripping the first field keeps the price at order n+e. These are precisely the terminal conditions in weighted-trials §3.

**Export to the visible key.** At the pending end of the reading, if necessary supply s, then supply u. In the first newly exposed field follow the first argument of Ω, then the first component of its pair k. Expose its (n+eh)th leading lambda. Its weight is exactly the prior price. There are zero L frames on that route, and the argument was copied via S(a) I with possible removable frames and root additions. This equality holds separately for *any* weights at the reading endpoint. It does not assert equality of two arbitrary copies found after unrelated histories. The selected lambda remains there on every continuation, since its ancestors inside the state are leading binders and its key pair and Ω spine are permanent.

## 4. Why every permissible mask preserves this particular comparison

Let T=C₀[U] be the submitted common endpoint with left and right weights. Take **any** one unweighted path from T to a reading of depth h and order n. Replay it with the two sets of weights. The right price is at most the left price. Here is the proof, which need not compare the entire state inside a mask.

For the empty mask use monotonicity. Otherwise h ≥ 1 because T already has a field. In the first path extend the reading by the export above. Its marked lambda is in the key of field h+1, reached after h selected child sites.

In the competing path follow the open certificate for **h steps inside U**, instantiating the actual mask fillings. Counting C₀ this gives h+1 fields. Right weights are at most left weights everywhere outside the innermost child. To see this, replay the open contractions with the filled terms left untouched. Regard each parameter as an opaque occurrence whose entire filling may violate comparison. Initially every other node satisfies it. A contracted binder and application in the open path are not opaque. Copies at ordinary variable uses add comparable root prefixes, possibly to still opaque roots. Erasure drops the corresponding fillings. If the result itself is opaque, the result prefix remains there. No open contraction consumes a binder supplied by a filling. Thus by induction only surviving parameter occurrences can hide a violation. All are in the last child because no parameter occurs in any certified exterior. From this point on the child has no boundary contraction, so the outside comparison persists under arbitrary further reductions, even if the child uses its fillings.

Join the two paths by the same residual rectangle for each weighting of T. The choices of redexes are unweighted, and the weighted endpoints agree **within** each replay. At the common syntax, the exported mark is outside the certificate's innermost child. If the two choices first differ at an earlier list, distinct wrappers of that same list name with closed pair arguments are disjoint. Neither can contain another free occurrence of that name. If the first h choices all agree, the next key is in the first Ω operand while the certified child is in the list. This includes the case where the certificate never follows the reading's route. No lower bound on prices inside a reset certificate print is being used.

Consequently comparison at this persistent lambda bounds the two original prices by §3. This works separately for each reading on the **same** reached term. The two applications of the argument may use different auxiliary rectangles, since the price comparison is returned to the original reading endpoint. There is no global choice of a list position.

## 5. All aliases and arbitrary continuations

Fix e and J. Take as sources all approved weighted inputs at every spelling of c and every ground default there. If any represents X_e(C), confluence with X_e(C) and §3 give a reading from some source. Minimize the price over all such source readings at all n ≥ 2, with no bound on depth or cost. Let μ be the minimum.

Weighted-trials §3 excludes ground defaults and ground raw prints at μ. For this application the proof needs only the conditions in §3 above, free delivery with strict node inflation, and the inherited raw-origin property. Briefly, induct on reading depth, treating the default first. It must open and its selected site leads to a default or a raw case at lower depth. At a raw matching pair, project against free delivery. Free work preserves depth and price, and the pair key determines the class. A filler is impossible. A back gives the default case. In the front a first departure from the delivered old sites gives a raw case at smaller depth. Following them all leads to the delivered input, which has at least one extra unit at every node over its assigned weights. The same reading from the assigned input would then cost less than μ. Unfinished templates use the zero raw lower bound of weighted-trials §3. None of these steps uses unmasked dominance in an approval.

Thus a minimizing source is an approved (x,w). Take any μ-reading from this x. Join it over the submitted left arm x →* T by weighted confluence. At the continuation from T the left price is μ. Section 4 bounds the right price by μ. On the actual right path from F_d(x) the selected first site must be its old one, since a different site is a charged raw print. Restrict the right path there, starting from the same weighted x. This strips one field, giving a reading at order n+e with price ≤ μ, hence μ. Iteration gives unbounded orders.

Two μ-readings on one weighted reduct of x agree on every selected site and stop together. Otherwise minimize the number of common sites before the first difference over all such pairs. Pending versus field is impossible. Distinct wrappers are disjoint and persist. Join **this single reduct** over the left arm. Both readings continue at μ. Apply §4 separately to their prices at that same endpoint. Both must use the single prescribed first site on the right, and restriction gives a pair on a single reduct of x with an earlier difference, impossible.

Fix one reading of depth h with its actual weighted state a. Join it from x to each of the readings of unbounded orders m. At a common depth k the two continued readings end at the identical weighted state. Applying the price preservation formula to the first path at order **m**, not just its original minimizing order, yields g(a,m+eh)=μ for arbitrarily large m. This contradicts §2. Thus no approved representative and no default at any equivalent key represents X_e(C).

## 6. Counting classes and adverse check

Suppose X_e(C) and X_f(C) have a common reduct. Their chosen sites must agree. At a first difference one old closed pair would be a raw print on the other path. Its matching second component would be β-equal to b(c) by delivery and the approved link. The chosen child still represents its own X by §3 and fixedness, contradicting §5.

At the common pending operator the old unique-u argument needs repair. Under the first half when the operator is a pair of halves, use r=1. Otherwise inspect the λu body with r hidden fields. There are **2r+1** occurrences bound by u, two in each field's keys and one in the last state. This count fixes r on both sides. The last occurrence in left-to-right order is in the final state. In each list it lies in the uniquely determined wrapper containing it, then in the second component of its pair. The first key precedes the list and the second precedes the recursive child. The rest of the skeleton has no such u. After r fields take the last S argument and count the vacuous L binders on the path to u I. I t and S(t) I are removable applications, with the binder of S nonvacuous. The count is er and fr, so e=f.

The strongest adverse case is a mask at an unrelated alias whose certificate diverts through a reset print while the price is read only after a pending operator has merged several fields. Section 4 handles the diversion by disjointness. Section 3 uses the **first** of the merged keys so it still copies the unshifted price. Only the original submitted right arm, not the certificate exterior, is used to exclude a cheap print.

## Evidence, limits and release

One calibration on both previous families and one changed mechanism. No other variant or census. The exact failed implication is that every closed fixed input at d ≄ K must be β-equal to b(d). The proof is conditional on the supplied mathematical B4 program and the inherited single-list, raw delivery and weighted residual results. It does not certify their literal implementation. No verdict on grid, suffix, or separation at K. First remaining formal gap is the decorated pending grammar and its weighted export on actual residuals. The next independent falsifier is to try to break the first-key price identity by reducing inside a multiply supplied pending λ before its outer argument arrives. Do not infer the result from the Lean control alone.

The private control uses FrontierResearch.Projection. FrontierResearch.MaskCoverage.actual proves speed-one fixedness for any closed binary row abstraction H and any closed J, with the application of H under the binders. Specialization to the inlined F uses ordinary β contraction under those binders. The price proof uses the inlined syntax. off proves the disjunction for arbitrary K using project and rigidity. outside proves the common-endpoint address inequality for any two routes of lengths h and h+1 with 0 for key and positive labels for disjoint child sites. The interpretation of these labels in the actual lists is ordinary reasoning. The axiom sets are propext and Quot.sound for actual, also Classical.choice for off and outside. No placeholders. Initial name probes had unknown identifiers. The first opening proof required a shift rewrite and is recorded in shift-failure.log. The corrected file passed warnings as errors.

Base 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Python 3.12.5, Lean v4.33.1 toolchain, Git 2.50.1. No random seed. Run from $REPO.

    D=swarm/C0/mask-coverage
    export TMPDIR="$D"
    git rev-parse HEAD origin/main HEAD:formal
    git status --porcelain -- formal
    shasum -a 256 "$D/../open-mask/rule.md" notes/resolution/{weighted-trials,ordered-histories,hidden-state,heights,padded-minimum}.md reviews/{ordered-histories,heights}.md
    python3.12 -B "$D/../../lean-slot.py" < "$D/control.lean"
    shasum -a 256 "$D"/{checkpoint.md,control.lean,lean.log,report.md}

All eight supplied SHA-256 inputs matched. See hashes.txt for the input and evidence hashes. The slot used LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin. No build, formal source edits, repository changes or public actions. All mask-coverage paths released to C0, nothing retained.
