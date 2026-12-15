# When a finite fixed set must forget arguments

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741883413) · [Change of variables](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741916616) · [Templates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741974413) · [Injection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7742172258) · [Prior work](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7742239236) · [Review](../reviews/erasing-arguments.md)

Fix a closed untyped λ-term F. All equalities are by β only. A **zero** has no abstraction reduct. Arguments and solutions may diverge.

**Example of the result.** Suppose one fixed point has form λk.k U (λx.x V W) where U,V,W are closed zeros. Either some positive power Fⁿ z already has that form with the three fields depending only on the free input z, or a closed term injects the entire closed β-quotient into the fixed points. In the first case the count is exactly that of three simultaneous equations. In the finite case every solution tuple of those equations consists of zeros.

This works for branching patterns of arbitrary finite size. There is also a version with local arguments. [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ac2b4c98cfff9db0a9ce2421c83d6ab0f1bee0b6/notes/route-c-composition.md) already gives the finite versus infinite test for a single leading prefix with any selected sublist. Its method of passing arguments is used below. We extend the test to simultaneous rows and branching patterns and prove the **closed injection** in the failure case. In particular one pair then defeats every partial computable β-invariant classifier total on the fixed promise, by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). These are ordinary arguments. The [original problem](../research/problem.md) stays open.

## 1. The test

Take a finite tree built from binders, variables applied to specified lists of subtrees, and holes. Every head variable is bound above it. Every hole has its own index i = 1,…,m. Allow a hole at the root or an empty list of arguments. Take m positive. A term **displays** this tree if it has a reduct with those constructors and heads, up to bound renaming. These features persist under reduction. For hole i record the ordered list of enclosing names. Select any sublist wᵢ, calling the omitted names xᵢ. Use different binder names throughout.

* D(Y) inserts Yᵢ applied to **all** enclosing names in order at i.
* T(a) inserts aᵢ applied just to wᵢ there.

Parameters do not contain local names free. An empty application leaves its operator unchanged. Use **long** entries Yᵢ and aᵢ, meaning terms reaching at least as many leading abstractions as the respective argument count. This places no requirement at arity zero. Both presentations are injective on their respective long tuples. In a common reduct compare the indicated positions, then abstract over the arguments in order. Applying to fresh variables and abstracting recovers a long term by β. Every display has a long D presentation by abstracting the hole bodies. It has a long T presentation exactly when the bodies can omit the indicated xᵢ. In the example above all wᵢ are empty.

Assume **openly**, with the aᵢ distinct fresh variables,

    F(T(a)) = T(G(a)).                                                   (1)

The right sides Gᵢ use just a free. Give each its output lambdas by abstracting Gᵢ(a) wᵢ over wᵢ if necessary. This preserves (1) by β. Use this adjusted G throughout. Replacing it by an unadjusted map in a count is unsafe. For T(a) = λx.a x and F constant at λx.Ω x, where Ω = (λd.d d)(λd.d d), a map G constant at Ω satisfies (1) but its unique fixed value is not long.

**Test.** Is Fⁿ z = T(A(z)) for some n > 0 at one fresh z? Equivalently seek a reduct displaying the tree with every indicated omission. Confluence proves equivalence since the displayed shape and omissions persist.

1. On success T gives a bijection between the complete backward histories of G and F, respecting the actions. In particular the entire fixed and periodic counts agree with periods preserved. A history for F is a sequence Y₀,Y₁,… with F Yⱼ₊₁ = Yⱼ. Each entry belongs to the image of Fⁿ, so has a unique long presentation. Use (1) and injectivity at each step. Every G history is long since each entry is an output.
2. On failure there is a closed injection of all closed β-classes into the fixed classes of F. Thus the count is exactly countably infinite.

Success can also occur for infinite counts. The test is a search for finite evidence, with no claimed bound. For **one-hit** conditions giving (1) and a counterexample see §6. We first prove the injection.

## 2. Guarding a variable gives a closed injection

Let H(p,x) be open just in p,x, with every x in the operand of some application p U. Suppose H(I,x) has no x-free reduct, I = λv.v. Then there is a closed zero W such that

    t ↦ λx.H(W t,x)

is injective on closed classes. Other freely varying names can be held as extra abstracted variables. There is no requirement on extra occurrences of p.

Here is a protected equation, following the [one-equation method](../paper/composition.tex#L199). H(Ω,x) also retains x, since one can replay any erasure outside intact Ω copies at I. Choose W so even the least λ-theory with the extra equation

    W = λt r.I                                                           (2)

cannot identify H(Ω,x) with an x-free expression. Wait for such a finite equational proof, returning λt r.I on success. Success would make (2) a β-equality, contradicting retention by confluence. We need a particular implementation on failure.

Use Church numerals and

    D₀ = λd c n.c I c n d,                    Wₙ = D₀ D₀ C n̄.

Choose C closed normal with C I computing the following program. Given c,n,d, check for the proof up to stage n. Return λt r.I if found, else d d c applied to the next numeral. Here is how to supply the actual syntax W = W₀ to the test. From an index e for a numerical predicate, effectively write the program using a universal evaluator on e,n, then turn it into a normal Cₑ by inserting an auxiliary head variable before each application and abstracting that variable. Applying to I recovers the program. By the ordinary recursion theorem take e computing the bounded test with W₀ constructed from this Cₑ. The code construction never has to run e. This is the [wait on syntax](equivariant-numberings.md#1-setting) with a specified reduction path. The predicate is total for this index.

On failure at n, with fresh c,d, the required result of C I c n̄ d is normal. Confluence gives an actual path to it. Substitute C,D₀ to obtain Wₙ →* Wₙ₊₁, without firing the next D₀ D₀. Success at a first stage would likewise give the indicated answer. Thus every stage fails. Only D₀ D₀ is a redex at a stage, and the transition begins by contracting it. These stages are cofinal by the [full development argument](guarded-arguments.md#2-a-general-erasure-lemma). W is therefore a zero. No proper subterm of a stage is a closed zero. In particular both proper application prefixes reach binders and all other proper pieces are normal.

Suppose H(W t,x) and H(W u,x) join for inequivalent closed t,u. Track the whole W t and W u occurrences to the join. Each such call remains an application with the last operand a reduct of its label since W cannot supply a binder. The two groups cannot coincide by cancellation. They may nest. Advance the operator of each outermost mark to a stage Wₙ, tracking both groups along these further steps. Opposite marks strictly inside such a mark now occur only inside its label. They are closed zeros so cannot be proper subterms of Wₙ. Nor can one equal Wₙ itself, whose left child reaches a binder whereas the left child of the mark is a reduct of W.

Replace the u marks by Ω. This is a reduct of H(Ω,x) by replay, skipping all steps internal to those calls. Every remaining x is still in an operand to a t mark. Indeed its guarding application cannot contract, and substitution outside it carries the whole application with x. No closed u mark can contain such an application, and coincidence of operators was excluded. A surviving guarding operator may have a changed label, but its W part is intact. Using (2) the application becomes I, erasing x. Do this at all outermost such applications, contradicting protection. Comparing bodies under the binder proves injectivity.

## 3. Simultaneous equations with arguments

Use m rows with any finite lists of retained and omitted arguments as in §1, including empty lists. Write

    Kᵢ(a) = λ(all).aᵢ wᵢ,                      Eᵢ(Y) = λ(all).Yᵢ (all).

Here and below “all” means that row's argument list in its original order. Call a long tuple independent if it equals K(a) for some a. Consider arbitrary closed row operations B with long outputs given by literal abstractions. Assume B(K(a)) is independent openly at free a. Then either some Bⁿ(Y) is independent openly at free Y, n > 0, or a closed injection into the fixed tuples exists. A tuple can always be packed as λk.k Y₁ … Yₘ. Applying to the selectors recovers each entry.

**Recording calls.** To work with long arguments use B′ = B ∘ E. It agrees with B on long tuples. For row i start from Bᵢ applied to the tuple of expressions

    λ(all).Rⱼ(all)

and apply the resulting row to its own fresh arguments. Rⱼ is an auxiliary constructor with one field per argument. Under substitution update **all** fields. Read it on the left as aⱼ applied to the retained fields, on the right as Yⱼ applied to every field, reading those fields recursively. The left term is Bᵢ(K(a)) applied to the fresh arguments, the right term B′ᵢ(Y) applied to them.

Take a left reduction removing all xᵢ, available by independence and confluence. Lift each step to the marked syntax. A redex inside a constructor reading must lie in a retained field, as aⱼ is a fresh variable. A contraction elsewhere is unchanged, with substitution through every field, even the omitted ones. Both readings commute with substitution of ordinary bound variables. In the resulting expression every xᵢ is within some omitted field. This also handles occurrences under binders, partial applications and repeated or nested calls. No comparison of closed instances is needed.

**Passing arguments.** Take a parameter p and a new tuple Z. Let

    sₚ(x) = λk.p(k x),                         Pₚ(Z)ᵢ = λ(all).Zᵢ wᵢ sₚ(xᵢ).

Here k x applies k to the list x. For an empty x its value is just k. There is a finite tuple operation Lₚ with

    Pₚ(Lₚ(Z)) = B′(Pₚ(Z))                                               (3)

openly. Define its i-th row by abstracting over the retained arguments wᵢ and one new input b. In the lifted expression of that row translate ordinary syntax unchanged except at constructors. At a constructor Rⱼ use Zⱼ on the **recursively translated** retained fields and the following last argument. Let U be the list of omitted fields in the right reading, with Y replaced by Pₚ(Z). Use

    λk.b (λxᵢ.k U).

The inner abstraction binds precisely the original omitted input names of row i in U. Other local binders keep their scope, with fresh renaming throughout. This includes calls where the omitted fields depend on the entire solution. Substituting b = sₚ(xᵢ) beta-reduces the last argument to sₚ(U). Hence the constructor has exactly the right reading at Y = Pₚ(Z). Elsewhere no occurrence of xᵢ needs translation. Abstracting back over the full row gives (3) since B′ has long outputs.

**Separation.** Use the simultaneous solution from [Guarded arguments §2](guarded-arguments.md#2-a-general-erasure-lemma) for Lₚ, with literal syntax uniform in p and a fixed closed payload, obtaining Zₚ. Then Aₚ = Pₚ(Zₚ) is long and B-fixed. If Aᵢ at p = I retains one omitted variable, §2 applies to its body. All occurrences of this input in the displayed Pₚ are in the operand of p. Thus t ↦ A_{W t} is the required injection.

Otherwise apply the erasure lemma there to the expression Zᵢ wᵢ s_I(xᵢ), treating Z as the unknown and taking L_I as the system. We may leave the other arguments as fresh names. Each omitted input disappears on replacing Z by L_Iʳ(V) at a free V for all sufficiently large r. Take a common r, using confluence for simultaneous omissions. By (3) and longness this means Bʳ(P_I(V)) is independent openly. Every long U is P_I(V) for

    Vᵢ = λwᵢ b.b (λxᵢ.Uᵢ (all)).

In fact this gives E(U), which equals U on long terms. Use U = B(Y) with Y free. We obtain independence at r+1 on **raw** inputs, without canceling an η-expansion. When there are no omissions this last assertion holds directly at power one.

## 4. Forcing a display

For any F with a fixed X displaying a finite tree as in §1, either Fⁿ z displays it openly for some n > 0, or there is a closed injection into the fixed points. The additional point over the [finite-view test](../research/approaches/A060.md#1-a-collision-preserves-observations-in-all-contexts) is handling arbitrary labels without assuming normality.

Use [bare calls](replication-rate.md#1-calls-and-two-ways-to-use-the-input) with normal Q satisfying Q I = F, obtained by the same abstraction trick as for C in §2.

    L = λd q a v w b.q I,       Pₜ = λr.r L Q t (r r),       Uₜ = Pₜ Pₜ.

The mixed call Pₛ Pₜ contracts to Pₜ L Q s Uₜ, reducing to F Uₜ. Hence every such call is β-fixed even for unequal open labels, and t ↦ Uₜ is closed. Track a marked call through any reduction. Before its root contraction only its labels can change internally. At the contraction mark the new Uₜ at generation one higher. Exterior steps copy, move or erase whole marks. At a join of Uₜ and Uᵤ with inequivalent closed t,u each site's two labels are reducts of that side's input label. Thus no marked sites coincide across sides, and nesting is possible only in labels.

Two rules for this tracking will be useful.

* Start at generation zero. Cutting each surviving mark of generation g to Fⁿ⁻ᵍ a, for n at least all generations seen, reads the original call as Fⁿ a up to β. This follows at a root contraction by the displayed computation with Fⁿ⁻ᵍ⁻¹ a in place of Uₜ. The cutting name a is fresh. Replacing the marks instead by a fixed X reads the start as X.
* If a term with disjoint marked calls displays the tree, replacing those calls by sufficiently high powers of F on separate fresh names preserves the display. Follow a reduction witnessing the display. At its endpoint intact marks can lie only in holes, since they are applications with an abstraction as left child. Cut there as above, using one name per initial site. This gives a display for a term convertible to the proposed replacement, hence for that replacement by confluence. Each initial exponent can independently exceed its bound.

At the join take only the maximal sites of the union of both groups. Replace each such site of generation g by Fᴺ⁻ᵍ aₛ with an independent name for the site. For sufficiently large N this displays the tree when the t names alone are set to X. Indeed first replace **all** t sites in the original join by X. This gives X up to β. The surviving maximal u calls may have altered labels, but are still mixed calls. Apply the second rule to them. Likewise the u specialization suffices. By [two axes](../formal/FrontierResearch/BohmView.lean#L278) the display already holds with every name free. For multiple names per side, one may first express each as a projection of a fresh tuple variable, specialize either tuple to copies of X and then substitute tuples of the original names. For the two-variable argument, a weak-head demand of either variable before exposing a required constructor or bound head is impossible since the opposite specialization leaves it free. Descend the visible branches by the same argument.

Finally set each maximal t name to z. At each maximal u site substitute for its name the original mixed call **with each buried t site of generation h replaced by Fᴺ⁻ʰ z**. This call is still fixed, so the surrounding power does nothing to it. The result agrees with cutting every t site, hence with Fᴺ z by the first rule. The display persists. This proves the claim by contraposition for N chosen positive. One common terminal per side would not justify the last substitution.

## 5. Combining the arguments

Use the marked constructors of §3 in each hole of the tree, initially with the local names as their fields. The two readings are T(a) and D(Y). Apply F and follow the left reduction to a join in (1). The endpoint displays the tree. Every visible head is bound, so no constructor with free head aᵢ can supply a required visible node. Thus the right reading displays it too. Abstract over all the local names at each hole to obtain a long system B with

    F(D(Y)) = D(B(Y))

openly. Since D(K(a)) = T(a), we have D(B(K(a))) = D(K(G(a))). By injectivity on long tuples B(K(a)) is independent. This deals also with arbitrary reductions under the local binders and changes in which branch calls which other branch.

A fixed tuple of G exists by simultaneous self-application, so some fixed point of F displays the tree. By §4 either we have the injection or Fᵈ z displays it openly for some d > 0. In the latter case write Fᵈ z = D(U(z)). Apply §3 to B. An injection for B gives one for F by D and longness. Otherwise a further uniform power puts Bⁿ(U(z)) in the image of K openly. This is exactly success for F at d+n, proving §1.

In fact §4 works starting at the first entry X₀ of **any** complete backward history. When reading a marked call of generation g at the join use X_g. At each unfolding use F X_{g+1} = X_g. In the two specializations set the relevant names to X_N. This supplies the right generation at each site. Thus if the fixed count is finite, every finite tree displayed by any such X₀ occurs openly at a positive power and hence at **every** start of a history. This last consequence makes no assumption (1).

## 6. How to get the open equation

If F takes **one** T(a) with closed zero entries into the image of T on closed tuples, (1) follows. Reduce F(T(a)) to a join with the displayed target, tracking just the zero fillings. Steps within them can be skipped, and no such filling can supply a binder. A surviving mark cannot cover a visible position. It has no abstraction reduct and is closed, so cannot be a local head or its application spine. In the hole bodies restoring free names for the marks cannot introduce any omitted local variable. Abstract over the retained names to get G. The entries at the hit need not be distinct.

In particular suppose one fixed point has a finite weak-head tree, every frontier hole being occupied by a closed zero. Take no retained arguments at any hole. In the finite-count case §1 now reduces the **entire** problem for F to a simultaneous system on zeros. Indeed all its history entries have that presentation. If any component there could reach a binder, §5 applied to the extended tree would require the original zero at that position to reach a binder as well. A periodic point is enough instead of a fixed point if the same hypothesis holds at each step of its orbit. The one-hole case at the root does no work.

**Why closedness matters.** Take K₀ = λa b.a and

    X = λx y.Ω(y K₀),                F = λv x y.v x (λk.k (y K₀) x).

Here X is fixed and omits x. The open body Ω(y K₀) has no weak head normal form even under substitution for y. Yet for T(a) = λx y.a y the result F(T(a)) is λx y.a (λk.k (y K₀) x), a normal form retaining x. In fact F² v = F v openly, so no iterate restores the omission on the generic template. This example has infinitely many solutions, including every λx y.c with c closed. It disproves the inference of (1) from one such dependent hit. The selected term can throw away a piece of a supplied argument which a free a cannot.

Even direct use of the two axes for *omissions* fails. The expression u (v z) can lose z if either u or v alone is set to λr.I, yet is normal with all three names free. This is why §4 gives only the visible tree and §3 still needs its open premise.

**Remaining question.** After removal of all closed frontier dependencies, what forces an infinite family from two distinct solution tuples consisting entirely of zeros? Even with a single row and no binder, the test allows the original equation unchanged. No argument here turns arbitrary inequivalent answers into an omitted variable. In particular a finite count on a prescribed list of tuples would require a separate proof excluding every other tuple.
