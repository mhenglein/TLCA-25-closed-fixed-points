# Reducing the count at permanent applications

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7742814714) · [Splits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7742892861) · [Cycles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7743118229) · [Infinite trees](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7743211443) · [Checks](../reviews/permanent-cuts.md)

Count **all closed β-classes** of solutions, using no η-rule. A zero has no abstraction reduct. A **root-active** term has no reduct displaying a variable, an abstraction or an application with a zero operator. Thus Ω = (λx.x x)(λx.x x) is root-active, whereas Ω I is a zero that displays an application. Use these definitions also on open terms. The Berarducci tree recursively displays these three constructors, with bottom at a root-active term. We follow the [tree and weak-head conventions](divergent-cost.md#1-the-machine-and-its-observations) of the earlier comparison.

**Theorem.** Let F have even one fixed point with a finite Berarducci tree. Either there is a closed injection of the entire closed β-quotient into its fixed set, or its full fixed count is that of a finite simultaneous system whose row bodies are root-active on **every** filling. The system may have arguments. If all bottom positions of the given tree have closed root-active fillings in a presentation of the solution, one can take a system **without arguments**. The empty system counts one. There is no effectiveness assumption on the given tree or on the detection of bottom.

For example, given one fixed Ω U (λx.x V) with U,V closed and root-active, there are at most three remaining equations, counting the leading Ω as one bottom position. With only one bottom and a closed filling we need at most one root-active-valued operator. A finite tree with no bottom gives the normal-point alternative. Even when the operator has many unrelated solutions the reduction is on the entire closed domain. This goes beyond observing that under a finite count the trees of periodic points [would agree](divergent-cost.md). The reduction gives the **equations** and does not require the finite count hypothesis.

The proof in §§1–4 permits arbitrary nonnormal answers. Section 5 gives another way to obtain such a system on some infinite trees. Section 6 gives a necessary condition on a single application. Section 7 tests the obstruction with two infinite spines. These are ordinary results. The unrestricted count and the count for arbitrary root-active systems are [open](../research/problem.md).

## 1. Two orders of composition

Take m ≥ 0 equations

    Yᵢ = λu₁…u_d.Bᵢ,                                      d = dᵢ ≥ 0.

The body uses its listed arguments, local binders and the unknowns. Every occurrence of Yⱼ is supplied at least its declared dⱼ arguments. Identify such a call with its first dⱼ arguments and keep further operands separately. The argument expressions can use all the unknowns again. The initial row is just Y = F Y at arity zero. Read equality componentwise. Tuples are representable by λs.s Y₁ … Yₘ, with selectors for projections. All maps used to transfer solutions are closed λ-operations on tuples. The empty product has one element.

If a system f factors as ρ ∘ a, use a ∘ ρ instead, even when tuple lengths change. The maps a,ρ on fixed points are inverse by the equations. More generally they preserve periods and give bijections on complete histories, sequences xⱼ = f(xⱼ₊₁) of classes. Apply a pointwise in one direction, in the other apply ρ to the next entry. Both composites are identities. This needs no injectivity away from the designated solutions. In particular a closed injection into the new fixed tuples gives one into the old.

Inspect an open body, keeping local arguments and unknowns free. β-steps keep the calls saturated because free heads cannot contract. Make any applicable split below. Choose names fresh and read all displays up to β. The left side of each factorization uses the given row expression, never a pointwise equality on closed inputs.

* **Binder.** When Bᵢ shows λv.C, increase dᵢ by one. In a keep the row at its full increased arity. In ρ reconstruct the old row by λu₁…u_d v.Yᵢ u₁ … u_d v. This recovers the expression in f by β because that expression already had the extra binder. In a ∘ ρ a call to the old row uses the reconstruction, so the new calls remain saturated.
* **Local head.** When Bᵢ shows h C₁ … Cₖ for a formal h, put the k expressions C in separate rows at the original arity, abstracting over those formals in a. In ρ reconstruct by h applied to the new rows on the formals, abstracting again. This deletes the row for k = 0.
* **Permanent application.** When Bᵢ shows C E with C a zero at the tracked solution under fresh formals, use two new rows in the same way, reconstructing by application. We only use this rule with a justification of the zero assertion below. For the factorization itself the assertion is unnecessary.

In each case the maps are identities on the unchanged coordinates. In writing the new rows explicitly, substitute the reconstruction into **all** bodies in a, including the newly separated pieces. With an empty argument list no application or abstraction is inserted for that list.

Follow the original finite-tree fixed point by each a. Measure each entry after applying its declared arguments to fresh names. Sum the numbers of non-bottom constructors in those trees. All entries are long enough because they are outputs. A split strictly decreases the sum. The binder or permanent application removes one constructor, and a local head removes its variable and all k application nodes. In particular the permanent application is used only where the children really are the two subtrees at this solution. Different solutions do not enter the measure.

## 2. Recognizing a place to split

Run ordinary weak-head computation on each body with all calls neutral. Use [exact weak-head factorization](../formal/FrontierResearch/WeakHead.lean#L284). If the run is infinite it stays the same under substitution of arbitrary terms for the formals and unknowns. It cannot have demanded any of these heads. Every permanent pending operand stays permanent. If there is one, split off the outermost at a stage displaying it. Its operator itself runs forever, so satisfies the required condition. Otherwise the body is root-active under every substitution. Indeed any reduct with a zero operator in an application would factor through a head stop with the corresponding operand pending forever. Conversely a permanent operand displays such an application. This is [the stack description](hidden-demand.md#5-one-depth-for-a-tree-with-applications).

A finite run stops at a binder, a local head or a call head. Perform the first two splits as applicable. When none of the splits so far is possible, every row is universally root-active in the indicated sense or has form

    Yⱼ U₁ … U_{dⱼ} V₁ … Vₖ.                                           (1)

Draw the arrow i → j in the latter case and label it by k ≥ 0. The expressions can depend on the full tuple and the local arguments. Any cycle gives a closed injection by §3.

Otherwise all paths end at a universally root-active row. In the tracked fixed tuple each row applied to **any** list of its declared length has no abstraction reduct. Induct back from the terminal rows, using (1) since applying a zero to further operands still gives a zero. If any k > 0, split off its last operand Vₖ. The preceding expression is a zero at the tracked solution by just this induction. We can repeat §1 only finitely many times.

At termination without a cycle all k vanish. After at most m iterations of the final system, all row bodies are root-active at arbitrary fillings, even after arbitrary substitutions for their formals. This follows along the paths to terminal rows. The system at this point still preserves complete histories. To get a **one-step** result for fixed points, expand the head calls along those paths using the original terminal expressions. Stop at a terminal body, substituting the accumulated arguments but leaving the calls inside it alone. Every original fixed tuple satisfies the expanded system by composition. Conversely the terminal equations are unchanged. Induct back on path length to recover each original equation at any expanded fixed tuple. Thus the sets of fixed tuples agree exactly. We make no assertion about other periods after this last expansion.

## 3. The injection on a cycle

Take the literal forms (1) in cycle rows. Put cᵢ = λb₁…bₘ.bᵢ. In every Bᵢ translate each saturated call on arguments U to

    v v cⱼ U′₁ … U′_{dⱼ} t

with fresh v,t and recursively translated arguments U′. Preserve all other syntax, including extra operands. Call the result B′ᵢ. Define

    Hᵢ(v) = λu₁…u_{dᵢ} t.B′ᵢ,       D = λv s.s H₁(v) … Hₘ(v),
    Rᵢ(U,t) = D D cᵢ U₁ … U_{dᵢ} t,   Xᵢ(t) = λu₁…u_{dᵢ}.Rᵢ(u,t).

Every X(t) is fixed by the head contractions through the selector and the final t. In evaluating the original bodies on X(t), contract the declared prefixes at their saturated uses. This gives exactly the same translation, even under other binders. No arity or distinctness assumptions on the arguments are needed.

Consider a cycle call Rᵢ(U,t) with any finite list of extra operands, allowing arbitrary open arguments. The tag t is closed. Its head run advances through the cycle forever. The next call may have different arguments and can acquire extra operands. None of the arguments or the tag has to be evaluated. Thus every extra operand is permanent. Each head stop is an application of one of the following two kinds.

1. Before any extra operand is present, the last operand is t and the operator reaches a binder. This persists through the selector and argument steps up to consumption of t. At that step a new cycle call is installed, possibly with extra operands.
2. With a nonempty extra stack, the operator has no abstraction reduct. It is itself an allowed state with the same tag, with one fewer extra operand or an intermediate head stop from such a state.

For precision in case 2 take as states **all head stops** from the indicated calls and stacks. Removing a permanent final argument leaves a state. For an operand present initially this follows by following the same steps without it. For one first attached on a transition, restart at the new call with the shortened stack. States are closed under further head steps.

Compare any two states with respective labels t,r at a common reduct. Factor both paths exactly into head steps followed by reductions inside the application children, with no further change of spine. Whether the operator reaches a binder persists under reduction by confluence. Thus the cases must agree. In case 1 the common final operand equates t,r. In case 2 the two operators have a strictly smaller common reduct and are still covered by the comparison. Induction on the left spine length of the common reduct proves t = r. Applying a cycle component of the X tuple to fresh names therefore recovers equality of the labels. This proves the closed injection, including when every k on the cycle vanishes. As in [the earlier classifier test](marked-answers.md#2-what-a-classifier-can-see), all its values receive one label under any computable β-invariant classifier total on the fixed inputs.

## 4. Eliminating the arguments at closed bottom positions

Under this extra hypothesis the tracked fixed tuple at termination is independent of its formals. Indeed the splits follow the actual subtrees, removing all non-bottom positions. No new bottom is introduced. After opening each final row at its arguments we get a closed root-active term up to β. This argument uses a presentation with those closed leaves. A tree containing only the symbol bottom at a position need not have a closed filling there under local binders.

Use the expanded, one-step system B of §2. Write K(a)ᵢ = λu₁…u_{dᵢ}.aᵢ. The hypothesis gives a fixed K(b) with each bᵢ a closed zero. On free a the tuple B(K(a)) is independent of the formals. To see this, open each row at fresh arguments. At b the body has a reduct omitting the fresh arguments by confluence. Mark the b entries, skipping steps inside them. They cannot supply a binder. Every exterior step replays at a, and restoring names for closed marks does not reintroduce the omitted arguments.

Apply the [simultaneous erasure theorem](erasing-arguments.md#3-simultaneous-equations-with-arguments). Either we have the injection or a power of B is independent openly. In the latter case every fixed tuple is independent. Evaluate the i-th component of B(K(a)) at dᵢ copies of I to obtain Gᵢ(a). Then B(K(a)) = K(G(a)) by the open omission, and K is injective by evaluation. Thus K gives a bijection of fixed tuples. G has root-active outputs at every filling by the one-step conclusion. This finishes the theorem, with one final equation per bottom position in the absence of the injection. The proof needs no test for whether a closed input is normalizing.

## 5. A cut at root-active subterms

Call an open expression M(z) **covered** if some finite reduct contains every free occurrence of the input z within a root-active subterm. When z is absent this holds vacuously. Take maximal such subterms, hence disjoint ones. They can mention local names. This condition persists under further reduction. Each marked subterm stays root-active under reduction and substitution, never supplying a binder. Exterior steps can erase or copy it. Confluence therefore gives invariance under β.

**Immediate factorization.** If F z is covered, abstract over all enclosing binders at each of the chosen sites. This gives a tuple a(z) with root-active bodies under arbitrary substitutions and an outer template ρ rebuilding F z. Indeed root activity persists at arbitrary fillings by §2. By §1 the system a ∘ ρ has the entire fixed count and preserves histories. If there are no sites use the empty tuple. The template need not have any finite tree, and the sites need not be observable.

**Composition with zeros.** Let N(z) have no abstraction reduct and let M(u) be any unary expression. Use separate fresh names. Then

    M(N(z)) is covered    iff    M(u) is covered or N(z) is covered.         (2)

The reverse direction is substitution. To see the forward direction suppose N is uncovered. No reduct of N is root-active, and no reduct covers all the z in that copy. Follow a path to coverage of the composite with whole N copies marked. They are zeros so only internal steps, copying or erasure can affect them. Each remaining mark must lie strictly inside some external root-active subterm. Otherwise all its z occurrences are covered within that mark. Replace every mark by u. This gives a reduct of M(u). Each of the indicated external subterms stays root-active after the change. Indeed restoring the marked terms at those positions could not destroy a displayed binder, a head variable other than a restored mark, or an application with a zero operator. For the last assertion, substitution of zeros preserves absence of an abstraction reduct by replay. If the projection could become just the variable u, the restored expression could reduce to a copy of N or one of its reducts, impossible for a root-active expression. For this argument give the individual marked sites separate names first, since their fillings can be different reducts. Identification afterwards preserves root activity. This proves (2).

Consequently if F z is a zero, a positive iterate Fⁿ z is covered exactly when F z is. The inner iterates remain zeros by replay. This applies whenever F has a fixed zero, since even one abstraction reduct of F z would persist on specialization.

**What an uncovered finite case would give.** Suppose F z is a zero, is uncovered, and F has finitely many fixed classes. Then there is an uncovered open term giving **one class at every closed input**. Use the [bare calls](erasing-arguments.md#4-forcing-a-display)

    L = λd q a v w b.q I,             Q normal with Q I = F,
    Pₜ = λr.r L Q t (r r),           Uₜ = Pₜ Pₜ.

Here Q is closed. Every Uₜ is fixed. All closed instances of Uₜ agree by the finite range theorem, or by [precompleteness](marked-answers.md#2-what-a-classifier-can-see) applied to the label obtained by searching against the finite exhaustive list.

Take t free. Uₜ is a zero. If F z reaches a variable head it is z with some operands. In the bare z case F is identity on all inputs, excluded. In the other case a head demand of Uₜ restarts its calculation with more operands. Otherwise the open head calculation of F z diverges without demanding z. Use the actual decoder (Q I) z for the open head calculation. It has the same alternatives by confluence and weak-head factorization. Also Uₜ is **not** root-active. F z must show an application with a zero operator since it is uncovered, has no binder reduct and cannot be bare z. That display persists at the zero Uₜ, and F Uₜ = Uₜ.

If Uₜ were covered, track its successive bare calls in a reduction to coverage, as in [Replication rate §1](replication-rate.md#1-calls-and-two-ways-to-use-the-input). Both halves are normal, with t free. Thus each surviving marked call contains a t outside any internal root-active subterm. Just as in (2), every mark must have an external root-active cover, still root-active upon giving the marks separate fresh names. For a common positive N larger than all generations replace a surviving generation g by Fᴺ⁻ᵍ y for fresh y. These substitutions preserve the external covers. The result is β-equal to Fᴺ y by reading the marked contractions back up the path. This gives coverage in contradiction to (2).

This is a necessary condition. It does not assert that agreement at all closed labels gives agreement at a free one. Nor does the argument assume that occurrences below an infinite branch can be covered by taking a sufficiently large finite prefix.

## 6. Which changes must already be possible in one F?

There is a stronger requirement even when F z **is** covered. Suppose F has a fixed zero and at least two fixed classes. Suppose the [bare family](#5-a-cut-at-root-active-subterms) is constant on closed labels, with value V. Finite count implies this assumption. If it fails, the nonconstant closed family already gives two different fixed classes that no computable β-invariant classifier total on the fixed inputs separates, hence infinitely many fixed classes.

The open F z is a zero and it needs z, since an erasure would give a constant operator. V is a zero by the same head calculation as above. There are finitely many contexts Cᵢ with the following open equations. Each uses a list of places, possibly empty, and one further argument s.

    Cᵢ(z,…,z,V) = F z.                                                    (3)

Set Gᵢ(t) = Cᵢ(V,…,V,t). For every closed fixed A of F the following two lists generate the **same congruence** on closed terms modulo β.

    A = V                      and                     Gᵢ(A) = V for all i. (4)

Here a congruence is closed under application on both sides, hence under every closed operation. In particular for each A distinct from V at least one Gᵢ(A) differs from V. The family in (3) is fixed before choosing A. Thus the changes needed for the comparison can be traced back to one F z even if the original collision requires many layers.

**Proof.** Take two distinct normal labels. By [the two readings of their collision](replication-rate.md#1-calls-and-two-ways-to-use-the-input), for some p ≥ 1 there is a term M with

    M(z,V) = Fᵖ z = M(V,z)

openly. Join M(z,V) to Fᵖ z. On the first side mark the inserted V terms. They are zeros so replacing their surviving copies by s yields a term for M(z,s) openly. These sites in the common reduct are closed.

On the Fᵖ side split the path at the copies of Fᵖ⁻¹ z. These are zeros, so the same path projects to a path on F u. Every surviving copy still contains z, since a power constant openly would identify all fixed points. No marked V site can contain such a copy. Each site is either outside the copies or inside exactly one. In the exterior syntax replace the outside V sites by s and use a separate input uⱼ for each surviving inner copy. This gives a C satisfying (3), since the outside sites were reducts of V. Recurse on the interior paths, which are reductions of the smaller power. Closed sites inside them remain closed, and local binders can always be renamed away from the inputs. At power zero the leaf z contains no such site. This expresses M(z,s) up to β by a finite tree of C applications, with common last argument s and leaves z. A branch can also end at a C with no list inputs.

Set z = V. Assuming the right side of (4), every subtree at s = A equals V by induction. At the top this gives Fᵖ A = V, hence A = V. The converse follows from (3). More generally let Bᵢ(A) be the list of child values at a node i of this tree at z = V, s = A. For any two fixed points A,B the single equation A = B generates exactly the same congruence as

    Cᵢ(Bᵢ(A), A) = Cᵢ(Bᵢ(A), B)     at all nodes i.

Indeed the child lists agree modulo these equations by induction, and at the top we compare Fᵖ A and Fᵖ B. Only at A = V are all the first-side child entries automatically V.

**If F z is uncovered**, some Cᵢ is uncovered in s. Otherwise the composition giving M(V,s) is covered in s, contrary to (2). For this direction take a covering reduct of the outer expression leaving its list inputs free. Substitute covering reducts at those inputs. New copies of the common parameter inside the inserted terms are covered as well.

In fact this Cᵢ stays uncovered in s on filling its other places by **any zeros** independent of s. To prove this, replay a proposed covering reduction with the zeros marked and restore them as separate names. Each external root-active cover containing s either stays root-active or can reduce to just one restored name, by the projection argument of (2). In this last case reduce to that name, erasing s at that site. These finitely many steps at disjoint covers would give coverage before substitution. This works even for root-active fillings, since here we test s alone.

For this one i put H(z,t) = Cᵢ(z,…,z,Uₜ). Then

    H(z,t) = F z for every closed t with z still free,
    H(z,t) is uncovered in the free t even after filling z by any closed zero.

Indeed Uₜ with t free is an uncovered zero by §5, and we can use (2) with any other independent parameters held free. The claim includes leaving z free since a variable is itself a zero. In particular H(A,t) gives A at every closed t for **each** fixed A, yet remains uncovered in t. Every such A is a zero. Otherwise by [the bare collision display argument](erasing-arguments.md#4-forcing-a-display) some power applied to a free name would display a binder, impossible at V.

As a consequence, beyond some reduct of the single open F z, every reduct contains **any prescribed finite list of closed terms up to reduction**, disjointly and outside all root-active subterms. For terms T₁,…,Tₖ with k ≥ 1 use the closed label W = Ω T₁ … Tₖ. Join H(z,W) to F z and track the W marks onwards. If at any stage all such marks were within root-active subterms, restoring free t would give a covering reduct. Indeed W itself is a non-root-active zero, so the external covers project as in (2). Some intact W therefore persists outside such covers and exposes all the fields under permanent applications. Here “outside” excludes **strict ancestors** that are root-active, allowing a field itself to be root-active. The starting reduct can depend on the list. The same argument works at F A for any closed zero A.

Nothing requires this particular i to witness every change in (4). Nor must Gᵢ(A) itself be fixed. The generation in (4) needs only a collision at two distinct normal labels. Constancy on all closed labels is used in the conclusion about H.

## 7. Infinite spines and a failed shortcut

Let

    D = λd v.Ω (d d v),     R(x) = D D x,
    B = λb v.b b v,        L(x) = B B x.

Compare the two operators R(x) and R(L(x)). All outputs have the same infinite Berarducci tree, an infinite chain through right children with Ω on the left. Neither case is settled just by peeling the first constructor repeatedly. The second has a cut since L(x) is root-active. Its head steps loop without ever leaving a permanent operand. The first has **no** cut. Each reduct can be continued to Ωⁿ(R(x)), where the exponent denotes iteration. Indeed a full development at one such stage, followed by the application of the state binder, gives the next. These stages are cofinal by the [parallel triangle argument](guarded-arguments.md#2-a-general-erasure-lemma). At each stage the x has no root-active ancestor. Coverage would persist there.

Both operators actually admit closed injections into their fixed sets. For S the identity or L, write

    W = λw v.R(S(w w v)),         Aₜ = W W (λa.t)

with a fresh. These terms unfold to R(S(Aₜ)). In a common reduct of Aₜ and Aᵤ strip the leading Ω applications. Factor each path by exact weak-head factorization. A head stop before reaching Ω has an operator reaching a binder and ends either in the original label λa.t or in S(Aₜ), respectively for the initial steps and the subsequent D calls. On reaching Ω the outer head computation stutters. Strip that layer and factor **again inside the right operand**, now starting at R(S(Aₜ)) and its counterpart with u. This descent to smaller endpoints must eventually leave a pending application on each side. The left child of an Ω layer cannot reach a binder, so the number stripped is the same. The initial operand reaches a binder, the later one does not. Thus either the two labels agree, or we have a smaller common reduct of S(Aₜ) and S(Aᵤ). In the L case every reduct of L(p) still has a reduct of p as its last operand, by factoring through the two head stops of its loop. This yields a smaller common reduct of the original pair. Induction proves the injections.

**Why a direct reduction is a weaker test.** Put P = Ω I and Q = Ω (λa b.a). They reduce only to themselves. If a single expression E(z) has E(P) →* E(Q), then E(z) can erase z, even on an infinite tree. Mark all literal P sites at the start. These are exactly the input sites and the background P sites of E. The literal P sites at the end are exactly the background ones in their original positions. This follows because neither of P,Q contains the other or itself properly. Each endpoint site has at most one source among the initial marks, possibly none. Draw the resulting directed edges on the finite set of initial positions.

Start instead with z at the input sites. Each exterior reduction still works, since neither P,Q nor z can supply a binder. Internal steps in a P can be skipped. At the end, input sites are Q and background sites have either the value carried along the incoming edge or literal P at a site without a source. So this same change at the initial positions can be repeated indefinitely. No directed path from an input can enter a cycle, since every vertex has at most one incoming edge and the inputs have none. After at most the number of positions all z have gone. Interchanging P and Q gives the reverse test.

Consequently a putative uncovered H of §6 has equal values at these labels with **no direct reduction in either direction**. A join can have new sites in new positions, so the finite graph proof does not work for that join. The next question is whether any open term constant on all closed arguments can remain uncovered. Ruling this out would reduce the zero case to root-active equations. It would still leave the count for those equations and the general infinite-tree case.
