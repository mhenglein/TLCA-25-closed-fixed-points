# A fresh argument at each recursive call

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7823001334) · [First obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7824889071) · [Whole groups](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7824910986) · [Injection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7824977609) · [Open bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825013483) · [Control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825071280) · [Checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825176833) · [Review](../reviews/carried-arguments.md)

Consider an operator that calls its argument at a different state in each layer. For example,

    F x s = λa.E(s,a,x(a I s),x(a K s)).

Here I is identity and K is first projection. At the next layer the first state might become b I (a K s), with b another local name. At no positive depth need an input return to the original state. Still, a free s can tell us when two proposed inputs **at one layer** must be the very same subterm.

We show two things for the class below.

* Repetition of delayed solutions requires arbitrarily many **disjoint readings of one whole application**, with all its state choices, at a single fixed value. There is no bound on copying, no passage to a smaller opening of the input and no delay on the reading equation.
* A finite bound on alternative readings in the **open** E suffices for a **closed injection of the whole closed β quotient** into the fixed classes. The bound can exceed one. In [§7](#7-a-test-with-two-different-updates) every live input can be split again, all its copies can be moved arbitrarily deep, and no finite list of routes covers them. The injection works with two dummy arguments.

The statements are ordinary proofs in finite untyped λβ. The [Lean and finite tests](../reviews/carried-arguments.md) do not verify the whole proof. We do not have a general upper bound. [TLCA 25](../research/problem.md) is open.

## 1. Terms and counts

Write = for β and use “literal” for syntax up to renaming of binders. An input may be **needed**, meaning that no reduct loses that name. An occurrence is **live** if giving just that occurrence its own fresh name makes the new name needed. A live occurrence is applied if it is the immediate operator of an application. These tests use reductions everywhere, including under binders.

Use a free state s and the first binder a in the output observed at s. A **word** v is a normal term, not an abstraction, with free names exactly s,a. Use a nonempty finite list v₁,…,vₕ of distinct words, none a proper subterm of another. The examples include a s and separate lists of a cᵢ s for distinct closed normal cᵢ. Other normal pieces used to protect s need not be on the list. They too must be non-abstractions with just a,s free in isolation. Call λa.M **protected** if each occurrence of s in M is in such a piece. In particular a piece cannot depend on another binder inside M. The name a itself is never supplied an argument in the comparison of two outputs at s.

Let F be closed. Put L(s)=A s at a closed fixed class A. We write A also for any specified representative. First allow the following split, with a positive integer d. The equation is open at s,z.

    Fᵈ z s = λa.P(s,a,z v₁,…,z vₕ,z)
    E(s,a,x₁,…,xₕ) = P(s,a,x₁,…,xₕ,A).                                    (1)

The last argument of P is unrestricted. At this A suppose that

1. at least one xᵢ is needed in E,
2. no reduct of E has a live applied xᵢ, and
3. E has a presentation with λa.E protected.

All the xᵢ here are **bare independent names**. In (1) and below, inserting an expression involving a into the displayed body is done with that a in scope. All other binders are fresh. The equation on restoring the inputs is

    L(s) = λa.E(s,a,L(v₁),…,L(vₕ)).                                       (2)

For Y(s) with no other free name, Y(v) denotes literal substitution of v for s. In particular L(v) in (2) can be A v. We use λa.R(s,a)=L(s). A **group** consists of disjoint positions in R with subterms of the following forms, each with its index i specified:

    Y(vᵢ),       Y(s) = L(s),        no names except s free in Y(s).         (3)

Different occurrences may have different Y. In (3) the subterm at the position is literal. The equation with L is by β. Replace these whole subterms by their corresponding xᵢ, with all other syntax left alone. The result must equal E in open β, including at a,s. Let m(A) be the supremum of the numbers of pairwise disjoint groups on one representative, each tested separately. This is at least one by (2). The equation makes an empty group impossible. Positions dead in their group's opening can be discarded as explained in §2.

**Single-application theorem.** Take the [delayed solutions](finite-sites.md#1-a-literal-restart-after-a-chosen-delay)

    Pₖ = λu₁ … uₖ t h.h Q I (h t Iᵏ t h),          Wₖ = I Pₖ Iᵏ Pₖ I,

where Iᵏ means k arguments I and Q is any closed normal code with Q I →* F. All these are fixed. If Wₖ=A then L(s) needs s and has no normal form. If m(A) is finite, take a representative λa.R attaining it with the indicated Y(s) already protected, as in §3. For each Y(s) take a join with λa.R, and let c bound the numbers of parallel rounds **from the Y sides only**. Then

    k+3 ≤ c.                                                             (4)

Thus if A occurs at unbounded delays its m(A) must be infinite. It suffices at each candidate repeated A to find one split satisfying the hypotheses with a finite bound in order to prove infinite range. The split can vary with A. If the data are fixed and the maxima uniformly bounded over all Wₖ, there is a computable subsequence of pairwise inequivalent Wₖ.

**Pure case.** For the stronger injection use a single E as above, with the operator itself given, up to open β, by

    F = λz s a.E(s,a,z v₁,…,z vₕ).                                       (5)

E may contain arbitrary additional computations. In this case the input spelling E in (1) is independent of A. We can and do choose a protected presentation to write (5). The counts do not change on replacing E by an equal spelling. All fixed points have abstraction reducts by (5). Thus A s = B s openly implies A = B by abstracting and reducing the application of each abstraction. No η is used.

Use all fixed classes A for which L(s) needs s. The following count also makes sense with any subset of these classes. Start at the chosen open E. In a single reduct, count disjoint groups as in (3), **allowing a different such A for each group**. For the test of one group restore the original free xᵢ by A vᵢ, and put the corresponding xᵢ at the group positions. This must give E in open β. These operations do not overlap since a position of form (3) contains no free xᵢ. Let M be the supremum. It is the same in every further cone. We prove

    M = ∑ over these A of (m(A)−1),                                       (6)

using suprema of finite sums for possibly infinite values. This counts alternatives in one expression with free inputs. A sum of individual upper bounds is not needed to use it.

**Injection theorem.** If M for all these classes is finite, for every sufficiently large k the closed term λt.Uₖ(t) below injects all closed β-classes into the closed fixed classes of F. The labels t may be divergent.

    Dₖ(t) = λu₁ … uₖ d r s a.E(s,a,d Iᵏ d t v₁,…,d Iᵏ d t vₕ)
    Uₖ(t) = Dₖ(t) Iᵏ Dₖ(t) t.                                            (7)

All u's and r are unused. The proof specifies a sufficient k in terms of finitely many joins. Finiteness need not be decidable. If M is infinite there are two possibilities by (6). Infinitely many classes already have an alternative, or some one class has unbounded disjoint groups. We have no general count in the latter case.

## 2. Keeping the state fixed at an actual position

Here are the facts needed about arbitrary reductions. A name temporarily bound further down the tree is regarded as free when inspecting a subterm by itself.

**Rigid substitution.** Substituting a normal non-abstraction v for a free state creates no redex. Moreover, every parallel step from Y(v) is a parallel step from Y(s) with the very same substitution performed at the end. Use induction on Y. A variable image has only an idle step. An application contracting at the root must already have had a literal binder there, and substitution commutes with that contraction. Under a binder lift the substitution. Iteration gives the statement for every reduct. This also works for a simultaneous list of such substitutions. Consequently if Y(s) has no normal form, neither does Y(v). A normal reduct on the substituted side would have to come from a normal reduct before substitution. A protected presentation stays protected. Replace the finitely many maximal protecting pieces by fresh letters, lift the path and restore the same pieces. The condition on free names in each piece makes this ordinary capture-avoiding substitution, with s,a external to the body. This explains both the head and the scope conditions on those pieces.

**Following a group.** Distinguish the input occurrences in E by private free names. They can be renamed or identified without changing which redexes can be contracted. Erasures of a finite list of individually dead occurrences lift to these distinct names. By confluence they have a common continuation erasing all the dead names. Restoring arbitrary terms at those positions therefore preserves the open equation and the other private-name tests. A live occurrence leaves at least one live descendant on every path. Otherwise erase all its descendants together. A dead occurrence has no live descendant, by joining to its erasure. A live applied free letter always leaves a live applied one, since its application cannot contract. Thus the restriction on live applications transfers between β presentations. These arguments use the simultaneous opening at bare variables, before any new filling.

Prune dead sites in each group's own opening, leaving their actual subterms in place. The remaining group is still nonempty. On an actual step carry just the live sites. Within a site the update is a true reduct of Y(s) specialized at the **same** vᵢ. Outside these sites the step projects to the opened body. None of the sites can supply a contracted binder, since its letter would be applied and live. The only free names of a site are s,a. No substitution inside the body acts on them. Substitution across a site thus moves, copies or erases it as a whole. Distinguish and prune the new sites again. In a parallel round internal work in a body or operand is done before copying. Every surviving site receives a single parallel step, possibly idle, from its old Y, before the same specialization. A new application at a **dead** copy causes no problem. We restore the actual copy before the next step. These are the [live filling rules](passive-arguments.md#2-what-to-keep-when-a-dead-argument-supplies-a-lambda) with s,a as fixed free parameters. They apply separately to any number of disjoint groups on the same actual path. The retained positions remain disjoint. A step inside one position may be exterior to the other groups.

A group at one body stays **at this layer**. In particular, following a retained Y(a s) never replaces it by a position strictly inside it at b(a s). A dead copy may later supply a binder and lose its whole boundary, which is why we never use that copy for the next step.

**Recovering a site.** Suppose L(s) needs s and is not normalizable. A position Y(vᵢ) has a free s and is not normalizable. If Y(s) begins with λb and protects its state, every s in the body of Y(vᵢ) lies in a normal piece with b free when isolated. Indeed substitute the rigid vᵢ into the protecting pieces. Each still contains b. A proper subterm containing s either lies in one such normal piece or contains a whole such piece, by comparing positions at that s leaf. In the latter case it contains b free in isolation, since the binder of b is the very root. Thus **no** proper subterm is another site (3) for this layer, even for another class with those same need and nonnormality properties. In a term of the form D vᵢ with D closed the same exclusion follows immediately. All s lie in the normal operand.

Suppose now that Y(vᵢ) and Z(vⱼ) coincide at exactly the same position. Compare the two state words about one common s leaf. They are comparable as subtrees, hence equal, so i=j. All occurrences of the word used for substitution can be recovered by finding the subtrees of that form at the s leaves. They cannot properly contain one another. Replacing them by a **variable** recovers Y(s) and Z(s) literally, with no new binder. This operation cannot increase node count. These arguments are up to renaming local binders. For words of the form u s, see also the actual syntax lemmas `sameSite` and `meet` in the [Lean test](../experiments/captured-arguments/carried_lean.py).

**Nonnormality.** In fact, under (1) no L(s) is normalizable. If its normal form were N(s), start at λa.E(s,a,N(v₁),…,N(vₕ)) and reduce to that form. At least one live position survives under the binder by the group rule. Its contents are N(vᵢ) unchanged as they are normal by rigidity. But this has at least as many nodes as N and must be a proper subtree of N. This argument does not yet give need of s.

## 3. A price for all the children of one opening

We give the comparison once, so that two quite different implementations of a delayed solution can use it. Fix a single A in (1). Use a positive cost K₀. Suppose we have a collection of initial terms W(s) of class L(s) and pending terms of ages i<K₀, such that

* initial terms are pending at age zero,
* a pending term is of form D s with D closed and belongs to L(s),
* from a pending term a parallel round gives either another pending term of age at most i+1 or, if i=K₀−1, a term with a **further reduct** of the following form. This reduct begins with λa, protects s and has one group giving E. All retained sites are live and are initial terms specialized at their prescribed words.

The collection may have many different initial spellings. Work with these spellings at this A throughout. Give T(s)=L(s) price q if it has either of these literal certificates.

1. It is pending at some age i≤q.
2. It is protected with first binder a and one group giving E, with each marked site live. Here q≥K₀ and at **every** marked site the term is Y(vᵢ) with Y(s) priced at q−K₀.

This is a recursion on natural numbers. There is no price requirement on unmarked sites. A free variable in the state word is never replaced by an arbitrary closed input.

**One round.** If T is priced at q and T⇒T′ in parallel then some further reduct of T′ is priced at q+1. For a pending term this is the hypothesis. For the second case project through the group, prune, and use the rule for parallel rounds in §2. The new exterior remains protected. Each retained child received one round at its generic state before specialization. By induction on price advance each such child to one priced at q−K₀+1, performing that advancement at its actual word. They occupy disjoint subterms and the opening does not see any of this internal work. Protection at the first binder persists along the whole path.

**Several rounds.** The analogous bound q+j, still up to further reduction, holds for j rounds. Use the first round and push the remaining j−1 through its extra reduction by the [parallel rectangle](finite-sites.md#2-paying-only-for-restarts), then apply induction. No bound is asserted on the work after the paid rounds. Starting with an initial term, every reduct therefore has a further priced reduct. Each priced term contains s, by descent to a pending leaf and nonemptiness of groups. Hence L(s) needs s, by confluence. This proves need without a separate assumption on the observation.

**Maximum.** Suppose m(A) is finite. Prepare a maximal family as follows. Prune dead positions in their own openings. Now advance every remaining old Y(s) to a protected representative beginning with λb, possible by (2), confluence and §2. Work at each actual state word. Since the old positions are disjoint these interior reductions preserve them all, including the equations for all their groups. Fix this prepared representative λa.R. Only **now** choose c as in (4). A later residue of any selected Y(s) can still reach a reduct of λa.R within c parallel rounds on its side by the rectangle.

Minimize q over priced reducts of λa.R. Such a price exists by joining to an initial term and using propagation. The old groups can be followed to this minimizing term T. They still have their prepared form and budget. The pending certificate is impossible since T begins with a binder. The certificate at T therefore gives a whole new group with price q−K₀ at each child. If this group missed every old group there would be more than the maximum. Take a meeting. A new child is either pending, with state word as its last argument to a closed operator, or protected below its own binder. Each old child is protected. By §2 neither can contain the other properly. At equality both the index i and the **generic** spelling Y(s) agree. Thus one old Y(s) has price q−K₀.

In at most c rounds from Y(s) reach a reduct of λa.R. Propagation gives a price at most q−K₀+c on that cone. This proves K₀≤c. No step tries to pull even one alignment backwards through a β projection.

A useful feature of the proof is that it does not matter which of several children meets an old group. Charging all the live children together is possible because the state test excludes proper nesting at a meeting. In the [unchanged-state proof](refined-arguments.md#3-a-reading-with-a-filter) different overlaps can instead give different intervening contexts.

## 4. The split and its consequences

For (1) use W=Wₖ at s and K₀=k+3. Before release the literal stages wᵢ of W have one redex apiece. Each wᵢ is an application and no parallel round can spend two ticks. Thus wᵢ s is also pending with a single possible tick. The last tick gives G(W) s where G(z)=I Q I z openly equals F z. See the [literal calculation](finite-sites.md#1-a-literal-restart-after-a-chosen-delay). Advance inside the fresh W just far enough to give Gᵈ(W) s, leaving its youngest W untouched.

Take the join at **free z** between Gᵈ(z) s and the right side of (1). Lift the former arm holding W literally at z. On the latter arm maintain the selected occurrences of z vᵢ separately from every unselected z. This projects to an ordinary reduction on P with bare letters for the selected expressions and a distinct letter for the remaining z. Indeed each z vᵢ is normal, cannot act as a binder and uses only the permanent names s,a besides z. The terms are inserted at initially disjoint places and move as whole regions. The operation under λa can equally be done in its body with a free. Thus at the actual join we can open whole selected W vᵢ sites at xᵢ, leaving the other W in place. The result is a presentation of E under λa because W=A. The selected sites are literal W vᵢ even if the other occurrences could take active arguments.

One more join is useful. At the **free vector of xᵢ** join that opening to the chosen protected presentation of E. Lift its steps holding each W vᵢ at its own xᵢ. The result has the required protected form. Every unselected s at the new opening is in a protecting piece. Every s added by a held W vᵢ occurs in vᵢ. Prune dead occurrences. This gives the release hypothesis in §3. We have used no assumption that the diagonal itself is passive. The other uses of z can have arbitrary spines.

This proves (4). If m(A) is infinite we can realize any finite number of groups in **each prescribed cone of L(s)**. Join its starting term to the witness with the groups and follow them. Protection of the places can be imposed beforehand. The groups may occur at unbounded application depths and may themselves be arbitrarily large.

**Effective choice.** Suppose the data in (1) are fixed over the W family and the maxima have a common finite bound. The assertion m(Wₖ)≥j is enumerable uniformly in k,j by finite witnesses. Require the selected Y already protected in the syntax. Allow dead sites as well and later charge the whole list in computing c. A protected witness exists at any attainable count, and the displayed equations with Wₖ and E all have finite β proofs. No liveness test is part of the search.

Take the largest j attained infinitely often, and a cutoff beyond every larger maximum. Dovetail over indices above the cutoff for such a witness with j groups. It must be maximal. Find c by search for joins with the prepared representative. Output Wₖ and repeat above both k and c. Every search succeeds. The witness and its c work for the whole class since the split is fixed. Thus (4) excludes equality to any earlier output. The finite constants in this existence result need not be computable from F.

### Iterating a finite witness

At a particular A take m disjoint groups. A literal representative for (2) can now have one vector of letters for each group. On replacing all but one vector by the corresponding A vᵢ in the body, that remaining reading is E. Put the same representative with state vᵢ at every group site of index i. Use a fresh group label for each **word of group choices**, keeping the same label on all occurrences of one choice at the same history. Repeat for n layers. There are mⁿ disjoint groups. For precision, when reading at a word keep the different **state histories** separate as well, by using terminal letters zᵥ indexed by the successive indices i, independently of which group choices carried them. At a leaf use zᵥ applied to the actual state there. All other leaves receive A applied to their own states.

Every such single-word reading gives the same open iterated expression. At depth zero it is z s. At depth n+1 use

    λa.E(s,a,U₁(v₁),…,Uₕ(vₕ)),

where each Uᵢ is the depth n expression with its terminal letters prefixed by i. This follows by induction, using (2) on unchosen branches and substituting into each one-group equation at its free inputs. The all-A evaluation is L(s). At least one letter is needed at each depth. Take a live site and then a live site in its child. Rigid substitution and the live position rule preserve such a choice. These are simultaneous open β readings on a single finite term. We make no claim that all its currently possible routes are live, or that a supplied β-conversion preserves every route backwards.

## 5. How many alternatives the open body must carry

Use (5) and any subset of the classes in §1. We prove (6). We emphasize the test at the open body, since it gives one way to apply the injection theorem without knowing all its fixed points.

First take any finite set of disjoint alternatives on an open reduct of E. For those belonging to a particular A, restore every original input xᵢ by A vᵢ. This gives L(s) with the outer binder. Each of those alternatives gives a group for m(A), and the restored xᵢ positions give **one additional group**. They are disjoint since the alternatives contain no free input. This is the upper bound in (6).

For the reverse bound take a finite family at each of finitely many different A, one full group distinguished at each A. Start with prepared sites throughout, and open the distinguished group of each family. This is a presentation of E. Take one common reduct of all these openings and a prescribed starting reduct of E. At every other group we still have actual disjoint prepared sites, for the following reason.

On a single arm, restore the original xᵢ to the corresponding A vᵢ. The open path lifts without entering any of these fillings. On this restored body follow the remaining groups by §2, so they still give the required equations. The retained sites are present with the same contents on the open arm as well. They were disjoint from the distinguished places. A reduction with the distinguished letters free may copy or erase either kind, but cannot place a distinguished letter inside a retained site since such a site uses only s and a. Nor can a variable leaf contain another site. Consequently the test using the original xᵢ at the endpoint gives these same groups as alternatives. This argument does not require simultaneous liveness tests after changing several inputs.

Sites from different classes cannot properly overlap by protection at this first layer. If two coincide, recovery in §2 gives literal equality of their generic terms. This implies equality of the classes by (5). Thus the remaining families are all disjoint in this **same** reduct of E, giving the lower bound. Taking a single arbitrarily large family covers the case of an infinite summand. This proves (6) also inside any chosen cone.

## 6. From an open bound to a closed injection

Use the pure case (5). Fix a closed label t and k. Write D,U for (7) at that label. Firing k dummy binders, then d, then r yields

    U →* λs a.E(s,a,U v₁,…,U vₕ).

The right side is also a reduct of the displayed implementation of F applied to U. Thus U is fixed. We need information about arbitrary reducts, beyond this one path.

### Pending applications with a label

Start at U s. Until d fires, the application spine has the following form up to work in its components:

    (λu₁…uⱼ d r s a.M) Iʲ D′ t′ s,           0≤j≤k.                         (8)

Here D′ is any reduct of D, t′ any reduct of t, and M any reduct of the defining body under d,r,s,a. The unsupplied u's and r are unused. In that body distinguish each whole d Iᵏ d t vᵢ. With d still bound it is a variable-headed application. There is no reduction in it except within the closed label. It cannot supply a binder. Exterior substitutions do not act on d,s,a or on the closed tag. Thus M is an actual reduct of E with every remaining input xᵢ replaced by a site d Iᵏ d tₚ vᵢ, where tₚ may have advanced independently along this occurrence. The claim holds also at the dead sites and follows by projecting one step at a time. In particular copying the head letter is allowed. Nothing requires D itself to be normal. Its reducts have the full k initial binders and the same description of the body.

Age in (8) is k−j. All spellings of (8) arise by internal reductions and a partial use of the dummies, so have the class of U s. Take all those of age zero as initial. In one parallel round with j>0 the head can spend at most one dummy. At any higher application node the operator is already an application at the start of the round. Inside the components arbitrary parallel work is allowed, as in `before` in the Lean test. With j=0, firing d gives a term

    (λr s a.M′) t′′ s,

with the current operator operand D′′ inserted for d. Each selected child is now literally D′′ Iᵏ D′′ tₚ vᵢ. This is an initial term at vᵢ. In a parallel contraction these children are made **after** the parallel work in the body and operand. No fresh dummy tick is used in that round. Finish just the outer r and s, and prune dead positions. The output is protected since E was protected, the opened body only contracted, and all state occurrences in the inserted syntax are in their vᵢ. Thus §3 applies with K₀=k+1. We have proved that L(s)=U s needs s. For any maximal prepared witness at A=U of finite m(A), we have

    k+1 ≤ c.                                                             (9)

Notice that arbitrary work in t is free. Even if a label has another driver's entire syntax as a subterm this argument uses only the fresh state and first-layer cuts.

### A descent at fixed k

Consider a join from Uₖ(t) s and Uₖ(u) s. At every ordinary reduct of either side we have the following exhaustive list. The number at left is the number of operands on the outer spine before reaching its literal head.

    j+3      the term in (8)
      2      (λr s a.M′) t′′ s
      1      (λs a.M′) s
      0      λa.M′

The bodies in the last three rows may have advanced arbitrarily. Their labels and contents depend on the arm. The last row uses s free, and in the preceding rows the corresponding s is considered in the body under its binder. This list is by one-step inspection. Internal work in (8) is covered above. From the row with two operands, r is still unused even after internal work. On consuming the s binder its operand is the free variable s. These steps leave the same body up to changing a bound variable into that free one. No contraction under the displayed first a can remove its outer λ. At length zero that binder is at the root. A positive spine length before that does not give a further argument to a.

Each last-three-row body, opened under s,a, has a group giving E whose actual sites are **reducts of Uₖ(t) s specialized at their words**, or the analogous property for u. At the instant d fired, the initial terms identified above are such reducts. For each literal child one starts at D Iᵏ D t s, advances both copies of D to that particular D′′ and advances t to tₚ. Then specialize. For all subsequent internal steps use the group rule of §2. After pruning at each stage the equation is still E and every retained child is still a true reduct at the generic state before specialization. In particular we do not need a tag to persist in a specified place inside **every** reduct. A live boundary persists. When a child itself fires d, the new tagged calls are inside that child. This induction includes reductions in either half before d and in every copied child before r or s fires.

Suppose t and u are inequivalent but the two closed solutions agree, of class A. There is then a common reduct at the free state s. Choose one with the fewest syntax nodes. Both arms have the same outer spine length. At length at least two the penultimate operand is still a reduct of the respective original tag. This would give t=u. In the last two rows compare the common body with s,a free, renaming binders first. It gives an actual representative λa.M′ of L(s). Both groups are present. A retained child on either side, being a specialized reduct, is either a closed operator applied to the last state word or is protected with its own first binder. This follows by applying the list again at the generic child state. It needs its state and is not normalizable.

A proper overlap of these **first-layer** positions is impossible by §2. At a coincident position the preceding invariant gives two actual paths and a literal equality, with W the chosen common reduct and C the subterm inspected under its leading binders.

    Uₖ(t) s →* Y(s),      Uₖ(u) s →* Z(s),      C ≡ Y(vᵢ) ≡ Z(vⱼ).

By §2 the words and the two generic spellings are literally the same. Thus these paths give **another common reduct** Y(s) of the same two sources. We claim no reduction from W or C to Y(s). The new common reduct is strictly smaller than W. Indeed the selected position is proper and undoing the substitution at an s leaf removes at least one application. Changing bound names into free names adds no nodes. This works even if a tag has been erased on either path. This contradicts minimality. Hence the groups are disjoint. In particular

    Uₖ(t) = Uₖ(u) = A,      t ≠ u     implies     m(A) ≥ 2.                  (10)

This statement does not assert that every join separates in its first layer. We used a minimum over the full set of joins for this pair.

Now take M finite in (6). Only finitely many pertinent classes have m(A)≥2, and each has finite m(A). For each take one prepared maximal witness and c. Choose k with k+1 greater than all these c. By (9) none of these classes can contain any Uₖ(t). By (10) the map is injective. Equal labels give equal values by congruence. The construction is one closed term on arbitrary closed inputs, once k has been fixed.

## 7. A test with two different updates

Use v₀=a I s and v₁=a K s, indexing by 0,1 here. Use ⟨u,v⟩=λp.p u v with fresh p. Write [u]=λh.h u I. Define

    q = λd z.d d (d d z),               Q = q q,
    j = λd z.d d z (d d z),             J = j j,
    P = λd r b.b (λy h.r (λx g.g h d d [y] [x])),
    R(x,y) = P P [x] [y],
    N(U,V) = Q (R(J⟨U₀,U₁⟩,J⟨V₀,V₁⟩)),
    G = λd s a.N((d d vᵢ)ᵢ,(d d vᵢ)ᵢ),        B = G G,
    E(s,a,x₀,x₁) = N((xᵢ)ᵢ,(B vᵢ)ᵢ),        F = λz s a.E(s,a,z v₀,z v₁).

The two head calculations from B s and F B s both give

    R₁(s) = λa.N((B vᵢ)ᵢ,(B vᵢ)ᵢ)

in two steps. Already under the leading s binder the calculations of B and F B agree, so B is fixed.

We use the [Q chain](nested-arguments.md#6-a-genuinely-nested-binary-example), the [J grammar](refined-arguments.md#7-an-example-in-which-every-input-can-split-again) and the [finite R graph](zero-tests.md#4-exact-bounds-and-a-counterexample). Here are the relevant details, including what changes for open terms. Throughout the parse take s,a and the input letters as allowed free names. Fragments with additional names from surrounding local binders are not closed relative to this list. A zero has no abstraction reduct.

* Q u →² Q (Q u). Reducts are chains with one input. An operator in the chain is Q or a binder λw over a nonempty shorter chain description on w, as obtained by expanding q q. In such a binder the chain body has at least two links when q q first fires. Firing an operator splices its chain without copying or applying the operand. Each link applied to its operand is a zero, by the unending weak head path. The operator itself admits a binder and has no closed zero subterm. Pieces in a chain body involving its local w are open in isolation. Thus with a zero at the input the sole maximal proper relatively closed zero is the immediate argument.
* R exchanges its two inputs in eleven head steps. Its 54 open states have 86 single contractions. In each state the two input letters occur once, never applied. Each proper fragment with no additional free names, other than the two letters, exposes a binder without consulting them. Thus with zero inputs exactly those two are the maximal proper relatively closed zeros in every reduct. The rigorous finite part here is the graph enumeration in the cited test. To pass to changing fillings, mark both inputs in one such state. A step in a marked term keeps that boundary. A crossing would require an applied input and is impossible. A step elsewhere is a graph edge and moves both inputs whole, without capture since the local binders are fresh. Induction gives an actual reduct of each starting input in the two slots, allowing their order to change. Thus one can traverse Q and identify both operands even after internal reductions. A pair inside a J operand always travels as one piece by the same argument at the leaves below.
* J u →² J u (J u). Reducts are binary application trees. Each leaf is H u′, with u′ a reduct of u and H either J or a binder over a tree of at least two leaves on its formal argument. Expanding j j and substituting a tree at its operand preserve this description under all reductions. Every tree and leaf is a zero. At an internal node the immediate operator is a zero, while at a leaf it admits a binder. The tree therefore has an unambiguous parse once its root is given. All leaves have at least one descendant. When a leaf splits its operand is copied intact or after internal work. Here those operands are pairs. Their fields remain independent below the rigid head p inside the pair. In particular a free field can be copied arbitrarily often and all its copies are live, even on naming them separately.

These assertions give (5) and all the hypotheses. In the displayed E the x's are never applied, and the same holds in every reduct. The leading Q chain can grow arbitrarily long before the first left application choice needed inside R. Hence no fixed finite list of paths through applications reaches an input in every reduct. In every cone each live occurrence can be made to split again. In particular no bound on the number of copies is being used.

### The exact alternative count

Expose B vᵢ to R₁(vᵢ) on the background side before starting. This is a cone of E, so by §5 it suffices to use this cone. Each of these two fields starts with a new binder b. Every use of its incoming state is inside a normal piece containing b. This persists under reductions. To see that the state remains needed, apply the price propagation of §3 to the auxiliary expression N((xᵢ)ᵢ,(xᵢ)ᵢ), with B as the fixed point. Use pending terms G′ G′′ s with both halves independently reduced from G, and K₀=1. Before firing d the d d vᵢ are inert as in §6. Firing it gives one group in the auxiliary expression, with children G′′′ G′′′ vᵢ where G′′′ is the current operand after any parallel work. The outer s can be supplied immediately after the round. This is exactly the release rule, with no r. Thus B s needs s and B is among the classes counted. Nonnormality also follows from §2.

In the chosen open cone all s occur within these two kinds of background fields. A site counted by (6) cannot be strictly inside a field, by the proper-subterm exclusion. It cannot be above a whole pair, since it would contain **both** v₀ and v₁ at its s leaves, whereas substitution at a single word forces the very same word at every such leaf. A proper prefix of a pair that includes just one field has its p free in isolation. In particular any fragment of R extending over the marked J input contains a whole pair. Merely finding an abstraction reduct of a fragment would not exclude a site in (3). Thus only individual B fields are possible. Literal recovery forces the indicated word and the generic class B s at each such field, hence class B.

One alternative works. Restore both original letters at B and open both background fields at their letters. This exchanges the sides of R, preserving the open equation. Conversely any alternative must include every field of every pair on the B side. To see this, take a join with E after the required restoration and opening. Use the Q,R parse at the common reduct and then the J parse separately in the two branches. One of the J trees on the E side has **every** leaf equal at its operand to ⟨x₀,x₁⟩. On the other arm the tree obtained by restoring the original inputs has no free xᵢ anywhere. The edited tree must therefore supply the all-letter tree. Any unedited field in any leaf would persist in a descendant pair, still without that free letter. That would rule out the required literal match. This proves that two disjoint alternatives cannot both work.

We have M=1, m(B)=2, and m(A)=1 for every other class counted in (6). To compute an actual c use the prepared root R₂(s) obtained from R₁(s) by replacing its four B vᵢ fields by R₁(vᵢ), in both pairs. The two groups, one per pair, still give E. Each selected generic child is R₁(s) itself. It reaches R₂(s) in two parallel rounds by advancing the four fields together. Thus c=2 is valid with a **prepared target**. Equations (9) and (10) prove that

    λt.U₂(t)

injects all closed β-classes into the fixed classes of this F, with the literal code (7).

## 8. What remains

A finite upper bound on the open count needs a separate argument. A list with changing state as in [Bound arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2b53cdc4/notes/bound-arguments.md) need not have any of the finite parse bounds of §7. Equation (6) does not decide whether infinitely many alternatives give infinitely many classes or concentrate at a single fixed value. The open sum and (9) give a way to exclude all classes with bounded total alternatives before testing tag collisions. [Slow arguments](slow-arguments.md) gives a different test when one class has infinitely many alternatives and also treats periodic labels. General F need not supply even the state structure in (1).
