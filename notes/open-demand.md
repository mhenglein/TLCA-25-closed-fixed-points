# Forced arguments with the terminal variable free

14 December 2026 · [A130](../research/approaches/A130.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7705465458) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7705422635) · [Checks](../reviews/A130.md)

## 1. The open bound

Suppose F has finitely many closed fixed classes modulo β. Put I = λx.x and C = λp q y.y. Start at H(Fⁿ z), with H closed and z fresh. One may omit H. As in [A128](demanded-seeds.md#1-a-test-on-a-finite-computation), follow deterministic weak-head steps, choosing a single path through displayed constructors. On displaying a binder one can enter its body. At a variable other than z one can choose an argument. Stop when the head is z, with any number of arguments. Only paths reaching z are considered.

**For every closed A there is a c ≥ 1 independent of H, n and the path.** Count steps on this path whose active spine starts

    P Q R …,             P =β C,        Q =β A,

where P is the abstraction being applied to Q. The step therefore has at least one more pending argument R. If their number is h, then

    m(m+1) ≤ 4 c h,                   m = max(0,n−2c).                    (1)

All equalities here are **open**. No filling of z is used. Variables retained on entry to a displayed binder are also left free. A may be arbitrary, including a term with no normal form. There are even two fixed inequivalent normal tags such that one of them can be prescribed as the β-class of R in all the counted steps, with the choice between the two depending on the path.

A second result applies at the first z itself. For all sufficiently large n it is impossible that **every pending argument there is syntactically normal and contains no z**. This includes the empty list. There is no restriction on other free variables in these normal arguments. See §6 for what happens to a general stack.

These are necessary conditions. A violation implies countably infinitely many fixed classes. The unrestricted count and the existence of a uniform depth for the fixed tree from below remain open. For example, an iteration that never exposes its input in the tree passes both tests vacuously. The probes, open cutoff equations and a theorem about scores on projected lists are checked in Lean. Using them for actual head histories takes ordinary arguments below.

## 2. A delayed payload

For a fresh variable t define G°(t) on syntax. Keep variables and application, and translate λx.M as t (λx.M°(t)). Rename binders first. The result is normal and cannot start with a binder. Write

    W(t) = t A°(t),           D(t) = t F°(t).

Filling t with I gives W(I) = A and D(I) = F modulo β. Every redex initially in W(I) has as its function an I inserted at a t. In particular, even a redex in the original A must wait for a new contraction. [Shield](../formal/FrontierResearch/OpenDemand/Shield.lean) proves the normal form property and recovery by substitution.

Choose two different closed normal tags d,e of **equal size** and larger than C, W(I) and the fixed parts of the construction below, including D(t). Arbitrarily many fresh binders around two different projections of the same size suffice. With a standing for either tag, put

    Vₐ = λu t. D(t) (t C W(t) a (u u t)),
    Xₐ = I C W(I) a (Vₐ Vₐ I).

The half Vₐ is closed and normal. A block of six head steps at Xₐ gives D(I) Xₐ. These steps contract I C, erase W(I), erase a, apply I to the last argument, contract Vₐ Vₐ and supply I for t. Call the second of these six steps the gate. Its function and first two arguments are exactly C, W(I), a. It still has Vₐ Vₐ I and any exterior arguments pending. At the other five steps the function has fewer than three initial binders before a variable head.

Every closed choice of tag gives a fixed point. Finite count therefore gives X_d = X_e by the [finite range argument](demanded-seeds.md#2-two-unused-arguments). Normality of the tags is needed for tracking the two chosen computations, independently of this collision. See [Program.fixed and collision](../formal/FrontierResearch/OpenDemand/Program.lean).

### The two histories

Start with one designated call of generation zero. A complete block makes one new call of the next generation. Copying preserves generation. Outside the blocks all designated occurrences are complete calls. Only the designated calls and the six steps just specified are special. Other copies of the same syntax need not be special.

Run the two histories up to and including the gate of the first call of generation n. There is a corresponding prefix whenever the open path of §1 exists. Replace a complete call at generation j by Fⁿ⁻ʲ z, omitting its block when j < n. Also erase the inserted identities in D(I), including the one at the root. This gives exactly the open calculation up to the head z.

For detail, keep the inserted identity applications marked. Erasing these wrappers commutes with substitution. On the active head spine an inserted identity contraction leaves the erased term unchanged. An original contraction projects to one contraction, since its abstraction and arguments erase to the corresponding terms. Conversely, before an original head contraction clear the wrappers needed to expose its function. Expand a pending call at the head as needed. Between ordinary steps there are only finitely many of these operations. Removing identity wrappers consumes syntax, and expanding to the finite cutoff supplies only finitely many new layers between contractions. Displayed constructors and the chosen path are then the same. A complete generation n call is treated as z, and its first two special steps are included on the tagged side only. The original terms H, F and A can have their own identity applications. Only the inserted wrappers are erased.

The two tagged histories have the same dates and step positions outside the tags. Use [Lévy's labels](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=3) with the [A128 conventions](demanded-seeds.md#3-projecting-a-prefix-of-a-head-path). Give corresponding nodes the same initial letters outside the tags. All initial dates are zero. A gate of generation g has operator date at least g, and **every redex in its triple C, W(I), a has date at least g**. Indeed the seed Vₐ Vₐ of generation j has date at least j. A successor half was copied with the preceding seed name in a bracket. Applying the resulting t-binder inserts an I with at least the new date everywhere t occurs, even inside the payload. I C passes that date to C. For generation zero the lower bound on internal dates is zero. Putting a complete call into a surrounding term can alter its root label but leaves these interior labels intact.

## 3. A test on three components

Take finite paths from X_d and X_e to a common reduct U. Choose c ≥ 1 as in [A128 §3](demanded-seeds.md#3-projecting-a-prefix-of-a-head-path), bounding the contraction dates along those two paths and the final inherited node dates. Use the paths inside H, which changes neither bound. Each source prefix projects by deleting events to a prefix of the *same* computation from H U. Name the source giving the shorter projected prefix first. Write a for its tag and a′ for the other.

At an event inspect the head abstraction, its argument and the next argument. A missing third component always fails. Use the same target triple

    C, W(I), a

in all computations. Define P(p,q) at the event as follows, with p,q natural numbers.

1. The head abstraction has date at least q.
2. There are reductions of the three components to the literal target triple. Every contraction along the three paths has inherited date at most p.
3. Every redex of the resulting triple has inherited date at least q. Only the three individual terms are inspected. The application of one to another is not part of this test.

The literal targets are unlabelled. Their dates come from the paths being tested. Set the score to the largest r for which some P(p,q) holds with p+r ≤ q and p+r ≤ n, with default zero. A positive score has a witness with **p < n**. A gate of generation g ≤ n in the first trace scores at least g by the empty paths. All special events in the second trace fail because its tag cannot reduce to a and all the other steps have different operator shapes. The same applies to the non-gate special steps on the first side.

### Why ordinary tests agree

At an ordinary event each of the three components on the two sides agrees outside complete designated calls. This includes components containing arbitrarily many such calls. We claim the same test P, for every p and q, on both sides. Merely using β-equality of the calls as in A128 would lose the dates.

Mark the tag occurrences belonging to these calls, including those in the two halves. In an arbitrary reduction a marked tag is still protected until erased. Here are the details of that invariant.

* A seed Vₐ Vₐ has no proper redex. It stays together until its contraction, which exposes a fresh λt with body D(t) (t C W(t) a (Vₐ Vₐ t)). The two halves of the new seed remain together. Occurrences of the tag in a seed are strictly inside that seed.
* The t-binder has its argument I waiting, or a parameter t of an enclosing expansion still waiting for I. Before substitution its uses see a bound variable. Afterwards they see another such variable or I. This statement is preserved by expanding under a binder. Each new seed already has that parameter as its argument. Copying a whole application or substituting through its surroundings preserves this association.
* Outside the seeds, a marked tag is the second argument to t C, with W(t) first. Under an unresolved t it stays there. With I in place of t, the operator can become C, then λq y.y, and only then erase the tag. Reduction in the payload or the remaining arguments does not separate the tag from this application. If the surrounding call or part containing the whole guard is erased, the mark disappears.

These cases apply initially and persist under a step. An exterior contraction copies, substitutes into or erases the indicated forms. In particular substituting for a parameter of an unfinished expansion never inserts an arbitrary function at t. Thus no marked tag can become the **entire** component. The tags themselves are closed and normal.

There is no place for a surviving mark in the targets. Both tags are larger than the first two targets. Equal sizes prevent a proper occurrence inside the last target, and an entire marked target has just been excluded. Therefore all the reductions replay with the designated tags changed, with the same dates and exactly the same unlabelled targets. No contraction uses the inside of a marked tag. Replay in both directions proves the claim. This is why large size compared only with the payload would not suffice for the argument.

## 4. Losing at most c across each projection

For a kept event let P be its test on the source and Q its test on the common computation, where the initial H U has independent letters of date zero. We have

    P(p,q) and q > c   ⇒   Q(p,q−c),
    Q(p,q)             ⇒   P(p+c,q).                                    (2)

For the first implication, each component reduces to its counterpart along the maintained path of A128 §3, using only contractions of date at most c. For each component commute this path with its witness to the target. In the resulting square, the residuals of the witness still have dates at most p and the residuals of the maintained path still have dates at most c. This follows by [Lévy's Proposition 2.1 and parallel moves](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=4), or by iterating the labelled substitution square of A128. Residual copies of a contracted redex keep the name of its abstraction. The two paths to the opposite corner give the same labels.

On the target side the path of residuals of date at most c must be **empty**, since every available redex there has date at least q > c. So the other side reaches the literal target with the same inherited labels. The head name at the original kept event is unchanged along the maintained path. Returning to independent labels of H U lowers dates by at most c and cannot increase them, by [A126 §4](first-uses.md#4-ordered-chains-on-both-sides). The bound applies also to the labels on the newly projected witness. This proves the first implication.

For the reverse implication, use the inherited labels on H U. The dates in the witness increase by at most c, and no lower bound is lost. Prepend the maintained reductions of the three components, each with dates at most c. This proves the second implication. If an event is deleted its head date is at most c, so P(p,q) requires q ≤ c.

Consequently the scores across a kept event differ by at most c in either direction. Pay each common event its score minus c, floored at zero. Its payment is at most the source score and at least that score minus 2c. Deleted events have score at most c. The ordinary scores are identical at corresponding source positions by §3. The [cancellation of A128](demanded-seeds.md#4-counting-by-cancellation) therefore applies with 2c. On the first side the gates include one from each generation 1 through n in order. With h₀ the number of ordinary events of positive score this gives

    (n−2c)₊ ((n−2c)₊ + 1) ≤ 4 c h₀,

where x₊ = max(0,x). See [Reserve.prices](../formal/FrontierResearch/OpenDemand/Reserve.lean) and [Transport.quadratic](../formal/FrontierResearch/OpenDemand/Transport.lean). The latter uses abstract tests satisfying (2) and the stated deletion condition. Their verification for reductions is the ordinary proof above.

## 5. Keeping z free

Consider a counted ordinary event. With all three components still on the tagged side, there is a witness to the literal target triple using only dates **strictly less than n**. Mark its seeds with the generations they already have. In any further reduction a seed of generation j still has date at least j, since copying retains the half interiors, and expanding copies the old abstraction name inside a bracket on each successor half. Thus the witness cannot contract a seed of generation n.

Inside the witness replace every designated seed of generation j by Lₙ₋ⱼ, where

    L₀ = λt.z,
    Lᵣ₊₁ = λt.D(t) (t C W(t) a (Lᵣ t)).

Rename binders to protect z. A contraction at a seed becomes the equality given by one layer of this definition. All other contractions replay because replacement commutes with substitution. No surviving seed fits the literal targets by the size argument in §3. Therefore the changed components are still β-equal to C, W(I), a.

At the beginning of the witness each designated call of generation j has become

    I C W(I) a (Lₙ₋ⱼ I) =β Fⁿ⁻ʲ z.

This holds also at j = n. See [Cut.decode](../formal/FrontierResearch/OpenDemand/Cut.lean). Removing the identity wrappers of §2 is a β-conversion on each component. The event itself survives their removal, because an administrative contraction would have function I and I is not β-equal to C. Distinct surviving steps project to distinct steps, in order. Hence the three components of the actual open step are β-equal to C, A, a. In particular h ≥ h₀, proving (1).

## 6. The last pending arguments

There is a different use of just the **last gate** at generation n, for n > c. Its first four components are

    C, W(I), a, Vₐ Vₐ I.

The fourth component has just one redex, the seed of date at least n. The gate survives projection. None of these four components can change along the maintained path, since every internal redex has date greater than c. Look at the corresponding common event from the other side. It exists because the first projection was the shorter. Its source event there must be ordinary, since the other gate has the wrong normal tag. It precedes the last gate on that source.

The four components at this ordinary event reduce to the displayed ones using only steps of dates at most c. The opposite tag a′ cannot occur even in the fourth target. The only subterm of either half of the size of a′ is a. The pieces outside a were chosen smaller, and any proper ancestor of a is larger. The two tags are different. Thus no opposite seed can survive. Applying §5's cut to this one comparison produces, on the open path, four components β-equal to the displayed ones. The operator is again C, so the event survives removal of wrappers.

Write the final head as z D₁ … Dₖ. The ordinary occurrence lies in the **same** weak-head segment, with exactly k arguments pending after the four components. This follows from projection through the active spine. Erasing identity wrappers preserves the pending list at a surviving contraction. If that list at the earlier ordinary occurrence is E₁,…,Eₖ, we obtain

    Xₐ E₁ … Eₖ =β z D₁ … Dₖ.                                            (3)

Here C W(I) a (Vₐ Vₐ I) has the class of Xₐ. Equation (3) is an equality with z free. In particular at least one Eⱼ must still depend on z. An expression free of z cannot reduce to a head z, and a reduct of the displayed right side keeps that head.

Suppose now all the final Dⱼ are syntactically normal and omit z. The actual pending arguments at the last tagged gate have no designated calls. Otherwise removing wrappers and replacing the complete calls by Fⁿ⁻ʲ z would put a syntactic z in one of the Dⱼ. The remaining arguments differ from the Dⱼ only by designated identity wrappers. Every reduct of such an argument still erases to the same normal term and only contracts wrappers. This follows by induction, since a redex with a non-wrapper abstraction would project to an original redex. In particular no reduct contains an opposite seed, whose function is a half with two leading binders.

The common event consequently has no opposite seed in these pending positions either. Its arguments are z-free. From the opposite side all their antecedents reduce to them within the same date bound c. Apply the cut once more, now also in those arguments. Each Eⱼ is β-equal to a term without z, contradicting (3). This proves the second result. **A stronger version** allows syntactically z-free arguments each having a finite bound on the sizes of its β-reducts. This includes strongly normalizing arguments by finite branching. An arbitrary reduction in a padded argument projects after erasure to a reduction in its original. A contraction of a marked identity wrapper projects to zero steps. A different contraction projects to the same contraction with the marked wrappers erased, by substitution. If an opposite seed ever occurred, its literal self-application would survive wrapper erasure. Its halves are normal, so cannot contain a wrapper redex, and the seed root is not a wrapper. But that self-application alone can grow without bound by repeatedly unfolding its successor seed under binders, leaving the surrounding term untouched. This contradicts the size bound. Mere weak normalizability need not forbid such a subterm.

## 7. Boundaries

* With F = λx.x U and U closed normal, Fⁿ z reaches z with n copies of U still pending. The second result alone excludes finite count, also for U = I. The length test of A128 gives another check even when U diverges.
* A closed constant F never reaches the free terminal at any positive depth. All bounds are then vacuous. A hidden argument of a stuck head can prevent a path from existing at all.
* For n ≤ 2c the quantitative conclusion demands no hits. The second result uses n > c because it follows one matching step instead of summing all the scores.
* At a general final stack (3) still allows the earlier pending arguments to use z. Reaching a β-equivalent spine does not force repetition of a deterministic computation. The [small control of A128](demanded-seeds.md#6-controls-and-boundary) illustrates this distinction.

Can one force repeated **whole** closed calls like the one in (3), with the quantitative bound of (1), at the same places as the counted triples? Even a full obstruction to visible dependence would leave the hidden β-classes to count. [TLCA 25](../research/problem.md) remains open.
