# What a long iterate forces at any comparison

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7735312193) · [Open version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7735388049) · [Blocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7735583085) · [Checks](../reviews/replication-rate.md)

Let F be a closed untyped λ-term, with equality by β throughout. Suppose F has finitely many closed fixed classes and at least two. Write d(S,T) for the least number of parallel rounds from S to a common reduct with T, charging nothing on the T side. Write D for one complete development, contracting all redexes present at the start, inside first.

**Then d(A,Fⁿ A) tends to infinity at every fixed point A.** This holds for all representatives, with an effective bound on n at each price. No fixed point can satisfy Fⁱ A →* A for even one positive i. More generally, at any fixed budget on the S side only boundedly many depths n can occur in

    S →* W ←* H[Fⁿ X].

Only a bound on the syntax size of S is needed. The observer H and input X can both change with n. H must vary on the image of every power of F. X can be **any** closed class in the image of every power, in particular every periodic point. There are versions with a free input and with arbitrary closed terms having no abstraction reduct. All conclusions apply even if the computation never asks for the input.

The same proof gives an obstruction to computable separation. We need just **one collision between two different normal tags** in the [bare call family](changing-arguments.md#2-a-whole-recursive-call-with-normal-halves). Failure of the bound for any varying H's and allowed inputs forces different fixed classes which every computable β-invariant classifier total on the fixed promise labels alike.

The price bound comes from a stronger conclusion. After a fixed number of developments of H[Fⁿ X] there are at least linearly many disjoint groups of specific recursive calls. Their number then doubles at fixed intervals. At all but possibly one fixed class for the identity observer we can change the answer by replacing **any one group** with the same other fixed input. The earlier results [A137](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear) and [the group test](duplication-groups.md#2-the-exact-test-for-repeated-copies) allow arbitrary waiting for each prescribed multiplicity. The [head test](changing-arguments.md#3-exact-test) requires a path to the input. The present bound is uniform and does not require head access. These are ordinary proofs, with the parallel comparison step checked in Lean. [TLCA 25](../research/problem.md) remains open.

## 1. Calls and two ways to use the input

As in [the bare construction](changing-arguments.md#2-a-whole-recursive-call-with-normal-halves), take normal closed Q with Q I →* F, I = λx.x. Use fresh binders and set

    L = λd q a v w b.q I       Pₜ = λx.x L Q t (x x)       Uₜ = Pₜ Pₜ.

For every closed t the first contraction gives Pₜ L Q t Uₜ, which reduces to F Uₜ. Thus Uₜ is fixed. For closed normal t a marked Uₜ can only contract at its root. Mark its single successor Uₜ, increasing generation by one. Ordinary exterior steps copy or erase marks by substitution. No application with operator a marked call can contract at that application until the call unfolds. This accounting applies under binders too.

Assume Uₜ = Uᵤ = V for distinct closed normal t,u. Let R be a common reduct, c ≥ 1 a bound on parallel rounds to R from either side. Following the two initial marks separately gives two disjoint sets of sites in R, since the calls are different redexes with no proper redexes. Other literal calls need no mark. Use p ≥ 1 at least the largest generation on the two finite paths. Replace the marked calls of generation g at the endpoint by Fᵖ⁻ᵍ x on the first side and Fᵖ⁻ᵍ y on the second, simultaneously, giving M(x,y). Then openly

    M(x,V) = Fᵖ x = M(V,x).                                             (1)

Indeed on either path the replacements respect a marked contraction by β, as Pₜ L Q t w →* F w and likewise for u. The other steps respect substitution. Filling the opposite group with the fixed value V restores every call there up to β. Use the literal Uₜ for V unless otherwise specified.

For a set of marked sites in a term T, call the group **live** if no reduction erases all its descendants under these rules. Write T[w] for replacing this group alone, leaving all other syntax unchanged. Then

    the group is live  iff  T[Fᵏ y] needs y for every k ≥ 0,              (2)

where need means no reduct omits the fresh y. Equivalently there is no y-free representative by confluence. If the group vanishes, cut at the largest generation on that path as above. Conversely unfold each member k times to Fᵏ of its successor, then replay any erasure of y on the open term with the corresponding closed successors substituted. Occurrences of y can be given different successors, since a reduction of an open term never contracts a redex supplied by y. Residuals of a live group stay live by concatenation.

Every finite live group contains an individually live site. Otherwise give its sites separate names yᵢ. On each of the individual erasing paths track *all* the sites. Cut with one common k above all their generations. This gives representatives of the same term with the separate Fᵏ yᵢ inserted, the i-th representative omitting yᵢ. Join this finite family by confluence. The resulting term omits all names. Identifying the names contradicts (2).

## 2. One group per block, at a uniform price

A closed context H, with one input name allowed any finite number of times, **varies** if for every j the map X ↦ H[Fʲ X] takes at least two classes on closed arguments. Let D₁ be the intersection of the images of all powers of F on closed classes. Use any of the following inputs X.

1. An arbitrary representative of any class in D₁.
2. A fresh variable z.
3. Any closed term with no abstraction reduct.

Consider H[Fⁿ X]. There are q = ⌊n/p⌋ consecutive blocks of p layers, counted from outside, with the remaining layers in the core. Write K[w] = H[Fʲ w] for the context outside one block and P = Fⁿ⁻ʲ⁻ᵖ X for its inner input. We need one of the two lines

    K[M(P,Fᵏ y)]       or       K[M(Fᵏ y,P)]                            (3)

to need y for **all** k.

In case 1, P belongs to D₁. If both lines fail, enlarge the two failing exponents to a common k by substitution. Write P = Fᵏ b. The term K[M(Fᵏ x,Fᵏ y)] has a closed representative when x alone is set to b and also when y alone is set to b. [Perpendicularity](../formal/FrontierResearch/Recurrence.lean#L217), used as in [A137 §2](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear), says that all closed fillings give one class. Fill y by V and apply (1). This contradicts variation.

In case 2, put P = Fʳ z. Failure in both orders lets us enlarge **all** the exponents to a common k, including r. The resulting K[M(Fᵏ z,Fᵏ y)] could lose either variable, hence both by confluence. Again use (1). Here it even suffices that H[Fⁱ z] needs z at every i. The same argument works in case 3 by lifting any purported erasure of y back to case 2. Tag the occurrences supplied for z. Each whole tagged term remains without an abstraction reduct, so exterior steps replay on z and interior steps can be omitted. No y occurs in the supplied terms.

For each of the two lines in (1) take an open common reduct J(x) with Fᵖ x. Mark the residuals from all uses of the V argument on the M side, starting them at generation zero there. Take a to bound the rounds **from Fᵖ x** for both joins. At every block choose the J corresponding to (3). Substitute these templates into one another and then into H. There is a reduction to this expression from H[Fⁿ X] in at most a rounds, independent of n and H. Pad shorter paths by idle rounds. Parallel substitution works at every round, including when an outer layer duplicates its argument.

All copies from any one block form a group. They are disjoint from the other groups since the marks are closed calls containing no input variable. To see that one group is live, suppose all its descendants disappear. Start just this block at M(x,V) or its reverse, and follow its join to J inside every copy. Include the later erasing path. Cut at a common depth k from the start of that join. The exterior templates still equal their original Fᵖ contexts **openly**, and the inner argument equals P. Thus we get a y-free representative on the chosen line (3). This also rules out absence of the group from the start, even if an outer template were to drop its input.

## 3. Doubling, including genuine changes of value

At a stage with disjoint live groups replace **all their sites** by R, using the actual path for the color at each site. This costs at most c rounds in total. For each old group put all descendants from the t side of its R's together and all descendants from the u side together. This gives two disjoint live groups.

Indeed to justify the t group, first imagine changing the labels of the old group all to t. By (2) this preserves its liveness. Changes to labels of other groups would also preserve it by the collision and congruence. Reduce from this new term to the very same endpoint, using the t path in each tested position. Its residuals are live. Repeat the argument for u. The recolorings are used only to prove properties of the endpoint. Neither is charged as a reduction.

There is a more specific reading. Change all sites in one group to the same actual fixed term Y. The β-class obtained this way is preserved in the group's residuals under every reduction. At a marked step this uses Y = F Y, with no bound on the cost of that equation. Thus both new groups separately inherit the old test at **every** fixed Y. Recoloring the tested group does not change the test, and recoloring any other group respects it by congruence. A test changing the answer implies liveness. This does not assert anything about changing several groups at once.

Here are choices making the tests effective. Use the identity as observer unless specified.

* At V each group of §2, in either orientation, gives Y for every fixed Y, by (1). This remains true with H outside, giving H[Y]. The same conclusion holds on the free input z after setting z = V. On the literal core V = Uₜ one may count a further group consisting of its copies, since changing that core alone gives the same test.
* At any fixed A, replacing one block group by a fixed B gives Fʲ M(A,B) in one orientation and Fʲ M(B,A) in the other. This follows by reading the marked join back to its start and using the open equations on all other layers. For distinct fixed A,B the forward orbit of M(A,B) can never meet **both** A and B. If it misses A, choose the first orientation at A in every block, with the same change to B. If it misses B, choose the second at B, changing to A. Thus **with at most one exception among all fixed classes**, each class admits a single different fixed input and a single orientation changing the answer in every block at every n. This uses no enumeration of the fixed set. It does not say the new answer itself is fixed.
* In particular when there are exactly two classes V and A, dropping all these changes at A would require both mixed orbits to reach A. Here this happens automatically on fixed substitutions, by (1). Even then §2 forces live groups at A. The test for a free bottom after finite unfolding is stronger than testing actual fixed substitutions for constancy in this case.

## 4. Comparison costs

Suppose d(S,H[Fⁿ X]) ≤ b under §2. Then for every m ≥ 0 **every reduct** of

    D^(b+a+mc)(S)

has at least ⌊n/p⌋·2ᵐ disjoint live groups as above, and hence that many individually live sites. For m positive, at least half that many sites are of each specified color. In the cases with tests of §3 the groups still pass those tests. Individual sites need not pass them.

To see this, denote one parallel round by ⇒. The [triangle property](../formal/FrontierResearch/FastestPoint/Development.lean#L43) gives T ⇒ W implies W ⇒ D(T), hence D(T) ⇒ D(W). By induction if T ⇒ᵏ W then W →* Dᵏ(T). Equivalently

    d(S,T) ≤ b    iff    T →* Dᵇ(S).

Now H[Fⁿ X] reaches the m-th doubling stage in a+mc rounds. Chain this comparison with the given one using the [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean#L55). Thus the stage reduces to D^(b+a+mc)(S). The persistence claims apply. In particular, counting syntax nodes,

    n < p (1 + |D^(b+a)(S)|).                                            (4)

All constants p,a,c are obtainable from the collision by positive search. Under finite count the two particular normal tags I and λx y.x suffice by the [finite range argument](demanded-seeds.md#2-two-unused-arguments) for the closed map λt.Uₜ. Conversely failure of (4) for every p,a precludes even this one collision. Then the map has infinite range, and composing it with any computable invariant total on promised fixed inputs gives a total computable invariant of all closed arguments. This is constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). In particular the two different outputs are inseparable.

Uniformly for S of bounded size one can weaken (4) to b ≥ log* n − O(1), counting base-two logarithms down to 1. Indeed |D(T)| ≤ 2^|T| by induction. For a redex use the product of the two developed sizes as a bound on substitution into the body. The tower bound follows by iteration, absorbing fixed factors and the fixed starting height into the additive constant. In particular for a periodic A take S = A and H empty. Even along returns d(A,Fⁿ A) tends to infinity, since a second fixed point makes the identity vary. A forward return Fⁱ A →* A would give price zero at all multiples by substitution. These conclusions say nothing positive about the infimum of d(A,Fⁿ A)/n. See [the rate-zero example](binary-spellings.md#3-one-list-for-every-short-return).

## 5. Why replication alone does not settle the count

Take Ω = (λx.x x)(λx.x x) and put

    J = λx.Ω (x x) (x x)      B = J J       F = λz.Ω B z
    P = λx.Ω B (x x)          A = P P.

Both B and A are fixed. Every reduct of B is a finite binary tree with leaves B and branches Ω l r. Every reduct of A has a right spine of such branches ending at an application of two reducts of P. Each reduct of P has closed first field after Ω in its body, unlike J. The terminal redex cannot agree with a branch or B. Thus A ≠ B by confluence. In fact the closed function t ↦ G G t, G = λx t.Ω B (x x t), injects all closed classes into Fix(F). One can use [the argument carried around the recursion](closed-choices.md#carrying-an-argument-around-the-recursion) with zero Ω B and g = I. Reducing I t in the body under both binders gives G.

After m ≥ 1 complete developments of Fⁿ B there are exactly (n+1)·2ᵐ literal B leaves in the rigid tree. Each of the n copies of B in F and the one innermost B produces 2ᵐ leaves. Every further reduction preserves or increases the count. Replacing any single leaf by A changes the result by cancellation down the rigid path to that leaf. For instance at n = 0 and m = 1 changing the left leaf gives Ω A B, different from A whose first field is B. Also d(B,Fⁿ B) = n. For the upper bound expand the rightmost leaf n times and contract the wrappers on the other side. For the lower bound Dᵏ(B) has right depth k. A reduct of Fⁿ B with the rigid tree shape must consume all n wrappers along the right spine, giving depth at least n. Thus even fast replication of genuinely changeable fixed terms together with growing return costs is compatible with an infinite fixed set. The example does not have the required literal bare calls in the tree.

Conversely, the [two paths at a constant operator](../reviews/changing-arguments.md#a-genuine-collision-with-inactive-leaves) double the number of literal marked calls with no surviving group. Variation was essential. Contracting a chain of any number of identities in one parallel round also illustrates why no subtraction of independent delays is available here.

**Next question.** Can a finite exhaustive family with two distinct answers force a bounded comparison on the S side at unbounded depths, perhaps with varying observers or different periodic inputs? Neither choosing a β-equivalent output from a finite list nor a zero asymptotic rate supplies that uniform bound.
