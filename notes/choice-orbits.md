# Choosing programs before the operators

14 December 2026 · [A109](../research/approaches/A109.md) · [Review](../reviews/A109.md) · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138)

Can two fixed classes force many solutions when even all fixed point combinators may agree? We obtain many different **components**, using a single array across operators. A return to the fixed set would be a further assertion. It has a substantial computability consequence.

All terms are closed unless a free variable is shown. Write = for β-conversion. A G-history is a sequence with G sⱼ₊₁ = sⱼ. A periodic element x has Gᵐ x = x for some m > 0. A periodic history has periodic entries. Two inputs meet if their forward orbits intersect, with possibly different times. A value settles under F if some forward iterate is fixed by F, allowing time zero.

## 1. One array for different operators

Fix a relation R of protected inequalities. As in [C030](../research/claims/C030.md), suppose a computably enumerable (c.e.) test contains R, is stable under β in each argument and never accepts an equal pair. Any finite set of true inequalities works.

There are closed programs Yᵢⱼ with the following properties.

* With f free, Yᵢⱼ f = f (Yᵢ,ⱼ₊₁ f). Each exposes arbitrarily many such unary heads.
* After choosing the array, choose **any** sequence of operators Fᵢ and periodic Fᵢ-histories wᵢ. In the least closed applicative congruence containing β and the equations

      Yᵢⱼ Fᵢ = wᵢⱼ     for all i,j,

  every pair in R remains distinct. These equations are additional hypotheses only.
* For the same array one may also protect any a ≠ b by using only rows i ≥ 1 + code(a b), with the [syntax code of C030](../research/claims/C030.md). The later operators and assignments remain unrestricted.

The array may depend on R. No effectivity of the entire array or the assignments is assumed. There is one operator per row. The history law itself holds in β at every operator. A cell need not give a fixed point.

[Rows.together](../formal/FrontierResearch/ChoiceOrbits/Rows.lean) proves this. Two consequences in pure β illustrate the quantifier order.

**Two observers.** Given A ≠ B, one array works for every pair of distinct rows i,k, every j,l and every F,G,H,K. Suppose H x = A for some F-periodic x, and K y = B for some G-periodic y. Then

    H (Yᵢⱼ F) ≠ K (Yₖₗ G).

Indeed, protect (A,B) and assign x and y at those positions. Each periodic cycle can be extended backwards by running around it. Agreement of the actual answers would collapse A and B. This argument fails on one row, as F = G = H = K = I with j = l shows.

In particular take arbitrary F fixing A, arbitrary G fixing B and arbitrary powers of these two operators as observers. Even those outputs stay distinct across rows. With F = G this gives infinitely many components for **every** operator fixing A and B using the same programs. Compare [C015](../research/claims/C015.md) and [A034](../research/approaches/A034.md).

**Finite fixed set.** For a given F with finitely many fixed classes protect all its unequal fixed pairs, using [finiteTest](../formal/FrontierResearch/Equations.lean#L234). For any i,j,G,H, if G-periodic x and y give two different F-fixed outputs H x and H y, then H (Yᵢⱼ G) never settles under F. Otherwise in the alternative assignments at that position apply the same settling iterate to both sides. The actual fixed answer must agree in β with each of the two outputs. The proof also works if the alternatives first need to settle, by postcomposing H with a common sufficient power. No assertion excludes a proper period.

The [Lean consequences](../formal/FrontierResearch/ChoiceOrbits/Main.lean) use [Separation.place, apart and settled](../formal/FrontierResearch/ChoiceOrbits/Separation.lean). All operators and positions in these tests can be chosen after the array.

## 2. An exact test for assignable equations

Fix any G. A request is an equation H s₀ = t on the start of one G-history. Consider any c.e. family of requests, including the empty family. Each row may independently take one listed request. Use the following condition on each listed (H,t).

    For every n ≥ 0 there is b with H (Gⁿ b) = t.                     (1)

The witnesses need not fit together. Nor is t required to be G-periodic. Take G = Ω, H = I and R(a) = D D a for D = λd a.Ω(d d (succ a)), using Church successor. Then R(0) = Gⁿ R(n) for every n. By [the same-time test](closed-choices.md#carrying-an-argument-around-the-recursion) it has no positive period, since distinct Church numerals never agree after equal numbers of successor steps.

**Criterion.** Condition (1) for all requests is equivalent to the following statement. For every detectable relation R as in §1, there is an array of G-histories protecting R against every finite initial block of requests. On the sufficient side we can start an additional detectable relation at each row, with no uniform enumeration of the sequence required.

The [Lean statement](../formal/FrontierResearch/ChoiceOrbits/Criterion.lean) packs each finite block into one equation of nested Church pairs with a common tail I. Projections and congruence give the same theory as the separate equations. It uses [Requests](../formal/FrontierResearch/ChoiceOrbits/Scan.lean) with a total certificate verifier and syntax builders in the repository's finite tree language. The general c.e. version follows by the ordinary argument in §4. If any request exists, unused intermediate rows can be filled arbitrarily. Every derivation from infinitely many assignments uses only finitely many. For an empty list the only permitted block has length zero.

**Necessity.** If (1) fails at n, use as R all (H (Gⁿ b),t) for closed b. All pairs differ. Enumerating the β-closure in the two coordinates gives a test. Any history violates the requirement with just this request, by taking b = sₙ. In Lean [miss](../formal/FrontierResearch/ChoiceOrbits/Criterion.lean#L49) uses a slightly larger test allowing a common observer before checking for these two outputs.

**Sufficiency in Lean.** At one row take a current test P of forbidden pairs. For a proposed start u and one remaining equation x = y, look for a listed request whose addition H u = t together with x = y proves a forbidden equality. The search uses finite derivations. It is stable in x and y separately.

Choose a term Z such that no added equation Z = b proves a forbidden equality, by [Equations.protect](../formal/FrontierResearch/Equations.lean). Use the history search of [C015](../research/claims/C015.md) with this Z as fallback and initially x = y = I. A first success after n steps gives u = Gⁿ Z. By (1), adjoining just Z = b for a suitable b would suffice to prove the forbidden equality, impossible. Thus we have a history for which the search fails with the trivial remaining equation. Consequently the search on x,y itself rejects every β-equal pair. Carry it into the next row together with that row's fresh test. A violation on a finite block would move along the block to an accepted equal pair. See [Delay.advance and schedule](../formal/FrontierResearch/ChoiceOrbits/Delay.lean) and [Criterion.noBlock](../formal/FrontierResearch/ChoiceOrbits/Criterion.lean).

The same reasoning permits finitely many simultaneous equations on one start by packing both sides. The witness b must serve **all** those equations at once. For G = I the two requests I s₀ = A and I s₀ = B pass separately. They cannot form one request if A ≠ B.

## 3. Recovering every position

Write p,q for the two Church projections and put

    step(F) t = ⟨F(p t),t⟩,      roll u = λf.step(f) (u f).

Use §2 with G = roll and the requests s₀ F = t over all F and all step(F)-periodic t. The [Bridge](../formal/FrontierResearch/ChoiceOrbits/Bridge.lean) enumerates period certificates and uses a constant function returning a depth-n preimage of t. This works by the β identity

    (rollⁿ b) F = step(F)ⁿ (b F).

For each row put Yⱼ = λf.p(sⱼ f). The [open unfolding and productivity proofs](../formal/FrontierResearch/ChoiceOrbits/Stream.lean) use the history law before any assignment.

Given a periodic F-history w, [pack](../formal/FrontierResearch/PeriodicRows.lean) supplies a periodic t with p t = w₀. At the next position take a periodic predecessor v of t under step(F). Inside the extended theory, applying q to the current equation gives s₁ F = v. In original β both p v and w₁ are F-periodic and have the same F-image. On periodic elements F cancels by using a common positive period. Hence p v = w₁. Iterate to recover every position. This cancellation occurs only in β. [Rows.oneRow and block](../formal/FrontierResearch/ChoiceOrbits/Rows.lean) combine this step with finite support of a proof. The suffix requirements are those of C030, taking the relation at a positive index to be the corresponding single pair if unequal and empty otherwise.

**A variant for several operators in one row** (ordinary proof). Allow a c.e. family of finite tables (Fₗ,jₗ,tₗ) prescribing Yⱼₗ Fₗ = tₗ. For each table the exact condition for protection against every detectable R is

    ∀ n ≥ max jₗ, ∃ B, ∀ l,   Fₗ^(n−jₗ) (B Fₗ) = tₗ.                 (2)

Use max ∅ = 0. For sufficiency form one request on the stored start, packing together p(q^(jₗ)(s₀ Fₗ)) for the indicated positions, with the corresponding tuple of targets. On rollⁿ b this observation is Fₗ^(n−jₗ) (p(b Fₗ)) when n ≥ jₗ. Choose b = λf.⟨B f,I⟩. For a smaller n use a witness at a larger depth and apply the excess roll steps. The history equations recover the requested values by repeated q. For necessity protect the pair of tuples consisting of the left sides of (2) and the targets for each B at a failed depth. Projection proves inequality. Taking B = Yₙ contradicts protection. This argument needs only the history law at the closed operators.

In particular one periodic history per operator is compatible across several operators whenever one B₀ gives all the prescribed starts. For a finite table take a common positive period h and B = λf.fʳ(B₀ f) with n+r divisible by h. At each requested position the answer is Fₗ^(n+r) of that entry, as required. Repetition of an operator with inconsistent requests is a real obstruction. For I every position in the row already agrees.

## 4. An exact boundary for oracle searches

The rest of the note gives ordinary proofs. Fix an effective enumeration φₑ of partial computable unary functions with the usual parameter theorem. A total d is diagonally noncomputable (DNC) if d(e) ≠ φₑ(e) whenever the latter is defined. Use one oracle U.

**Theorem.** The following are equivalent.

1. U computes no DNC function.
2. The sufficiency in §2 holds for all G even for request families and relations of true inequalities enumerable relative to U. Each suffix can have its own such relation.
3. For every relation of true inequalities enumerable relative to U, one I-history protects it against assigning any Church numeral to its start.

The enumeration of the inequality relation can use raw syntax. Saturating both coordinates by β is also allowed. The array is existential. In particular its syntax need not be uniformly available from U.

**1 implies 2.** Suppose a finite prefix of rows has been chosen. Maintain that for each active suffix and every legal choice of requests there, the resulting congruence proves no pair in the corresponding relation. Include the suffix starting at the new row with its prescribed relation. Before its first assignment it is safe by truth of its inequalities.

For each e prepare closed syntax sᵉⱼ, uniformly in e,j, as follows. At position j test whether φₑ(e) has halted within j steps.

* If no, return syntax for G sᵉⱼ₊₁.
* If yes, decode its answer as a literal pair of closed terms H,t. Search for b with H (Gʲ b) = t and return b on success.

Use the [A019 totalizer and recursion theorem](../research/approaches/A019.md#a-general-waiting-argument) as in [A034 §2](../research/approaches/A034.md#2-how-to-choose-an-arbitrary-terminal-map). This gives the syntax without executing the search and gives β-conversion to each returned answer. The programs never consult U. Invalid codes need no guarantee. If φₑ(e) diverges we have a history. If its answer codes a permitted request, (1) makes the search terminate at the first detecting j, including j = 0. The earlier returns give H sᵉ₀ = t in β.

Assume no divergent e gives a safe new row. Compute d(e) with U by racing two searches.

* If φₑ(e) returns a, output a+1.
* Look for a violation after appending a request H sᵉ₀ = t. Enumerate the active suffix, earlier requests on it, new request, forbidden pair and a finite congruence proof. On a hit return the code of **H,t**.

Break ties deterministically. The finite prefix and finitely many oracle enumeration indices can be built into the search. It uses the written candidate sᵉ₀ and needs no proof that this candidate begins a history. A violation omitting the new row is impossible by the invariant. On divergence the second search must succeed by assumption. Thus d is total. In the second case, if φₑ(e) ever returned this same code, the new equation would already hold in β. The finite proof would then contradict the previous invariant, even if the equality became known only later. So d is DNC, impossible. Choose a divergent e that works. Repeating this existential step gives the array, with finite support handling the limit. In particular the nonuniform singletons for the syntax cutoffs in §1 pose no problem.

**2 implies 3.** Use H = I and all numeral targets. They satisfy (1).

**3 implies 1.** Suppose U computes d as above. From z obtain an index c(z) of a program ignoring its argument and searching for k with z = numeral(k). Distinct numerals have different normal forms. The U-enumerable relation

    { (z, numeral(d(c(z)))) | z closed }

contains only true inequalities. No first row survives the request with z its own start and the indicated numeral as target. This also defeats §1 with only the first operator I and constant histories of numerals.

Thus the oracle threshold is sharp for a theorem uniform in the allowed relations. The single relation of unequal F-fixed pairs may behave differently.

## 5. What a successful return would imply

Call the following statement Return(F), as in [Main.Returns](../formal/FrontierResearch/ChoiceOrbits/Main.lean). For **every** array satisfying the open laws, productivity and the suffix cutoffs of §1, there are i,j,G,H and G-periodic x,y such that

    H x and H y are distinct F-fixed classes, and H (Yᵢⱼ G) settles under F.      (3)

The cutoff condition here only concerns individual pairs from their syntax bounds. It makes no demand for initial protection of any particular relation R. [A073](../research/approaches/A073.md)'s sufficient hypothesis implies Return(F) by taking G = I. Every input is then periodic. We have no converse. If periodicity were dropped, G constant at one fixed point, H = I and the two fixed inputs would give (3) trivially.

**Theorem.** Return(F) implies that β-equality on the closed fixed terms of F is Turing complete. In particular these terms represent infinitely many classes.

Enumerate the closed F-fixed terms effectively as p₀,p₁,… using all finite conversion proofs, allowing repetitions. One can fill invalid codes with Θ F. Put E = { (i,j) | pᵢ = pⱼ }. Every oracle question here concerns certified fixed terms. E is c.e. and an E-oracle enumerates all true inequalities among fixed terms. If E computed no DNC function, §§3–4 would supply the array of §1 with precisely these inequalities protected from the outset, as well as the cutoffs. The last argument of §1 would contradict (3). Thus E computes a DNC function.

Here is the short completeness argument, a form of [Arslanov's criterion](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=8). Suppose d is DNC computed from E. Approximate by dₛ using s steps of the computation with the stage-s enumeration Eₛ in place of E. Let Kₛ enumerate the halting set K. Given n, compute an index h(n) of a program on x returning the first defined dₛ(x) at a stage with n in Kₛ. With E, compute d(h(n)) and find a stage s₀ after all positive answers in its finite oracle trace have appeared and there has been enough time to run it. At all later stages dₛ(h(n)) is defined and correct. If n entered K after s₀, its program on h(n) would give d(h(n)), impossible. Hence n is in K iff it is in Kₛ₀. This proves the reduction. Finiteness would instead make E computable, by fixing a finite representative list and searching for equality to one member for each input.

No converse from completeness to (3) has been established here. In particular, the construction in §4 defeating the general oracle theorem chooses the forbidden relation freely.

## 6. When the alternatives are recognizable

There is a stronger conclusion if a fixed c.e. test certifies the two different alternatives. This section gives an ordinary result. Suppose (3) always holds with (H x,H y) accepted by one c.e. β-stable relation D of unequal fixed pairs. The actual settled output need not belong to either alternative class.

**Removing the cutoff hypothesis.** Every individual row of closed programs with the open law then has such a witness. The positive test on a row enumerates the data in (3), the certificates for D, both periods, the settling time and the fixedness proof. It reads only applications of row entries.

Suppose a row b fails this test. We build a cutoff array entirely failing it. At each new row use the ordinary finite-prefix construction of §4, now with no oracle. Construct Yₙ by the A019 totalizer so that at stage n it tries bounded checks, and ordinarily returns λf.f(Yₙ₊₁ f). On a first hit it does one of the following.

* A positive test on the current row has succeeded at j ≤ n. Return a program taking the same values as bₙ on all closed inputs. The earlier ordinary returns give Yⱼ G = bⱼ G. This contradicts failure on b.
* A forbidden collapse is certified on a suffix using periodic histories, with positions used on the new row at most n. Return K wₙ for that row's proposed history w, where K u v = u. All the used equations on the new row now hold in β. The earlier invariant excludes the proof.

For the first choice one need only hardcode b₀. Search for a reduct of b₀ f of the form fⁿ t with fresh f. Confluence and the open laws give such a reduct and t = bₙ f by cancellation at the variable. Return λf.t. For the second choice use finite periodic prefixes, certifying the adjacent history equations and positive periods. Each prefix extends around the last cycle. Require the new prefix through n or compute the missing terms from a certified period of the last used entry. Use the latter convention with fixed certificates so that bounded checks eventually cover every finite violation. If the new row is unused, there is already a contradiction on the previous suffix. Earlier rows each have computable syntax from the construction. In both searches the actual expressions Yⱼ are available without running their programs. A deterministic fair schedule therefore has no hit. Repeating this gives the claimed contradiction.

**Simultaneous coding.** For any disjoint c.e. sets P,Q there is a computable sequence of certified F-fixed triples Zₑ,Aₑ,Bₑ with (Aₑ,Bₑ) in D and

    Zₑ = Aₑ  iff  e ∈ P,                 Zₑ = Bₑ  iff  e ∈ Q.

Given e, use the same delayed ordinary returns until finding the first witness for this row. A witness must appear, since otherwise the open law would hold and the preceding result would apply. Keep the first witness, writing Aₑ = H x, Bₑ = H y and Zₑ = Fᵐ(H (Yⱼ G)) for its certified fixed output. After this, a command at any n ≥ j can force either equality by returning K (Gʳ x) or K (Gʳ y), with n−j+r a multiple of the relevant period. The earlier returns give the required result at j and the alternative is fixed.

Command x on entry in P and y on entry in Q, remembering earlier entries. Until either signal, command the opposite endpoint on discovering an equality of Zₑ to either endpoint. That command contradicts the certified difference, so can never occur. Ties give priority to the external signal. The initial witness search is an ordinary computation on the constructed syntax and always terminates, regardless of which commands occur. This proves both equivalences. Taking P the halting set and Q empty gives many-one completeness. Here the endpoints may vary with e.

## 7. The unresolved step

The independent periodic assignments do not supply solutions of the original fixed equation. In [A108](closed-choices.md) even whole fixed components may be invisible to productive choices. A useful next test is whether two distinct F-fixed classes force (3) on every cutoff array **without** a prescribed positive certificate for the different alternatives. That would already rule out every nontrivial finite count. [Q001](../research/questions/Q001.md) remains open.
