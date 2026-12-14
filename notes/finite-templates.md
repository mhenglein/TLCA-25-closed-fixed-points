# No finite list of programs can guarantee a third fixed class

14 December 2026 · [A110](../research/approaches/A110.md) · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7697020359) · [Review](../reviews/A110.md)

## 1. The result

A proposed answer can be any closed program p applied to the three actual terms F,A,B. The program need not satisfy an open fixed point law or any other requirement. Write p° = p f a b for its application to three different fresh variables, and p* = p F A B. All equalities are β-conversions except where a separate test relation is specified.

**Theorem.** For every finite list of such programs there are closed F,A,B with A and B distinct fixed points of F, and infinitely many other fixed classes, satisfying this rule for every listed p.

* If p° = fᵏ b for some k ≥ 0, then p* = B.
* Otherwise F p* = A.

Thus **any periodic point** among Fⁿ p* for n ≥ 0 belongs to A or B. Indeed the positive iterates of a guess in the second case are all A. A positive period of that guess already puts it in A. Empty lists, wrong guesses and nonnormal terms are allowed.

[Main.portfolio and Main.defeat](../formal/FrontierResearch/FiniteTemplates/Main.lean) prove these statements. The triple can depend on the entire finite list. This improves the restricted template test of [A052](../research/approaches/A052.md) for a finite selection. It gives no defeating triple for an unrestricted algorithm choosing its programs from the **syntax** of the supplied triple. That distinction matters even for the construction in this note.

## 2. Two exceptions and a fresh index

Put Ω = (λx.x x)(λx.x x), τᵢ = λx.xⁱ x and Zᵢ = Ω τᵢ. These are rigid under parallel reduction, including the self-contraction of Ω. Each Zᵢ lacks an abstraction reduct. For an open term t with free variables among f,a,b distinguish the following forms, up to β.

    High(t)       t = fᵏ b               for some k ≥ 0
    Badᵢ(t)       t = fᵏ (Zᵢ v)          for some k ≥ 0 and some v.

Call t safe for i when neither condition holds. This includes a and I. Safety passes through β and from f u to u. A single t can be bad for at most one i. Cancel matching unary f heads by confluence. An unmatched f head cannot agree with Zᵢ, and two Z heads force equality of their normal tags. Consequently a common i avoiding all bad forms exists for every finite list. This choice does not use a bound on reductions. See [Guard.unique and fresh](../formal/FrontierResearch/FiniteTemplates/Guard.lean).

Fix such an i and write Z for Zᵢ. The non-high part of a finite list can be taken as a finite list, without claiming we can compute it from the original one. More generally we can supply any c.e. collection of safe programs, meaning safety of p°. The collection determines what we force into A. A separate exclusion from other fixed classes will hold for **all** safe programs.

## 3. A single recursive list

Write [x] = λh.h x. Let L(x) be the literal abstraction of [C021](../research/claims/C021.md) after its outer application, with the list specified below. Set

    F = λx.Z (L([x])),         A = Z (L([I])),
    W = λd r.[Z (L(d d r))],  Yⱼ = W W τⱼ,
    Xⱼ = Z (L(Yⱼ)),            B = X₀.

Then Yⱼ reduces to [Xⱼ] and F Xⱼ = Xⱼ. In particular B has its own fixed point proof before any list link is used. We will prove that no Xⱼ agrees with A and all Xⱼ are different. [Term](../formal/FrontierResearch/FiniteTemplates/Term.lean) defines these terms with the list as a parameter.

Add two safe programs returning I and a, respectively, to the supplied family. Enumerate it using an auxiliary list with entries pₖ, one at each index, and partners all convertible to p₀. For the internal search format the [one-block enumeration](../formal/FrontierResearch/JointImages/Block.lean) runs a bounded certificate check with a known fallback. For an ordinary c.e. family enumerate a program and a finite trace of its appearance, using the same fallback on failure. The corresponding term on encoded indices decodes the chosen program as in [A029](../research/approaches/A029.md#2-enumerating-all-the-open-proofs). Thus all entries are safe and every supplied program occurs up to β.

Use the actual C021 list to print [pₖ*] with partners [p₀*]. For precision, if the auxiliary data are e,s,d,t, use the following change to the indices.

    key x = λu v.x,           strip x = x I I,
    s′ x = key (s (strip x)), d′ x = key (d (strip x)),    t′ = key t.

Each index and partner is convertible to a key. A key has two outer abstractions. Each τⱼ has only one before a variable head, so no index or partner reduces to τⱼ.

The actual program is Θ applied to λe′ r.[(e (strip r)) F A B], with the displayed F,A,B expanded literally using list parameters e′,s′,d′,t′ in L. The head computation of Θ restores that same list program. In particular the pack is exposed **before** evaluating the selected template. At a pending endpoint the final argument is still a reduct of the supplied index. [Program.ready, run and pending](../formal/FrontierResearch/FiniteTemplates/Program.lean) check this using weak head factorization. The template e (strip r) itself, before decoding, is β-equivalent to a safe program. Consequently its open application is already safe.

Each link makes the two F-images equal. The two extra programs therefore give F A = F I = A. Every supplied program satisfies F p* = A. For the high programs p* = B follows from the open equation by substitution. These equalities only need [Print](../formal/FrontierResearch/FiniteTemplates/Print.lean) and the fixedness of B. They would mean little if the two anchors could coincide.

## 4. Why the answers stay different

### Projection at the guard

For an open t, write t* for substitution of F,A,B. Suppose t is safe and t* reduces to Z V. Then **the very same endpoint** Z V is reached from A or from Z (L([u*])) for some safe u.

To see the open alternatives, mark F by f and the two literal outputs A,B by a,b. An active mark has shape λx.Z D. A completed mark has shape Z D and represents a, b or f u. When the active operator consumes an argument, project that contraction to no step on the open side and keep the projected application f u as the completed description. Its actual argument does not need to be recovered from D. A completed mark cannot consume another argument. Inside marked terms the shapes persist by rigidity. Ordinary substitution copies, erases and substitutes into the descriptions, with free f,a,b protected from capture.

[Mask.pull and project](../formal/FrontierResearch/FiniteTemplates/Mask.lean) give an open reduction with such a description of the endpoint. If a completed mark occupies the root, the open reduct is a, b or f u. Otherwise its left child is the literal Z. No mark fits inside Z, by the shapes of Ω and its normal children and the normal tag. The open reduct then has form Z v. Safety excludes b and Z v.

Factor the open reduction to get a weak head path to a or f u, taking the argument at the end of that path. In the latter case u is safe. Substitution preserves the head steps. At any earlier application stop its operator can still reach an abstraction, since a root step lies ahead or the operator is on its way to F. Confluence preserves that ability under reduction. A suffix reducing only under the head cannot therefore produce the inert Z as operator. On the f u branch, the application F u* must itself contract at the root. This proves the assertion about the exact endpoint, as checked in [Expose](../formal/FrontierResearch/FiniteTemplates/Expose.lean). Merely joining later at a larger expression would lose the size estimate below.

### Descent

Fix j. Compare Yⱼ with any of the following rivals.

* Yₖ with k ≠ j.
* [I] or [t*] for any safe t.
* Any actual list endpoint.

Suppose there is a common reduct R of smallest node count. Pending reductions of Yⱼ keep τⱼ as the last argument. They cannot meet a distinct pending tag, a pending index, or an exposed pack. Thus both sides expose packs before reaching R. Strip these packs and obtain a strictly smaller comparison with Xⱼ on one side. On the other side I cannot reach the guarded shape. A distinct tag gives Xₖ. A safe specialization, including the one exposed by a list endpoint, gives the same endpoint from A or from a guarded output on another safe term by the projection just proved.

Remove Z. This gives a smaller common reduct of L(Yⱼ) and L(U) with U again a rival. [C021](../research/claims/C021.md) extracts a finite path between Yⱼ and U. Its vertices are the two inputs and actual list endpoints. A list link cannot leave the syntactic vertex Yⱼ, since it is distinct from every literal endpoint by the pending comparison. The first change must therefore be a join with a rival at strictly smaller size, a contradiction. No bound on the total length of that path is used. See [Descent](../formal/FrontierResearch/FiniteTemplates/Descent.lean) and [Separate](../formal/FrontierResearch/FiniteTemplates/Separate.lean).

A comparison of Xⱼ with A or Xₖ would give the same forbidden path after stripping Z. A comparison with a safe t* likewise reduces to that case by projection. This proves separation, even for unprinted safe programs. It does not enumerate all fixed classes.

## 5. Exactly when the same rule works on a larger family

Let P be a c.e. β-closed family of programs with one common i avoiding Badᵢ(p°) throughout. Then the following are equivalent.

1. The non-high part of P is c.e.
2. Some F,A,B with infinitely many fixed classes and two distinct fixed anchors obey the rule of §1 on all of P.

For 1 ⇒ 2 use the non-high subfamily in §3. We even obtain the simultaneous exclusions of §4. Conversely enumerate P and search for F p* = A. This recognizes exactly the non-high part since F B = B ≠ A. [Main.criterion](../formal/FrontierResearch/FiniteTemplates/Main.lean) uses [Histories.Search](../formal/FrontierResearch/Histories.lean#L63) and includes the stronger exclusion in 2. The ordinary version uses standard enumeration of closed terms and conversion certificates.

The common index matters. Take the β-closure of all constant programs λf a b.X, X closed. None is high, since every reduct of X is closed and fᵏ b is open and normal. Every i occurs in a bad constant. The rule would require F X = A for every closed X, including B.

Nor is there a total computable way to choose a triple obeying the stated rule for every finite input. Given e, form a closed program pₑ ignoring f,a and returning b if e halts, by a weak head search which otherwise continues forever. In the latter case the open application has no weak head normal form by factorization, so cannot be high. A uniform triple for its singleton list would decide halting by running the two searches F pₑ* = A and F pₑ* = B in parallel. This argument concerns the exact rule. It does not require access to the infinite sequence of other solutions.

## 6. A positive test at one closed operator

Here are ordinary applications of the enumerable-family result. They can accompany any finite list because the extra families below are safe for every i.

Let R = Ω, D = Θ R, and work with b still free. Let ≼ consist of finite contextual β steps either way and the single extra rule **b → R b**, in that direction. Use capture-avoiding insertion. Put t = p R D b. Accept p if

    Rᵈ t ≼ t    for some d > 0.                                        (1)

Proofs are finite and enumerable on syntax. This includes [A052](../research/approaches/A052.md)'s directed test by substitution, since R D = D. It also includes any unary program passing the first positive-period test of [A108](closed-choices.md), by ignoring the supplied anchors.

**No high case.** If u ≼ v and v = Rᵏ b, then u = Rʲ b for some j ≤ k. It suffices to check one extra step. Take a reduction of v to the rigid Rᵏ b by confluence. Mark the inserted R b. It cannot become a binder. Its internal steps leave it unchanged. All outside steps lift to the expression with the mark replaced by b, copying or erasing whole marks. At most one copy remains at the end, since R itself contains no free b. This removes zero or one outer R. The β steps in ≼ do not affect the claim. A high input in (1) would give Rᵏ⁺ᵈ b = Rʲ b for j ≤ k, impossible by rigidity.

**No bad case.** Substituting D for b turns the proof into ordinary β. If p° = fᵏ (Zᵢ v), periodicity under R would make Zᵢ v′ periodic after cancelling k applications of R, where v′ denotes the specialized v. The outer operators would be R and Zᵢ. They are distinct rigid terms without an abstraction reduct. Thus (1) is safe for every i, and one F-step after specialization at the constructed triple yields A.

### When the guess itself is A

In addition require ordinary positive periodicity of p R′ D′ D′ under R′, with R′ = Ω Ω and D′ = Θ R′. Under both tests p* already equals A. To see this, use the following argument also for open tails of p°.

At R,D,D a reduct with shape Ω v exists by confluence with a positive iterate. All three substituted terms lack an abstraction reduct. Mark them, lifting outside steps back to the open term. A whole mark at the endpoint can only come from a or b since the rigid Ω cannot equal Ω v. The case b is excluded. A mark filling just the operator Ω must come from f, since D = Ω D cannot reach Ω. A proper subterm of Ω cannot contain a mark since both halves are normal abstractions and the remaining subterms are variable spines. If the Ω was literal in the open reduct, the second test would instead compare the rigid operators Ω and Ω Ω. Thus the open term reaches a or f u.

Both tests pass to u. For the second this follows by cancellation. For the first use R m ≼ R n ⇒ m ≼ n. Along a proof keep a reduction of the current term to R v with m ≼ v. A β step transports this by confluence and rigidity of R. On a directed step replay the reduction with the distinguished free b replaced by R b. All surviving copies lie inside v, since R is closed. The new reduct is R v′ with v ≼ v′. At the end cancel R by confluence. This proves the implication and hence (1) for the tail. The program abstracting u over f,a,b is itself covered by the list of passing programs. Consequently p* = F u* = A. The case a is immediate.

The second test cannot simply be removed from this direct equality claim. The constant program returning Θ Ω passes (1), but has a different inert operator from A. The two tests strictly extend A052's test, since [A108's program failing at Ω I](closed-choices.md#marking-a-predicate) passes both. An A052 proof would give a fixed point at every operator with fixed anchors.

The conditions can also be combined with all templates p for which some p I W Ω has an abstraction reduct. This is a positive test, and both excluded forms would have a zero there. This last family too receives the one-step conclusion.

## 7. The symmetric test

If the proof test instead allows a ↔ f a and b ↔ f b in both directions, consider the family of programs with f p° equivalent to p° in this theory. Treat the three names as rigid. This family is c.e. and β-closed. Substitution of Ω,Θ Ω,Θ Ω proves the exclusion of every bad form just as in §6. Consequently §5 gives a precise question. Is high membership decidable on these certified programs? High membership is already c.e., so a decision on the promise is equivalent to a positive search for the other cases within the family. The program returning b shows that (1) alone does not cover the symmetric test.

The original [fixed-point count](../research/problem.md) remains open. The operator here always has infinitely many fixed classes. Excluding a finite list of proposed witnesses does not exclude an arbitrary third fixed point.
