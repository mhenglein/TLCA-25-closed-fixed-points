# Two smaller joins replace a synchronized position

28 December 2026 · [Question](certificates-plan.md) · [Consequence at a second test](mixed.md) · [Lean input](ShotDigit.md) · [Independent checks](../../reviews/interior28/certificates.md) · [Reproduction](certificates-replay.md)

**Result.** The offset calculation for actual C021 lists no longer needs a hypothesis that two histories expose their original inputs in corresponding positions. It does not need a bound on the lengths of those histories. We check the comparison at *any* equality, including below binders. It gives

    A(d,k,X) Fᵢ =β A(e,l,Y) Fᵢ    iff    k+e = l+d and X =β Y,

for arbitrary closed X,Y and the emitters in [Mixed outcomes](mixed.md). Moreover an arbitrary spelling agreeing at just one index is excluded from all periodic outputs at the other indices. This is a restriction on a single program, with no bound on arbitrary fixed points of any one operator.

## 1. Data required by the kernel

Write Ω = (λx.x x)(λx.x x), τᵢ = λx.xⁱ x with the applications nested on the right, Zᵢ = Ω τᵢ and [x] = λh.h x. Take an actual open list Lᵢ with the data of [C021](../../research/claims/C021.md). Write

    Fᵢ = λx.Zᵢ (Lᵢ [x]).

The index in [paired spectrum](../resolution/paired-spectrum.md) is i−1 for i≥1. The proof also permits i=0. In particular τ₀ = I. Distinguish the different operators i from the **list levels** k starting at zero. Size counts every variable, application and binder as one node.

For every i,k require a closed selected term Y. It must either equal Θ by β, or come with the following.

* At some different j the value Y Fⱼ has a positive period under Fⱼ.
* For a p≥1 the terms Y Fᵢ and Fᵢᵖ(Y Fᵢ) reduce to the same z, with **nodes z < k**. In particular neither k=0 nor k=1 can use this branch.

Require weak head paths from the entry and partner of Lᵢ at k to [D Fᵢ] and [G Fᵢ], respectively, with D =β Y and G =β Θ. These are `Trial` and `Supplies`. They speak about the actual paths from whole terms. A chosen printable subterm would give less information. Section 4 derives these requirements for a literal compiler from the behavior of its numerical decoder.

## 2. Compare readings on the literal open lists

Distinguish a free name f, and let put be capture-avoiding substitution of Fᵢ for f. Prepare a term by substituting λu.f u for f. Preparing twice reduces to preparing once. Specializing a prepared term at a closed abstraction has the original value by β. There is no open η rule.

The new reading relation `Shot` has ordinary constructors on names different from f, applications and binders. It also reads

    Zᵢ r     by     f u     when     Lᵢ [put u] →* r.

Keep **the original u**. It may still use ordinary free names bound outside the fragment being read. There is no stored choice of a position in r. A reading gives a forward reduction from the installation. Conversely every reduct of put m has a reading whose preparation is β-equal to the preparation of m. Mark the body of the inserted Fᵢ, then transfer a parallel step. At a consumed binder use two substitutions related by the readings of the arguments. Inside a completed call keep the input and extend the reduction of its list. See `Shot.follow`, `install`, `again` and `laterShot`.

The size lemma `P28Slot.pick` is for the literal [open shell](../../formal/FrontierResearch/FixedTraces/Shell.lean). If Lᵢ x and Lᵢ y both reduce to r, then for some z with nodes z < nodes r,

    x →* z ←* w

where w is y or a literal entry or partner introduced at j≤nodes r. In the stage comparison remember an introduction level on the second side. When descending at level k into the next level, charge the one unit to the strict decrease in result size. This gives j≤k+nodes(result), including every route through a tail. Both ordinary list and tail cases are simultaneous. Inspecting the outer binder at level zero gives the stated bound. This is a one-sided conclusion. It never asserts that two inputs share an origin.

The auxiliary relation `Clash` compares open readings. It respects ordinary constructors, permits f u versus Zᵢ v in either order and permits f u versus f v if **every** substitution of the ambient names fixing f leaves u without a display. The latter condition is `Never`. A display means β-equality to some R(d,k,y) with possibly open y. Allow a β-change on either side of one clash to get `Near`. No transitivity of `Clash` or `Near` is required. A clash can replay a parallel step in either direction of comparison, including erasure, duplication and changes below binders. For `Never` just compose the substitutions.

In particular the argument d d (S n) in Δ does **not** satisfy `Never`. Set d to Δ and n to Ω f. This gives a display with one clock step, so the two occurrences of that f call cannot disagree by the exceptional two-call rule. Loss of the head to Zᵢ in the left half or in the right half would block the first or the second required free call. Thus when the right member has arbitrary f-depth, a display on the left replays at the same d,k, up to applying the same number of further advances to both counters. The payloads still clash. If both payloads are β-equal to closed terms, reduce one to a closed term, replay the other and reverse the roles. The final clash of closed terms can only use ordinary constructors. This is `Clash.closed`. For the development and offset arithmetic see [the first calculation](offsets.md). Its later reading and position hypotheses have been replaced here.

## 3. Induct on the common syntax

We need the following print property. Whenever a literal endpoint at level k reduces to [X], some b with only f available has put b →* X (weakened to the same context). Its preparation has arbitrary f-depth and either equals its f application by β or has a positive return certified at common raw size < k. In the latter clause the two open source terms may have preparations only β-equal to the preparation of b and its positive iterate. See the exact fields `Prior` and `Printer`.

This follows from §1 before the comparison. The C021 link forces Fᵢ(Y Fᵢ) =β Fᵢ(Θ Fᵢ). Both arguments are periodic, so they agree by iterating to a common multiple. Hence both endpoints were already β-equal. By C021 the classifier is injective on closed classes. Cancel the inert guard and the pack to obtain injectivity of Fᵢ. The two-index peeling argument in [Mixed outcomes](mixed.md) makes the selected preparation productive. The default has the direct open f return. Every other pack reduct factors through the specified pack by [Canonical.through](../../formal/FrontierResearch/Canonical.lean). Strip the pack. For the entry use b = D f, and on the partner use b = G f. The Y certificate pays for D by open β and the default pays for G. The small raw join uses the **Y** sources, so the size of the decoder is not charged to z. See `Supplies.links`, `inputFuel`, `Trial.paid` and `Supplies.printer`.

For any two readings of a common raw result t prove `Near` on their preparations. Induct strongly on nodes t. Ordinary syntax descends immediately. A one-sided call gives a literal guard opposite f since the guard itself admits only its ordinary reading. At two marked calls apply §2 to the common r strictly inside t. The returned z is a pack. Its content is strictly smaller again.

* **Old against old.** Strip the two packs. Use the induction hypothesis on the smaller common content to compare the original inputs. Reinstate f.
* **Old against print.** The earlier print hypothesis supplies b. Apply the induction hypothesis first to the print's small return. The bound is strict because the certificate costs less than its own level, which is at most nodes r. A display with a positive shift cannot agree with itself under the comparison, by offset arithmetic. Thus the print preparation has no display. The default has the same exclusion by its direct return. Apply the induction hypothesis also to the smaller common content, comparing the original input with weakened b. If any substitution fixing f gave the first preparation a display, replay against the productive preparation of b, unchanged by the ambient substitution. This is impossible. It proves exactly `Never`, and the exceptional two-call rule applies.

The print in the second branch need not be the same as any print in a reverse comparison. The first call may have an input with local variables. See `Earlier.print`, `Earlier.both`, `everySize` and `Supplies.near`. Confluence now supplies the comparison at arbitrary β equality. In particular `allPrinted` and `neverPeriodic` hold with no external position premise.

## 4. Which decoder is enough?

The literal code in `Keyed` uses key(t) = λa b.t, strip(t) = t I I and wrap(s) = λr.key(s(strip r)). Start with Church zero, the successor λn g x.g(n g x), and the constant-zero partner. Key the initial index and wrap the two transitions. With those three fields fixed and dᵢ a decoder, set

    E = Θ (λe r.[(dᵢ (strip r)) Fᵢ(e)]).

Here Fᵢ(e) uses e in the actual list. The term in the body is constructed with the open matrix under the binders. `literal` identifies it with the same guarded target after substitution by **syntactic equality**. `ready` and `run` unroll E and substitute the actual argument before evaluating dᵢ. Thus the full entry and partner both have the required head paths. This works even if the decoder has no result. The latter case does not give the needed β certificates.

Use the following exact convention for the numerical test. This spells out the ordinary premise still required by `Keyed.checked`.

1. At i=0 always return Θ. Otherwise use the index i−1 for paired spectrum. Use the actual Church address k itself as q in its §4. Store the candidate trial in a component of k so that each trial has unboundedly many addresses. At k=0 return Θ. At k>0 require the whole check, including the strict first bound at this k. Return Θ on every failure, in particular whenever no term fits that bound.
2. On success return the program Y itself by evaluating its finite code. The returned term need only be β-equal to Y. Use the same literal text generator for every Fᵢ as above. The ordinary effective construction of [paired spectrum §5](../resolution/paired-spectrum.md#5-approval-first-error-and-decoding) fixes the program index of this finite verifier on those texts. One can decode the chosen finite closed tree by bracket abstraction and an interpreter on application trees. For a leaf the interpreter returns the specified combinator. For a node it applies the two decoded children. Induction on the finite code gives conversion of the **whole** decoded program, without testing the resulting λ-value.
3. For M = Y (λu.f u), installing all completed f calls in M gives literally Y Fᵢ. Installing fᵖ M gives `layers i (C i) p (Y Fᵢ)`. This is a reduct of Fᵢᵖ(Y Fᵢ) by `place`. Therefore the first raw join (3) gives exactly the same z without increasing its size. The second positive period is part of (1) there. No use is made here of (5), the ordered history bound, or approval of any negative test.
4. The numeral law `address` holds from zero through every successor. The partner gives zero by constant application. Hence the ordinary behavior just specified gives `Checks` at each Church numeral. The strict input derives `Schedule`, `Decoded` and `Supplies` by the displayed constructions.

The self-reference theorem and the implementation of the numerical verifier and interpreter remain ordinary dependencies. The Lean input does not check the text of such an interpreter. It checks the entire implication from `Checks` as well as unconditional all-default data with arbitrary starting fields for the three index parameters. For an unrestricted print the implication fails. See [the constant Ω control](Omega2.md). Thus the tiny earlier certificate and decoder behavior cannot simply be dropped from this proof.
