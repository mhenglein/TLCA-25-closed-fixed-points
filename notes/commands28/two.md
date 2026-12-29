# The exact joint law costs no extra hypothesis

28 December 2026 · [C027](../../research/claims/C027.md) · [S28 calculation](../descent28/two.md) · [Lean proof](Power.md)

## Equivalence

There exist Q, A, B with A ≠ B and the two complete fixed sets

    S(Q A) = {A,B},               S(Q B) = {B}                         (1)

if and only if such closed terms exist satisfying in addition

* every row of Q is injective,
* S(Q u) is countably infinite for each u outside {A,B}, and
* for every closed u,v,x,y,

      Q u x = Q v y  iff  x = y and
                (u = v or (x = B and u,v in {A,B})).                   (2)

The command pair and operator may change. The equality is pure β, with all closed terms included, and the assertion does not require that the resulting operator have the literal S28 form. In particular it says nothing about which numerical assignment policy can succeed in that earlier list. [S28](../descent28/two.md) permits the two values to merge, while both sides of this equivalence require distinctness.

## Proof

Assume (1) with R,A,B in place of Q,A,B. Fix the universal marker k of [the individual lift](universal.md). Choose

    A′ = ⟨A,k⟩,       B′ = ⟨B,k⟩,       G u = R (L u).

Select precisely the commands A′,B′. This is a saturated search for membership in a two-element list modulo β. The marker k does not depend on that search. Thus there is no circular dependence on the eventual code of a command. The new operator Q has

    S(Q A′) = {⟨z,k⟩ | z in S(R A)} = {A′,B′},
    S(Q B′) = {⟨z,k⟩ | z in S(R B)} = {B′}.

A′ ≠ B′ by projection. Each remaining command gives an infinite row. All rows are injective. For unequal commands the joint kernel from the lift requires equal inputs fixed by both selected rows. Their only common solution is B′. Conversely both commands return B′ there, and same-command equality follows from congruence. Thus (2) holds with primes. The reverse implication forgets the three additional requirements.

The proof checks [Spectrum.Rows](../../formal/FrontierResearch/Spectrum.lean) itself and [Search on a finite list](../../formal/FrontierResearch/DeedBox/Missed.lean). It does not assume that a single operator with two fixed values already provides the second command of (1). That implication would be necessary to promote this argument into a route from an arbitrary two-class example to the entire spectrum. We have no unconditional two-class example.

## What to attack

A contradiction obtained using only (1) and (2) would rule out the original C027 criterion. A contradiction using an assumption about the printer at a specific syntax would be narrower. An attempt to realize (1) by the new lift merely transfers the question to the initial R. It cannot remove a fixed class of any original selected row.
