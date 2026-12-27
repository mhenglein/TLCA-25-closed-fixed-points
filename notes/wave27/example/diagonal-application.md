# Two tests rule out a return to the simultaneous readings

27 December 2026 · [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) · [Q001](../../../research/questions/Q001.md) · W27 counterexample attempt. Pure β throughout. The statements about open terms below are checked by Lean. Applying them to the published repository argument about the two operators is ordinary reasoning.

## A construction that would have counted all the solutions

Take the operators P = Fⱼ and Q = Fₗ at distinct indices in [Paired spectrum §1](../../resolution/paired-spectrum.md#1-statement). Take W to be the complement of a singleton. On closed β classes put

    D = { (Y P, Y Q) | Y is any closed program }
    S(x,y) = (P x, Q y).

D is infinite. It contains every constant pair by taking a constant program, and (P,Q) by taking I. It is closed under S since the next program can be λf.f (Y f). The cited result, used with both periods 1, says that **D ∩ Fix(S)** consists of exactly two pairs. All unlisted fixed points of each individual operator are still present outside this joint test.

Suppose two open terms computed a return R from all pairs into D, fixing every pair in D. Project the input of a closed operator onto two coordinates, apply R then S, and output their Church pair. Every fixed term would be β equal to a pair since the operator always outputs one. Its components would satisfy z = S(R(z)) ∈ D. Hence R(z) = z and S(z) = z. Conversely every element of D ∩ Fix(S) gives a fixed term. Church projections prove separation and the preceding argument gives coverage even for arbitrary divergent inputs. This would give exactly two closed fixed classes.

D is proper. Choose an extra P-fixed class x outside the two listed first coordinates and any Q-fixed y. If (x,y) belonged to D, a single Y would satisfy both tests with period 1. This contradicts the first-coordinate list. Thus the missing pair used below is certified by the joint test, even though arbitrary readings have no periodicity requirement.

## Falsification by one rigid input

Let Z = Ω (λu.λv.v), the closed term called pin in the inputs. Every parallel reduct of Z is Z. For any term t with its free names indexed by A, suppose substituting Z for every name gives Z modulo β. Then

* t reduces to a variable, or
* t has value Z at **every** closed substitution.

By confluence and rigidity the filled term reduces to literal Z. Use [Filling.pull](../../../formal/FrontierResearch/Relevant.lean) to lift this reduction to the unfilled t. The lifted endpoint u gives literal Z when filled. A variable works immediately, and an abstraction has the wrong outer constructor. For an application, both filled children have size strictly less than Z. Neither can contain an inserted copy of Z. In detail the lemma `agrees` recurses through every binder, observing that the new bound name is unchanged and that weakening preserves the size of Z. Substituting any other terms for free names therefore still gives Z. Specialize the reduction to finish.

Apply this dichotomy separately to each component of R. If R fixes the constant tuple Z and a tuple v with pairwise β-distinct coordinates, none equal to Z, every component must project a variable. The values at v force each projection to use its own coordinate. Thus **R is the identity on all tuples**. This holds for any index type, without an effective enumeration of its elements. For a closed term on encoded pairs, apply the projections to its result at the symbolic Church pair of variables to get the required open terms. No η principle or equality of noncanonical pair encodings is needed.

In particular P and Q are abstractions, different from Z. They are distinct since otherwise the constant reader at any extra P-fixed point would pass both tests. Taking v = (P,Q) contradicts the missing pair above. Even a map into D preserving just these two inputs fails.

In fact either one of the two desired fixed pairs could replace (P,Q) in this argument. A fixed coordinate for Fⱼ equals an application (Ω τⱼ) U for some U by [the displayed operator](../../resolution/paired-spectrum.md#2-operators-and-readings). Every reduct keeps that head and the same two arguments after Ω, allowing reductions in U. Different indices have distinct normal τ markers. The two coordinates cannot join each other or the one-argument Z. This last application is an ordinary consequence of the operator syntax. A proposed correction into D which fixes even **one** intended pair must move (Z,Z).

## Checks and boundaries

* The [initial attempt](DiagonalFirst.md) failed on a Lean field lookup. The repaired [three-input proof](Diagonal.md) uses Z, I and a separated tuple, with no restriction on the tuple meeting Z. See the [first review](../../../reviews/wave27/diagonal-review.md) and its [scope correction](../../../reviews/wave27/README.md).
* The subsequent [two-input proof](Two.md) checks the dichotomy, identity and impossibility for a proper image, permitting the separated tuple to differ from the generators. The parameters for the missing tuple, separation and avoidance of Z are explicit. This proof passed after the first review.
* If the two tested tuples were only periodic for a component map into D, a common positive multiple of their return times would still give a map into D fixing both. Finite composition is definable by substitution. The same obstruction applies. This argument concerns iteration on coordinates.

A general operator seeking the two answers need not preserve (Z,Z), need not take every input into D, and need not admit the decoder from [the product calculation](report.md). Q001 remains open. Can an operator that moves (Z,Z) force membership in D only at its fixed terms, while preserving the two desired answers and excluding every other pair?
