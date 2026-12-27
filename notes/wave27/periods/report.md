# Periodic rotation cannot force a new fixed point

Date / author / session: 27 December 2026, W27 periods workstream
Approach ID (`Axxx`): new exploratory W27 direction, linked to A010, C010, C029
Base commit: `2d6fe3160a8816a06a16f183d0a870122a509a89`
Status: orbit calculation checked, unrestricted transfer open

## Exact question

Can a proper periodic orbit of a closed operator F, or a cyclic rotation of
several copies of F, force a new closed fixed point of F when the fixed set is
finite?

## Assumptions and definitions

The original question counts closed beta classes fixed by one closed F. A point
X has period d when F^d X =β X. A proper cycle has d > 1 and F X !=β X.
For the orbit calculation, let f be any endomap and define the d-coordinate
rotation

    rho_d(x_0,...,x_{d-1})_i = f(x_{i-1})

with indices modulo d. A Church tuple encoding supplies the same equations in
lambda-beta, provided its projections are used for the comparisons.

## Method

1. Solve the fixed equation for rho_d coordinate by coordinate.
2. Check the d = 2 case in Lean with exact product equality.
3. Enumerate finite endomaps and compare fixed points of rho_d with fixed
   points of f^d.
4. Compare the obstruction with the repository's lambda-beta swap theorem,
   injective lift and complete-orbit results.

## Result and evidence

**PASS for the orbit calculation.** The rotation equation is exactly a periodic-point
equation. For d = 2, Lean proves

    rho_2(x,y) = (x,y)
      iff f(f x) = x and y = f x.

The general coordinate calculation is immediate by induction. Therefore the
first coordinate gives a bijection

    Fix(rho_d) <-> Fix(f^d).
 The diagonal tuples correspond precisely to Fix(f). A cycle of least period
d > 1 contributes d distinct off-diagonal fixed tuples to rho_d while contributing
zero fixed points to f. Rotating the tuple has moved the question to a power.

The deterministic control `rotation_check.py` found the smallest finite example

    f(0)=0, f(1)=2, f(2)=1.

It has one fixed point and one proper 2-cycle. Its d=2 rotation has three fixed
tuples `(0,0)`, `(1,2)`, `(2,1)`. More precisely, a least-period-ell cycle
contributes exactly ell fixed tuples to rho_d whenever ell divides d, one
tuple per point. For ell > 1 these tuples are off the diagonal. It contributes none otherwise.
The script checks the exact bijection between fixed rotation tuples and fixed
points of f^d for all 288 finite maps of sizes up to four and d up to five.

There is a second obstruction for symmetry-based variants. If a map g commutes
with f and preserves one transitive f-cycle C, then g restricted to C is exactly
one phase f^k on that cycle. A commuting observer or cyclic relabelling can only
rotate a proper cycle. It cannot turn a point of C into an f-fixed point. The
control checks this phase lemma on every invariant cycle of every commuting map
pair of sizes up to four. The [corrected check](../../../experiments/wave27/periods/rotation_check.py)
counts each cycle once for each ordered pair. It reports [3,396 cases](../../../results/wave27/periods/rotation_check.txt).
The [first version](../../../experiments/wave27/periods/rotation_original.py)
counted [5,997 visits](../../../results/wave27/periods/rotation_original.txt)
because paths entering a previously seen cycle could count it again.
The phase calculation and the 288 maps were unaffected. The independent
check in [cycle_sets.py](../../../experiments/wave27/periods/cycle_sets.py)
enumerates invariant subsets with transitive action by testing powers.
The original wording also undercounted the number of tuples from a proper
d-cycle and overstated what follows about periods not dividing d. Both
statements are corrected here.

The lambda-beta controls agree with this obstruction. The existing theorem
`FrontierResearch.Injective.twoCycle` proves a genuine beta two-cycle for the
Church-pair swap, while every diagonal pair is fixed, giving infinitely many
fixed classes. The existing result C010 constructs an injective lift preserving
all periodic classes and return times, and explicitly notes that lifting a
constant can have exactly one periodic class. C015 and C029 independently show
that disjoint or nonrepeating complete orbits do not force a new fixed class.
These are not replaced by the finite-map control. They show why orbit rotation
alone cannot close Q001.

The [two-coordinate Lean calculation](rotation_obstruction.md) compiled with Lean
4.33.1 using no `sorry`, `admit`, or project-library changes. The existing
lambda-beta control also compiled with

    cd formal && lake env lean FrontierResearch/Injective.lean

## Limits

The finite-map example is a dynamical countermodel, not a lambda-beta
combinator. It refutes an orbit-only implication. The Church-pair swap is a
lambda-beta example with infinitely many fixed classes, so it does not produce
a finite counterexample to Q001. The calculation does not rule out a
lambda-beta-specific argument that uses syntax, beta residuals, or a property
shared by all closed terms.

The fixed classes of f^d are exactly the points whose least periods divide d.
This says nothing about the size of other periods. No method was found to
transfer a fixed point of F^d back to a new fixed point of F while preserving
beta separation.

## Comparison with overlapping work

The result confirms A010's tuple-cycle formula and C010's warning that proper
cycles differ from fixed classes. It also agrees with C015 and C029, which
construct infinitely many components or periodic assignments without forcing a
new fixed point. The current #149 nested-change result remains conditional on
finding a suitable interior point and does not supply the missing transfer.
The W27 bridge work should therefore use periodicity only as a source of
constraints on F^d, not as the main route to an extra F-fixed class.

## Next question

Can the lambda-beta residual structure force a non-diagonal fixed tuple of a
rotation to collapse to a diagonal tuple? The existing swap and injective-lift
controls suggest no general collapse. A successful argument would need a new
syntax-sensitive invariant that survives the tuple projections.
