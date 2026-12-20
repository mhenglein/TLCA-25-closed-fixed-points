# Counting walks by a single closed fixed equation

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7887588559)
· [Problem](../research/problem.md) · [Finite checks](../experiments/route-c/counts.py)

**Conditional result.** A closed map on pairs satisfying the two laws
below on a reflexive relation with exactly the three fixed pairs
aa, ab, bb (a ≠ b) gives every positive finite count, unless the map
has cycles of **every sufficiently large prime length**. I do not know
such a pair map with three fixed pairs. TLCA 25 remains open.

Why constrain both coordinates? If a parameterized operator always sends
⟨x,y⟩ to ⟨F x,J(c,x,y)⟩, every fixed x extends at every c. Take a fixed
point of the closed map y ↦ J(c,x,y). No feedback inside J, including
an equality classifier, can reduce this count to one at a special c
when F has two solutions.

## Two laws and an exact count

Use closed terms modulo β throughout. Take two closed binary programs
L,H giving T(x,y) = (L(x,y),H(x,y)). Take any relation R containing
the outputs of T. Its image alone is a possible choice to test.

* **Square.** If x R u and y R v then L(x,y) R L(u,v) and H(x,y) R H(u,v).
* **Overlap.** If x R y and y R z then H(x,y) = L(y,z).

For d ≥ m ≥ 1, there is one closed operator with fixed classes in
bijection with **all** walks x₀,…,xₘ such that

    Tᵈ(xᵢ,xᵢ₊₁) = (xᵢ,xᵢ₊₁)       for 0 ≤ i < m.

Repetitions are allowed. No reflexivity, transitivity or decision
procedure for R is assumed.

**Construction.** From a tuple of m+1 inputs form a Boolean m-cube.
At a subset of size i install xᵢ. For d rounds cycle through the m
directions. In one round apply T simultaneously to each edge in that
direction, lower endpoint first, replacing both ends. Read the chain
of initial segments of lengths 0 through m. Use Church tuples for input
and output. All operations are finite compositions of projections and
closed programs. Every fixed term equals the tuple returned by this
operator, and projections distinguish any two tuples that differ.

**Proof.** After sweeping a direction all its edges are in R. On every
two-dimensional face the square law preserves the edges in earlier
directions. Thus after d rounds the readout is an R-walk. Every fixed
tuple must already be one.

Starting at any R-walk, the cube stays constant at each rank. In a
sweep each consecutive pair of rank values appears on an edge and
is replaced by its T-image. The two ways to supply an interior rank
agree by overlap. The new rank values still form an R-walk since all
outputs lie in R. Induction gives precisely Tᵈ on adjacent pairs. This
also proves sufficiency since every Tᵈ-fixed pair lies in the image
of T and hence in R. No inference from a long period to period one
is involved.

In particular if Tᵈ fixes just aa, ab, bb then the count is m+2,
one choice for the length of the initial run of a's. To get a target
N ≥ 3 use m = N−2. A prime d ≥ m missing as a least period suffices
if the fixed pairs are exactly those three. For N = 2 assume R
reflexive. Overlap gives L(x,x) = H(x,x) for every x, so x ↦ L(x,x)
fixes precisely a and b. Count one comes from a constant operator.

## A test starting at two fixed classes

Suppose F has exactly the two fixed classes a,b. Seek R containing
aa, ab, bb and omitting ba, closed under pointwise application and
containing the diagonal. Seek T with outputs in R satisfying

    T(x,y) = (F x,F y)    whenever x R y.

These hypotheses imply both laws by compatibility and constant programs.
The fixed pairs are exactly aa, ab, bb. Moreover the Tᵈ-fixed pairs are
precisely the R-pairs of Fᵈ-fixed points. Thus if infinitely many
prime lengths are absent from the least periods of F, all positive
finite counts follow. Already for m = d = 1
one gets three without any period restriction.

One specific test uses x R y iff x = P a and y = P b for some closed P.
The missing reverse edge means there is no exchange. To put all outputs
in R one might ask for T(u,v) = (D(a,u,v),D(b,u,v)). This costs more
than absence of an exchange. With a = 0 and b = 1, D(t,0,v) must give
Boolean AND and D(t,u,1) must give OR on the letters. Just use the
three required pairs. Both violate the projection-or-constant conclusion
of the [infinite control §§23.4, 24](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/670ceff4c5876825011539b688feb7b73f0883cd/notes/universal-dec20.md#234-what-happens-on-the-whole-table)
despite its absence of an exchange. That control has infinitely many
solutions. It only defeats this proposed source of D from no exchange.

## Falsification

Run `python3.12 -B experiments/route-c/counts.py`. Of 256 pair maps
on two symbols, 62 satisfy both laws on their image. Direct enumeration
agrees with the walk formula for m = 1,…,4 and d = m,m+1. At m = d = 2
the constant map to (0,1) breaks the formula without square. Swapping
the two entries breaks it without overlap.

Adding two isolated diagonal states exchanged by T to the ordered
two-letter example gives six answers at m = d = 2 and four at
m = 2, d = 3. The tests concern finite tables only. The unresolved
step is constructing a closed T controlling all inputs, including
divergent ones, from finite exhaustion or independently.
