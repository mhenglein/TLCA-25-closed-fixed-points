# Does an injective lift preserve distance in reverse?

23 December 2026. #149. Base 92af27a. Use the
[Boolean extension test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/boolean-extensions.md)
and [symmetrical pins](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/symmetric-pins.md).
The test allows a different theory, provided a specified β-injection
still cancels there. Suppose a,b are different fixed classes. Try to
obtain new ones by identifying points at zero limiting distance along
finer and finer compatible paths from a to b. A continuous inverse on
the image, or even a nonzero limiting distance for each pair of
different images, would justify cancellation. The first possible
failure is at the coding of rules that are valid on all actual names.
Test this for **one fixed pair of images** at a lift preserving the
whole periodic action. Also test whether the same phenomenon can
be imposed at the two lifted fixed points themselves. A failure at
an arbitrary extra input is not yet a statement about fixed points.

## The lift

A compatible relation R is reflexive on closed β-classes and
preserved by application in both arguments at once. A directed
path may have length zero. Write L and D for the two projections
of ⟨x,y⟩ = λp.p x y. All the terms in the statements are closed.

For **every** F there is a uniform closed injection H, with L
intertwining the actions and giving a bijection on their periodic
parts including all positive return times. One H works at all
relations and powers below. If x has an R-path to y, then for n ≥ 1

    Hⁿ x R Hⁿ y    iff    Fⁿ(L x) R Fⁿ(L y).                            (1)

Consequently at positive powers and between connected inputs, the
shortest directed distance upstairs is the maximum of the lower
distance in (1) and the indicator that x and y differ. Take distinct
inputs x = ⟨I,a⟩, y = ⟨I,b⟩ with a,b any prescribed different terms.
They can have arbitrarily large finite distance, yet **every positive
iterate has distance one** in each of those same relations.
Indeed prescribing distance m from a to b by
[the path theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/symmetric-pins.md#2-several-paths-at-once)
gives the same distance from x to y by the pair and second projection.

At periodic points there is a different conclusion. For any compatible
R and any periodic X,Y, **all** directed distances from X to Y are
preserved by first projection, including infinite distance. That is,
a path of length k exists on one side exactly when it exists on
the other. Intermediate vertices are unrestricted. This part holds
even for the original lift. And for any operator, without assuming
injectivity, two periodic points have the same distance after any
common positive number of iterations. Apply enough further iterations
to return both points.

## An injection shrinking every finite path to one edge

For each finite list p of closed terms there will be a term Vₚ with

    Vₚ(pack(x,p)) = Q x,              Vₚ(pack(p,y)) = Q y              (2)

for all x,y. Here concatenate the entries and use nested Church
pairs ending in I. Use one literal list classifier J of
[C021](../../research/claims/C021.md) with two disjoint packet types

    C(x)=⟨true,x⟩,        W(p,v)=⟨false,⟨n̄,⟨pack(p),v⟩⟩⟩,

where n is the length of p. Link W(p,pack(x,p)) and W(p,pack(p,x))
each to C(x). Use all closed lists and arguments. These are c.e.
data independent of J. Take Q x = J(C(x)), Vₚ(v)=J(W(p,v)).
Any W packet has at most one C destination up to β. Indeed the
length and entries of p are determined by projection. A collision
between the two shapes gives

    (x,p₁,…,pₙ) = (p₁,…,pₙ,y),

so x=y, also when n=0. The other readings use just the first or
last projection. Thus no finite link walk connects different C
packets and Q is injective. For a finite path take the internal
vertices as p. Applying Vₚ to the two lists of edge ends proves

    x R* y    implies    Q x R Q y.                                     (3)

This argument holds for a nonsymmetric relation. For an empty
path use reflexivity. It is the converse construction to the
arbitrary-length pin test in
[Diagonal chains](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/diagonal-chains.md).
No uniform λ-program computes V from an unquoted list in this proof.

## Proof of (1)

Take for C₀ the actual classifier of
[C010](../../research/claims/C010.md), using its partition at all
operators jointly. Postcompose by Q. By injectivity the classifier
Q ∘ C₀ realizes exactly the same kernel. Thus the original uniform
construction, with its verified kernel implications, gives

    H x = ⟨F(L x), Q(C₀(⟨H,x⟩))⟩.

L gives the forward implication of (1). From a path x to y,
act on the whole path by z ↦ C₀(⟨H,Hⁿ⁻¹ z⟩). Apply (3).
This relates the second coordinates of the two Hⁿ outputs by
one edge. Pair with the hypothesized edge between first coordinates.

For each k≥1 the kth power Rᵏ, meaning k successive edges, is
itself compatible. Apply (1) to it and use injectivity for distance
zero. For the assertion about periodic points take a common return
time j>0. The inverse of L on these points is given by the single
closed operation at that j. At z return

    ⟨z, point(λw.D(Hʲ(⟨z,w⟩)))⟩.

Here point is ordinary self-application. On a j-returning input
this pair returns at j by the coordinate equations. Uniqueness
among all periodic lifts follows from the kernel as in
[the inverse calculation](../../formal/FrontierResearch/Injective.lean#L209).
So each map sends a path of any length to one of the same length
with the required endpoints.

## The failure at zero distance

For a compatible symmetric path metric divided by m and truncated
at 1, every closed multivariate program is nonexpansive for the
maximum input distance. Use a sequence realizing the example with
m tending to infinity. In every simultaneous pointwise subsequential
limit, x,y have distance one but H x,H y have distance zero. Such a
limit exists by the countably many pairs. Distance zero defines
an applicative congruence by the maximum inequality. The induced
action is **not cancellative**. No uniform modulus for the inverse
would work here, even at this one pair. This reduction of distance
also holds in any theory where (2) holds and the relevant paths exist.

If a,b are the two fixed alternatives one wants to separate, the
same trouble occurs no matter how the compatible paths are chosen
as long as their distance tends to infinity before scaling. We
can include further β-valid ground rules for cancellation, when
needed, by using the classifier of the
[Boolean extension construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/boolean-extensions.md#4-requiring-rules-by-cancellation-of-one-closed-term)
inside Q, also using Q in the conclusion of its periodic rule (5)
and installing the list by the same numerical self-reference.
The forward links imply those conclusions already in β. Removing
the auxiliary detours uses the same validity test and the outer
injection. In a theory retaining H cancellation, forward equality
at the inner classifier still gives equality after Q, as required
for the compiled implications.

The failure is at **other inputs**, which the quoted test also
requires. A more promising extension would have to preserve only
the cancellation instances actually used or obtain new fixed
points without a vanishing-distance quotient. The argument does
not exclude other congruences and gives no new finite count.

**Lean test.** On 92af27a from formal/, Lean 4.33.1,
lake build FrontierResearch.Injective then lake env lean --stdin,
external Compress.lean SHA-256
ebbf9b1c6477fd9c9cf9f1c7ea0e0f59834694b7ea7378ebf39b0559de0f6992.
Compress.shift checks the crossing of the lists in (2).
Compress.squash assumes the table and proves (3). Compress.lifted
checks (1) from the table and the cell equation. Compatibility
there includes the immediate consequence for pairing. Axiom reports
use at most propext and Quot.sound. The list installation, distances
and extension argument are ordinary mathematics.
