# The price of comparing two readings of the same term

23 December 2026. #150 and #149. Base fc4ce1c.
[Two occurrences](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/cycle-certificates.md#5-why-adding-the-two-costs-needs-another-argument)
can share earlier work. Can one protect a swap by making the two
comparisons use just **one** packet? Have two readers of that packet,
one returning x and the other F x. When q is proved fixed, print a
special spelling of the packet for q. A sufficient local estimate for
this plan would bound the price of reconciling its readings on every
reduct, with the bound allowed to depend on q and its certificate.

Test that estimate also for packets that restructure the input before
it is stored, including open functions with the two readers supplying
different arguments. The quantitative test uses the
[tower clock](tower-clock.md) to compare the cost of making a bad
reduct to the price incurred. The resulting obstruction applies to
the literal list and to the observations below. It does not show
that a particular bad reduct occurs at a minimum join.

## Result

As in [Synchronous phase §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/synchronous-phase.md)
let F be a closed unary template with finitely many closed fixed
classes. A template is a term with a designated variable, possibly
repeated, and brackets denote literal substitution. Assume the
following open equation with a free z,

    C[F[z]] =β L(E[z]),

where C is a closed unary template, L an inlined literal A123 list
and E the identity or a finite spine of Church pairs with one hole
and closed other entries. This includes F[z]=L(⟨0,z⟩) in the
[marked cycle test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/moving-phase.md).
Write d(U,V) for the least parallel price on U for a join with V.
All equalities mean finite beta conversion. No eta or evaluation
rule is added.

There is a single fixed class A with the following property.
Take a closed unary program or template P and finitely many readers
Rᵢ with nonnegative exponents eᵢ satisfying

    Rᵢ[P[z]] =β F^eᵢ[z]                 openly.

Take **any** spelling W of P[q] for any q in A. There is a reduct W₀
of W and a path W₀ ⇒ W₁ ⇒ W₂ ⇒ … with one parallel round at a time
such that for all n,m ≥ 0,

    d(Rᵢ[Wₙ], Rⱼ[Wₘ]) =
         m             + O(1)          if eᵢ ≠ eⱼ,
         max(0,m−n)    + O(1)          if eᵢ = eⱼ.                    (1)

The errors are absolute bounds independent of m,n, for the chosen
finite data. In particular at equal times **both** prices can grow
at the maximum rate simultaneously. This is optimal, since the path
on the target can always be appended to a fixed comparison, and
advancing the source is free.

One may instead require a cofinal path, so every reduct of W reaches
all sufficiently late terms. In that case the error in (1) can be
taken O(1+h(n)+h(m)) for **any** unbounded nondecreasing function
h starting at zero with increments in {0,1}. Thus for different
exponents the ratio at equal times can still tend to one. Cofinality
does not by itself give frequent opportunities for cheap agreement.
One can also refine this path into ordinary contraction steps with
the price tending to infinity at all times for different exponents.
The ratio claim is only for parallel rounds.

## 1. Two separate occurrences with growing tags

We detail the change in the two-marker argument of
[Synchronous phase §§2–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/synchronous-phase.md#2-where-the-two-marks-go).
Use its normal guarded generator

    Bₕ = λu₁…uₕ d e t.e Tₑ (d Iʰ d e t),      Yₕ(t) = Bₕ Iʰ Bₕ I t,

where Tₑ is the normal guarded syntax for the closed operator and
h is positive. As proved there, Yₕ(t) unfolds to F[Yₕ(t)] and
needs the free t. This uses persistence of need through F, which
follows by the observation and the one surviving old wrapper. Use
the following new closed tags, with i ≥ 0 and Z the tower clock.

    Kᵢ = λx₀ … x_{i+1}.x₀,                    Uᵢ = Ω Kᵢ Z.

These are zeros, i.e. have no abstraction reduct. A reduct of one
cannot contain any reduct of a different one. Indeed Z is a lambda-I
term, with every binder used. This persists under reduction by
substitution and the fact that the operand is retained at least
once. Neither Z nor any reduct contains any Kⱼ. Nor does Ω. No
proper subterm of Kᵢ is a closed Kⱼ. The head applications with
operator Ω persist. This proof works for arbitrary internal
reductions of Z and does not assume a unique evolution of the clock.

Choose a fixed class A attained at unbounded h for each of two
different tags Uᵢ,Uⱼ, by finiteness. Fix Y=Y_g(Uⱼ) in A. Take b
bounding the C side of an open join for

    C[Y_g(t)] =β L(E[Y_g(t)])

and c bounding the list side of the observation at a free input.
Take h>b+c with Yₕ(Uᵢ) in A. Minimize d(Yₕ(u),Y) over **all**
reducts u of Uᵢ. Denote the minimum by a and take a witnessing
join at J. Follow the occurrences of the two tag arguments, one
colour per path. Each survives somewhere by need, and the two
sets of occurrences are disjoint by the preceding paragraph.

Here is the separation calculation, including the role of the
minimum. No endpoint on the h initial dummy contractions can
contain the second tag. Before the recursive arguments are
supplied, the closed body parts outside the tag are normal or can
expose a binder. The entire term keeps the incompatible final
operand. Thus the h initial rounds are spent, allowing intervening
work inside u. At the end of them let X = Yₕ(u′), using the
advanced u′. The remaining parallel budget is at most a−h from
the post-dummy state. The same state reduces to F[X] leaving u′
untouched.

Take the join at C[J]. On the Y side project against the open
join of cost b, specializing the tag. This adds at most b rounds
from C[J] and gives a path from L(E[Y]) retaining every second
mark still present in the old operand. On the other side project
the a−h+b rounds over the restart and observation join, obtaining
a common endpoint from L(E[X]) at cost ≤ a−h+b+c. The surviving
first marks are in that reading's old operand. The second marks
still come from the second old operand. For the parallel rectangles
one may take an entire marked zero as an atom with internal parallel
steps to any of its parallel reducts. Its fork has the ordinary
parallel diamond inside the atom. At a surrounding redex it is
copied or erased whole, and cannot supply a binder. Thus the same
two-colour tracking argument applies to the present tags.

The old wrappers cannot agree there. Stripping the wrapper and
the pair spine would contradict the minimum a for X against Y.
They cannot nest, because their closed operands omit the local
wrapper variable. Finish the forest. The two old wrappers persist
separately. Each colour survives by the open restart and need.
Opening the two sets of marks of J to x and y gives a finite
T(x,y) with

    T(x,Uⱼ) =β Yₕ(x),                 T(Uᵢ,y) =β Y_g(y).

The fillings restore the opposite tags up to their internal
reductions. The path from C[J] lifts to a fixed open reduction

    C[T(x,y)] →* B(x,y),

where B is a finished forest with the two colours in separate
slots. Internal reductions in a marked zero are omitted in the
lift. Both names are needed in B, and both are needed in Fʳ[T]
for every r ≥ 0. For the latter assertion specialize the opposite
axis and use the restart. In particular T(Uᵢ,Uⱼ) represents A.

## 2. Comparing different times and powers

Write Tₙ=T(Dⁿ Uᵢ,Dⁿ Uⱼ). For any fixed nonnegative r compare

    B(Dⁿ Uᵢ,Dⁿ Uⱼ)           and          L(E[Fʳ[Tₘ]]).              (2)

The directed prices are at least m−O(1) on the first side and
n−O(1) on the second. To see the first assertion suppose the first
side pays k. Continue the join to Dᵏ of **that side**, by the
parallel triangle. Now compare at this same endpoint using
[the unfinished-forest projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions),
starting the first reading at its already finished forest. Each
matched payload is a subterm of this endpoint, also at an unfinished
stop, and old wrappers remain separate. The other reading's old
payload retains both level-m tags somewhere by need.

In the charged reading it is impossible to have both of those
markers in any one slot when m>k+O(1). Indeed complete development
commutes with filling the two free variables by the zeros,
developing their contents separately. The open part has size at
most tower height k plus a constant by the bound in Tower clock.
Each slot has at most one colour of inserted zero. Existing
payloads stay whole and all new prints are closed. To read this at
an unfinished stop, follow the projection with the initial wrappers
marked. The very same head factorizations outside the wrappers
apply with the inserted zeros replaced by letters. The projected
payloads are disjoint subterms, either from the respective initial
slots or from new raw prints. No letter can come from an outside
slot. A required occurrence of the other colour cannot contain or
lie inside any inserted zero of the first colour. Thus it must fit
entirely in the open part. But any reduct of the missing input tag
contains a numeral of size at least tower height m−4 for m≥4. This
proves the bound.

If the list side pays k, use its development as the endpoint.
Here the open part is Dᵏ of L(E[Fʳ[T(x,y)]]), still of size bounded
by tower height k plus a constant independent of m. All injected
zeros are in its one old slot. The two separate slots from B still
require occurrences of the respective advanced level-n tags. At
least one must fit entirely in the open part. This gives the other
bound. These arguments concern the large markers actually present
in a reduct. A general subterm merely *convertible* to a clock does
not satisfy the size bound from below.

Apply C to a comparison of Tₙ with F^(r+1)[Tₘ]. Use the fixed
open path to B and the observation, charging at most constants
in either direction. This gives the bounds for exponents zero
and r+1. For two positive exponents apply C and the observation
on both sides. Unless both old slots agree, the uncharged old
slot needs its markers in a new charged slot. The same size test
bounds the price below by the uncharged time minus a constant.
When the old slots agree, strip the wrappers and E, preserving
the comparison budgets. Repeat through the smaller exponent.
This takes only a fixed number of observations. Thus in either
direction distinct powers cost at least the **target** time minus
a constant, independently of the source time.

For equal exponents the target still retains its large markers.
The source at time n is reached in n rounds from the corresponding
time-zero term. A further k rounds can only give size up to tower
height n+k plus a constant. This gives the difference bound.
All upper bounds follow by going back for free to the source at
time zero, using a fixed join between the time-zero terms and
advancing the target. For equal exponents advance just the extra
rounds, charging zero if the target is earlier.

## 3. Any spelling of a shared packet

Put G(x,y)=P[T(x,y)]. Find c with W →* Dᶜ G(Uᵢ,Uⱼ) using
cofinality. Here c is new. Since the tags are zeros this is
literally (Dᶜ G)(Dᶜ Uᵢ,Dᶜ Uⱼ). For the path in (1) take

    Wₙ = (Dᶜ G)(D^(c+n) Uᵢ, D^(c+n) Uⱼ).

Develop only the inserted tags. The two directed prices between
Rᵢ[Wₙ] and F^eᵢ[T_{c+n}] are bounded by constants. The open
reading costs are fixed before substitution and passing from G
to Dᶜ G costs at most c. Use the triangle in both directions
and §2. This proves (1).

For the cofinal version replace the outer c by c+h(n), leaving
the inner times unchanged. When h increases, also develop the
outer syntax in the same round. The open comparison then adds
at most h(n) to the error at the nth presentation. Any reduct
of W is reached up to further reduction by cofinal development
from the original filled G. Once c+h(n) is large enough merely
advance the marked zero occurrences inside that development to
reach Wₙ. This proves cofinality. Take, for instance, the integer
square root for h. At any intermediate ordinary step of the
inside-first sequential execution of a parallel round one is at
most one parallel round from each adjacent endpoint in the forward
direction. Thus at different powers the lower bound changes by
at most one when compared with the relevant adjacent endpoints.
In particular it tends to infinity on this refinement as well.

## Checks and scope

Lean 4.33.1 from formal/ with lake env lean --stdin on external
Drift.lean, SHA-256
61d1b5a71c7ed7a05d3061f4ff0e5fd1ba026da38546f1e4230fd183d15875a0.
Drift.cofinal, both, growIn, composeOpen and bounds passed with
propext and Quot.sound. These check development through zero
fillings using LiteralCoverage.Spine.pass, cofinal reachability,
the mixed round and the directed budget transfer. Tower.towerPrice
was checked separately in the previous note. The list argument,
the clock exclusion and the full theorem are ordinary proofs.

For the literal swap with all fixed proofs released the fixed class
is unique, so it is necessarily the A used here. No packet with
open readings x and F x at a free input can guarantee a uniform
price on reducts at that class, even with separate implementations
or a cofinality requirement of the indicated kind. This does not
exclude a trick restricted to a selected common endpoint, or
readers correct only on closed fixed inputs. It does not decide
the survival of the swap or exhaustion at its square. The next
question is whether the separation of two colours, used here to
see the full price of a change of power, must occur for a general
operator with two distinct fixed classes and finite count.
