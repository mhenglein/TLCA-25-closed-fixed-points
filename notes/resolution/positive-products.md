# Which multiplicative equations can hold on one intermediate level?

23 December 2026. #150 and #149. Draft base 6338c1f. Use finite
untyped terms and beta equality. In formulas inside a monoid write
its product by juxtaposition and its multiplicative identity as 1.

## Question and first tests

The [commutative monoid route](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count)
would give all positive finite counts if a nontrivial monoid on
a closed retract had just two idempotents. Can its elements on
an intermediate level of a shortest path avoid the square equation,
even with many other equations imposed? In particular try every
positive rational power, simultaneous infinite systems and arbitrary
divisibility tests, including divisors from outside the constructed
family. For a global obstruction one would still have to force
a genuine additional idempotent or rule out such a retract.

Test first whether a change of basis at a late stage can force an
earlier generator to be the empty word, and whether a late equality
can coexist with earlier tests of nondivisibility. Use nonnegative
solutions to finite homogeneous linear systems as simultaneous
weightings. Keep only the actual requested values on the paths.
Try to realize the entire limiting divisibility relation exactly,
then test whether this argument could ever give an extra idempotent.
Check the critical direction of the divisibility test separately in
temporary Lean. Distinguish functions on names from closed programs
taking an arbitrary member of the monoid as input.

## 1. Statement

Suppose a closed term ρ retracts the closed beta classes onto a
commutative monoid M, with its product implemented by a closed
program. Only laws on closed inputs are required. Assume there is
an absorber 0 distinct from 1, and some c for which

    cⁱ divides cʲ in M   iff   i ≤ j               (i,j ≥ 0).          (1)

This holds in particular in the proposed two-idempotent example,
as checked below. Divisibility allows **any** multiplier in M.

Take countably many variable names, numbered by natural numbers.
A word u is a finite list of names, allowing repetitions. For a
nonnegative integer weight w on the names put

    |u|_w = sum over its positions of w(name).

Take any computably enumerable list Γ of inequalities |u| ≤ |v|,
with equality represented by two inequalities. Require that **every
finite sublist** have a simultaneous assignment of strictly positive
integer weights. The assignments need not be consistent from stage
to stage. Write

    u ≤Γ v  iff  some finite sublist forces |u| ≤ |v|                   (2)

on all nonnegative integer weights satisfying it. Under the
hypothesis this is equivalent to using just strictly positive
weights. To refute the latter given a nonnegative counterweight,
add a fixed positive solution to a sufficiently large multiple of
the counterweight.

Choose N ≥ 2. There is a computably enumerable reflexive symmetric
relation T compatible with application, with shortest distance N
from 0 to 1. For **every** such Γ there are uniformly computable
columns of terms, one column per name i,

    0  T  x(i,1)  T  …  T  x(i,N−1)  T  1,           x(i,j) ∈ M.

Use the same T for all the systems. In a product U of entries
of these columns, let U(Γ,j) be the word of names from system Γ
and level j. Here Γ denotes an enumerating index, not its extension.
The empty product is 1. The conclusion is

    U divides V in M   iff   U(Γ,j) ≤Γ V(Γ,j) for every Γ,j.           (3)

Systems with two different indices can be identical. Their copies
are independent in (3). No nonempty product is 0 or a unit, and
equality is exactly mutual divisibility **on these products**.
Each internal level thus contains families with all prescribed
equalities and with no extra divisibilities, even by way of the rest
of M. The columns are given by one closed program on **numerals**.
This does not turn a map on arbitrary encodings of terms into a
program acting directly on the encoded terms.

A shorter statement for one system and one level misses a feature.
Corresponding entries on different levels can be one T-step apart
yet independent even for products of arbitrarily many powers.

### Why the hypotheses are relevant

A nontrivial commutative monoid on a closed retract with finitely
many idempotents reduces to one with just 0 and 1 as idempotents
by [Finite joins §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count).
For the latter, the parameterized equation x = x a x has precisely
0 and the inverse of a when a is a unit, just 0 otherwise. One
uses a retraction on the input x. Thus the closed square program
already has exactly two solutions in that case.

Here is the check of (1). There is a nonunit c with no power zero.
Otherwise two disjoint c.e. tests, having an inverse and having a
power zero, cover every closed term after ρ. A waiting program
searching for the answer at its own text would return the opposite
representative, 0 upon the first test or 1 upon the second. Thus
neither test could succeed there, contradicting coverage. Now
suppose cʲ = cⁱ t with i > j. If j = 0 this gives a unit. Otherwise
put x = cʲ and b = c^(i−j−1) t. We have x = x c b. Iterate j times
and use commutativity to get x = x² bʲ. So x bʲ is idempotent and
nonzero, and hence is 1. This again makes c a unit.

## 2. Finite data for a stage

Process all enumerations by finite stages s. At each stage include
only finitely many indices and names, increasing to all. Allow
enough names for all the constraints seen in the finite simulation.
For any enumeration whose next constraint spoils strict positive
feasibility, freeze it **before** that constraint. This is a
computable convention for inputs outside the promise. Keep adding
unconstrained names. No freeze on a promised system is possible.

For one index at this stage, let V_s be the cone of nonnegative
real solutions of the finite inequalities on its current names.
We use two elementary effective facts.

* A finite list of nonnegative integer vectors gₛᵣ generates this
  cone by nonnegative real combinations. Rational members use
  rational coefficients.
* Whether a positive solution exists, and whether an additional
  homogeneous inequality holds on all nonnegative integer solutions,
  can both be decided from this list. Use the sum of the generators
  for positivity, and test the inequality on each generator.

To see the first fact directly start with the coordinate vectors.
For each rational linear inequality L ≥ 0, keep generators with
L ≥ 0. For every p,n with L(p) > 0 and L(n) < 0 also add

    (−L(n)) p + L(p) n.

Indeed in any nonnegative combination passing the inequality,
match each negative contribution against available positive ones
until all negatives are paid for. A matched amount h uses the
added vector with coefficient h/(L(p)(−L(n))). The unused parts
have nonnegative sign. This works over the rationals if the input
combination was rational. Delete zero generators and clear
denominators. The construction also gives successive decompositions.
It covers redundant and zero inequalities.

A new generator restricted to the old coordinates lies in the
old cone. For each transition choose a positive integer d_s common
to **all current indices** clearing the denominators of the
expressions of these restrictions. Thus there are natural numbers
bₛᵣₜ satisfying, on the old variables,

    d_s g_{s+1,t} = ∑ᵣ bₛᵣₜ gₛᵣ.                                     (4)

Indices on the generators for the different systems are suppressed.
Set k₀ = 1 and k_{s+1} = k_s d_s.

Introduce auxiliary entries Z(s,r,j) in M for every generator
and internal level j of each system. Their ordinary instructions
are finite products

    Z(s,r,j) = ∏ₜ Z(s+1,t,j) ^ bₛᵣₜ.                                (5)

Some are **empty** products. The Z's themselves will not be
required to belong to the path. For a name i first present at
stage h define

    x(i,j) = ∏ᵣ Z(h,r,j) ^ (k_h gₕᵣ(i)).

At every later stage s reached by ordinary instructions at stages
strictly below s we have

    x(i,j) = ∏ᵣ Z(s,r,j) ^ (k_s gₛᵣ(i)).                            (6)

Indeed substitute (5) and use (4). This is why a name first
introduced late must have the **same accumulated scale** as the
old names when expressed at that stage.

## 3. Simultaneous installation

Start from an old finitely generated tolerance T₀ with distance
N from 0 to 1, using [Symmetric pins §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/symmetric-pins.md#2-several-paths-at-once).
Take a shortest path and apply ρ to put it in M. Write its entries
as a₀ = 0,…,a_N = 1. As a relation compatible with application
and reflexive, T₀ is preserved by any closed program on corresponding
inputs. Use both orientations of every new column edge and the old
generators to generate T by reflexivity and compatibility with
application. This is c.e. on syntax. One may use finite proof trees
with application, beta and the indicated generators, without any
transitivity rule.

At stage s inspect a finite and increasing budget of two kinds of
proofs, using only new names already present. The schedule must
eventually include every fixed finite proof on the actual texts.

1. A path from 0 to 1 in T of length less than N.
2. A divisibility of U into V in M, with a specific system and
   level where the inequality on their words **fails on some
   generator of the current cone**. To certify divisibility give
   a closed multiplier retracted by ρ and a beta proof.

Failed inequality at this stage is decidable for each *proof
candidate*. No negative answer to a beta question is needed.
If neither event occurs, give all the Z's for this stage the
ordinary instruction (5). A first event prescribes the following
alternative instructions for the **whole** stage, breaking ties
in a fixed order.

* For event 1 let Z(s,r,j) be aⱼ, for every index and every r.
  By (6), each mentioned column is the old column raised
  pointwise to a positive integer power. Indeed the exponent at
  i is k_s times the sum over r of gₛᵣ(i), positive by feasibility
  and independent of j. Raising to this power fixes the two
  endpoints and preserves T₀. Thus every new generator used in the
  proof was already in T₀, including under arbitrary applications.
  The alleged path contradicts its old distance.
* For event 2 set just the offending Z(s,r,j) equal to c, at
  the chosen index, and all others to 1. By (6) the two words
  become cⁱ,cˡ with i > l, their exponents the offending weights
  times the same k_s. This contradicts (1). No assumption is made
  about how the alleged multiplier depends on this very choice.

For explicit uniformity, use a program on the stage, enumeration,
generator and level with ρ around its answer. It branches on the
output of a finite numerical check at the stage. An ordinary
branch builds the finite product of the next-stage calls, which
are also wrapped in ρ. Empty products return 1. Give the check
the index of the actual check by numerical recursion on indices,
using the syntax builder for this whole recursive program to
compute the words in the proof tests. The check constructs
**syntax** and verifies finite proofs, without calling the
program on the next stage or asking whether any evaluation
terminates. Consequently the check is total. Ordinary closed
recursion realizes the next-stage calls. All identities justified
by unfolding are between beta classes and the retraction supplies
membership in M independent of the branch. This is the same
distinction between the two recursions as in
[Separated products §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/separated-products.md#2-one-product-for-every-stream).

Neither event is possible, proving the distance and all expansions
(6). If an actual divisibility holds, a finite proof is eventually
tested. At that stage it must pass the cone test at every relevant
index and level. Thus the right side of (3) holds. Conversely a
finite witness for each of the finitely many necessary implications
in (2) occurs by a common stage. In (6) each generator then has
exponent on the left at most its exponent on the right, giving
the multiplier directly. Mutual comparison makes all exponents
equal at a common stage and hence gives equality. Every nonempty
word has some positive weight in at least one group, so cannot
divide 1. Nor can it equal 0, since then an entry at a fresh
index would divide it, violating (3).

## 4. What fits in these products?

**Exact scope for named monoids.** In every internal level of this
one T, adjoining the external unit 1, (3) gives divisibility-reflecting
copies of **all** the following monoids. The copies are simultaneous,
with no mixed divisibilities except the componentwise ones.

* Use a commutative monoid C with a computable sequence of nonidentity
  generators, c.e. equality of words and only the trivial unit.
* Require cancellation and that uⁿ dividing vⁿ for any n ≥ 1 imply
  u dividing v. The latter condition is called unperforation of the
  divisibility order.

Divisibility in C is c.e. by trying words for multipliers. List **all**
its true divisibilities as Γ. To see the precise effect of (2) we
include the elementary argument. Write vectors of multiplicities
additively. Any linear inequality forced on the nonnegative integer
solutions of a finite list has its row, up to a positive integer
factor, equal to a nonnegative integer combination of the listed
rows and the coordinate rows. Rows are oriented with the larger sum
minus the smaller.

Indeed if the target row is h, append the constraint h·w ≤ −1.
Eliminate the coordinates successively over the rationals. Given
rows a·w ≥ b, keep the rows with zero coefficient in the eliminated
coordinate and add all pairs of positive and negative coefficients
scaled to cancel it. This is equivalent to requiring each lower
bound at most each upper bound. Any rational solution lifts by
choosing a rational coordinate in the interval, also for missing
bounds. A rational solution would give a nonnegative integer
counterweight by clearing denominators. Thus some final inequality
has zero left side and positive right side. It is a nonnegative
rational combination of the original inequalities, necessarily using
−h·w ≥ 1 with positive coefficient. Rearrange and clear denominators.

Consequently any implication (2) already holds in C. Multiply
the true divisibilities with the specified multiplicities, use
1 dividing each generator for the coordinate rows, cancel common
factors, and use unperforation to remove the positive scale. If
a finite cone had no positive weighting, some coordinate would be
zero throughout, by adding witnesses. That generator would divide
the identity by the same reasoning, a contradiction. So Γ qualifies.
The converse implication is by enumeration. This proves the claimed
copy with exactly the original equality since mutual divisibility
in a cancellative commutative monoid with trivial units is equality.

For arbitrary Γ, the products in (3) are cancellative and the
**ambient** order on them is unperforated. A common word cancels
in every weight test. One can divide a weight inequality by any
common positive integer. An implication of divisibility within
the generated monoid certainly holds in M.
In the application to C the reflected divisibility is **also**
internal, since a multiplier exists as a word of C. For a general
Γ a difference of nonnegative weight functions need not be given
by a word. For instance restrict to two names with 3 times the
first weight equal to 2 times the second. Their values have weights
2 and 3 in a common unit of measure. The difference 1 is not an
internal weight even though double that difference is. For this
example one may equate all remaining names to the first.
In either case no nonidentity product is idempotent. For a word containing a name,
the inequality double its weight ≤ its weight always fails at a
positive solution of each finite subsystem.

### Two examples and a test at a putative fixed point

1. Use finite formal sums of arbitrary closed beta classes with
   nonnegative **rational** coefficients, adding duplicates in
   each class. Equality on written sums is c.e. by finite proofs
   of a partition into groups with matching weights. This monoid
   has the indicated properties by coordinatewise comparison. Thus
   arbitrarily many coherent roots of each letter can be imposed
   while reflecting exact multiplicity in **each** beta class.
   This is on names. It does not improve the arbitrary-input
   program of [Separated products §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/separated-products.md#3-repetitions)
   to a closed one on the unquoted labels.
2. Let S be any computable injection of a numbered set with c.e.
   equality, with no periodic elements. On names i impose
   x(S i) = x(i)² and all identifications of equal names. On
   any finite diagram identified by actual equality the components
   are finite paths or singletons. Assign arbitrary positive weights
   at their roots and double along the arrows. Thus (3) embeds the
   action of S in the square map in each internal level. Two
   different points on the same path have different weights.
   Different components can have their initial weights chosen
   independently. More explicitly, on each full component choose
   one reference point and use its integer time as origin. Assign
   formal weight 2ᵗ at time t. A product divides another exactly
   when no component's total decreases. A failure is witnessed
   on every finite diagram by taking the offending component
   sufficiently heavy and clearing denominators. For sufficiency
   include finite paths connecting the finitely many relevant
   points in each component and apply the weight test.
   No algorithm for finding the components is needed.

This last application resembles [A111](../orbit-equivalences.md).
The extra requirement here is one action on one level realizing
the independent product orders, simultaneously over all systems.
One **cannot** add a fixed index in example 2. At the finite stage
certifying the loop, positivity already fails. Taking an arbitrary
computable self-map of the full beta quotient on names will not
evade that test. Such a map has a fixed point by the waiting-name
argument. For an explicit diagonal, use numerical self-reference
to make a closed evaluating term whose program obtains that term's
own text, computes the map on its name and returns the resulting
term. The returned term is beta equal to the original evaluator.

## 5. A control on the use of this construction

Even without the paths, requiring all the product diagrams at once
does not by itself contradict having two idempotents. In the
[monoid on names](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-joins.md#5-exactly-two-idempotents-on-computable-names),
the generator equations (5) can simply be instructions on fresh
letters. To ensure the letters at distinct sites are different
use numerical recursion with parameters and padding. No instruction
points back to an earlier stage, including through other programs,
since instructions for these letters only return next-stage
letters. All additional programs are allowed as multipliers.

Here is why (3) still holds there. For necessity, take a finite
equational proof of divisibility. Include all instructions it uses,
including finite witnesses for any zero rules on cycles. Evaluate
this finite table, sending letters reaching a cycle or the absorber
to the absorber and leaving the other unspecified letters free.
Evaluate the remaining letters by their definitions. Extend the
finite table on our letters as far as a common stage beyond any
of their own instructions used in the proof. Only finitely many
letters are needed since every product is finite. Thus their
values in the free monoid with zero are exactly the words (6)
on independent generators at that stage. Neither word is zero.
An arbitrary multiplier in the proof cannot defeat coordinatewise
inclusion. Sufficiency uses (6) directly. Here copies for different
levels are just separate copies. This control does not supply a
tolerance on a lambda retract.

## 6. Status and check

These are ordinary proofs. External ConePowers.lean, SHA-256
00fcddb1102eaeee6447ee57bf748e2eb2e29958840029f6fd7be68c5c7e59a6,
from formal/ at 6338c1f with Lean 4.33.1 by lake env lean --stdin,
passed. For an abstract commutative monoid with the given two
idempotents and a specified nonunit with no power zero, noReverse
rules out a reversed divisibility of powers. Given a common positive
scale and the power values of the names, testWords checks the
conclusion for arbitrary words with repeats and an unrestricted
multiplier. Both report propext and Quot.sound. The initial attempt
used a value in a rewrite instead of its recursion equation. Neither
the stage construction nor the connection to lambda terms is
formalized by this test.

The positive cone method gives many actual roots if the proposed
monoid exists. It excludes a direct inference of an extra idempotent
from having all these formal roots. To force a new fixed element one
would have to use more of the closed retraction, for example obtain
a program acting on the values that realizes a forbidden reversal.
No existence of the monoid and no new beta fixed count are asserted.
