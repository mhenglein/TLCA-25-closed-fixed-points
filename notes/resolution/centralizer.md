# One commutation test versus two

24 December 2026. #150. Draft base 4a4d1b5. All equalities are
pure beta. Multiplication in this note is composition at a free
last argument, with the result abstracted, so

    (P Q) b = P(Q(b)).

Use closed abstractions for members of a monoid. This permits
recovery from the equation at b by beta alone. A **constant** Kc
is λb.c with c closed. A term needs b if no reduct omits free b.
A zero has no abstraction reduct.

## Question and test

Can one use commutation to cut down the infinitely many
[idempotents](simultaneous-idempotents.md) under a nonconstant
idempotent A? Try two elements built with rigid operators acting
on the state. Check nested marks first since a common result
does not generally imply cancellation. Then check one element
alone, allowing it to force arbitrarily many leading binders.
For a finite set of solutions one must still realize these tests
by a single closed return to answer [Q001](../../research/questions/Q001.md).
Test that step against erasure, even for programs using the whole
candidate as an argument.

## 1. Exact counts

Use any idempotent abstraction A with A(b) needing b. Consider

    M = { A p A | p closed } = { Y | A Y = Y A = Y }.

Here and below the notation on the right includes the abstraction
requirement (automatic from the equalities). This is a monoid with
identity A. A(b) can even have an abstraction reduct.

* The center consists of A alone, with just one exception. If all
  closed inputs v give the same A(v) = k, the center consists of
  **exactly A and Kk**. These two are distinct by need.
* Two particular elements T₁,T₂ already suffice to exclude every
  other **nonconstant** Y from their common centralizer in M. In
  the exceptional case these two tests specify the entire center.
  In the other case one can add two constants with different values
  to do so.
* There are A in the exceptional case with every A(v) a zero,
  including on arbitrary open arguments. For **each** such A, any
  one element of M commutes with infinitely many idempotents of M.
  Thus even with idempotence imposed, the least number of tests in
  M for the two answers is two.

The last examples use P from
[Simultaneous idempotents §2](simultaneous-idempotents.md#2-passing-through-arbitrary-operands)
with the all-closed-input instruction J. No effectiveness of a
predicate for constancy on the closed quotient is needed.

## 2. Two tests

For expressions with just b available free write D ≤ E if E = L(D)
for a closed L. It is enough to take L an abstraction, possibly
copying or discarding its argument.

By [comparison](common-factors.md#2-right-factors-of-an-open-expression),
if two zeros have any common upper bound needing b they are
comparable. We need also this more precise rule for closed zeros
W,V and arbitrary open X,Y.

    W(X) ≤ V(Y)   implies   [ W = V and X = Y ] or W(X) ≤ Y.            (1)

Take a join of L(W(X)) with V(Y). Mark the whole W(X) on the first
side. Reducts of the mark cannot supply a binder, so the join is
built with ordinary syntax and disjoint marked reducts of W(X),
with b appearing only in marks. The second side ends with an
application of a reduct of V to a reduct of Y. If the mark is at
the root, separate the operator and operand in both histories.
Otherwise the entire right child has the same cover. Replacing
its marks by a fresh variable gives the second conclusion, even
if the cover is empty. Detached marks cannot contain local names
free. The proof does not require either X or Y to be a zero.

Choose two distinct closed zeros W₁,W₂ with

    Wᵢ(X) ≰ A(b)           for all X with at most b free.                (2)

Use a pair of waits as in [Common factors §3](common-factors.md#3-from-arbitrary-right-factors-to-an-image).
Jointly search at the actual two texts for either a beta proof of
W₁ = W₂ or a counterexample to (2), enumerating X and L as well.
On the first event answer with distinct closed normal forms,
say I and λx y.x. On the second event both answer with λt.I.
Use one deterministic priority for ties. This is a finite program
by numerical self-reference on the pair of texts and ordinary
evaluation of the chosen closed answer. The first event contradicts
confluence. The second would make A(b) lose b. Thus neither happens,
and each head search continues forever. One can in the same way
choose a computable sequence of pairwise distinct Wᵢ, using
different numerals as the first answers. A single search can
protect a whole c.e. list of specified expressions needing b.

Take Tᵢ = A Wᵢ A. For Y in M, commuting with Tᵢ is equivalent to

    Y(Wᵢ(A(b))) = A(Wᵢ(Y(b))).                                         (3)

Suppose Y(b) needs b. Then the common result needs b by the
[guard lemma](simultaneous-idempotents.md#2-passing-through-arbitrary-operands)
on the left. Indeed Wᵢ(A(b)) is a zero needing b. Compare the
two zero arguments. By (1) and (2), unless Y = A, the only
possibility is Wᵢ(A(b)) ≤ Y(b). If this holds for two different
indices, compare these two right factors of Y(b). Rule (1) now
forces the two W's to be equal or contradicts (2). This proves
the claim about nonconstants. In the sequence version every
nonconstant Y other than A passes **at most one** test.

If Y(b) loses b then Y = Kc for some closed c. In M one must
have A(c) = c. Commuting with the constants K(A(v)), which all
belong to M, requires c = A(v) for every closed v. Conversely
if the latter values all equal k, then every Y in M has Y(v) = k
on every closed v by Y = A Y. In particular Kk belongs and
absorbs on both sides, proving the description of the center.

## 3. One test

Here is a general criterion, including the case where a program
can inspect its argument. Take **any** T in M. There exists a
nonconstant idempotent Y in M satisfying

    T Y = Y T = Y                                                       (4)

if and only if Tⁿ(b) needs b for every n ≥ 1. Whenever there is
one, there is a closed beta-injection of all closed classes into
such Y's. Necessity follows from Tⁿ Y = Y. We prove sufficiency.

Use the particular self-application solutions of
[Guarded arguments §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/guarded-arguments.md#2-a-general-erasure-lemma)
for the rows

    B(X) = λb.T(X(b)),          C(X) = λb.X(T(b)).

Call the respective solutions L,R, so T L = L and R T = R.
The erasure lemma there states that if an expression using a
supplied solution loses a free name, it still does so with that
solution replaced by a high iterate of the row on a fresh variable.

First L(b) needs b. Otherwise Bⁿ(X)(b) loses b, hence also Tⁿ(b)
by setting X to I. Next R(L(b)) needs b. Otherwise Cⁿ(X)(L(b))
loses b, hence so does Tⁿ(L(b)) = L(b). These two uses are
separate. No inference that arbitrary nonconstant programs
preserve one another's dependence is involved.

By [Simultaneous idempotents §1](simultaneous-idempotents.md#1-an-exact-criterion)
there is a nonconstant D with D R L D = D. Put Y = L D R.
Then Y² = Y and (4) holds. We also have A L = A T L = T L = L,
and R A = R T A = R T = R, giving Y in M. Finally

    D = D R Y L D

by applying the sandwich identity twice. Therefore Y is
nonconstant. Every idempotent below Y is in M and still satisfies
(4). The injection follows from the same simultaneous theorem
below Y with an empty list.

In the examples of §1 with A(v) always a zero, every T(b) is a
zero by A T = T. If T is nonconstant its positive powers on b
are zeros needing b. Induct using the guard lemma and closure of
M under products. If T is constant, T = Kk commutes with all
idempotents below A. This proves sharpness.

## 4. Where a single return fails

With one of these examples one can specify every finite size m ≥ 2
by a finite system. Require m−1 entries to lie in the two-element
center by the tests above, then impose Yᵢ Yᵢ₊₁ = Yᵢ₊₁ at adjacent
entries. The tuples are exactly an initial block of A's and a
remaining block of Kk's. Either block may be empty. Recovery of
the entries is literal with a Church tuple and its projections.
All these constraints can be combined into one equality of two
tuples of expressions.

The last operation gives an **equalizer**, with expressions on
both sides. For m = 2 these two elements themselves cannot be
exactly the fixed set of any closed function F. Indeed F would
fix Kk with k a closed zero and also A with A(b) needing b. The
[one-hit erasure theorem §§1,6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#6-how-to-get-the-open-equation)
for the template λb.c gives a closed injection into its fixed
set. The alternative of a power sending a free input to that
template would force A to be constant. The same proof with a
Church tuple of such templates applies to m > 2, using the
all-Kk tuple and the all-A tuple. No obstruction is claimed
for arbitrary changes of representation.

## 5. Checks and limits

External inputs from formal/ at base 4a4d1b5, Lean 4.33.1,
lake env lean --stdin.

* FactorTests.lean, SHA-256
  d3b7958ed87d6af9d9df4c1fd5dd1c47b4b3d0071d5ebeea785328433e21e902.
  ComparableCuts.peel verifies (1), and two proves the comparison
  with both tests on the actual finite syntax. Its hypotheses
  include nonexistence of both factors in (2), need of Y(b) and
  existence of a common result needing b for each pair of zero
  arguments. It does not construct W's. Reported axioms propext,
  choice and Quot.sound.
* OneTest.lean, SHA-256
  0fc42465153cc86d06046bf753d85bcdadbe3223831394d430d5d0ddcc5bee2b.
  OneTest.stitch checks the algebra in §3 given associativity,
  the displayed identities, and the fact that nonconstancy of
  a product implies nonconstancy of its two factors. Reported
  axiom propext.

The remainder is ordinary argument, pending independent review.
These tests leave the original count open. A specific next
question is whether a closed change of representation with a
closed left inverse on the two answers can defeat the erasure
obstruction for the pair.
