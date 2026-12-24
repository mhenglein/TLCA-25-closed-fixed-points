# Which products become fixed after adding fixed equations?

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7919084661) · [Finite controls](../experiments/route-c/product_tests.py) · [Problem](../research/problem.md)

A commutative monoid M on a closed λβ retract with just two idempotents,
its unit 1 and absorber 0, would give [every positive finite count](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count).
Assume also that every subgroup in every applicative quotient of M
is trivial. Here we mean the image of M in a quotient of the closed
term algebra. [Symmetric pins §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/symmetric-pins.md#4-consequences-for-products)
gives this if multiplication after retraction at two free inputs has
no abstraction reduct, in particular if some member of M has none.

**Conditional obstruction.** Fix any computably enumerable collection
of β-valid ground rules, each from finitely many closed equations to
one closed equation. This can include [cancellation for any specified
closed β-injection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/boolean-extensions.md#7-a-test-with-one-equation-and-a-positive-proof-search).
There is a single computable sequence Xᵢ in M with the following property.
Impose k equations each naming a fixed product, optionally equating it
to another product. In the least λ-theory with those rules and equations,
**all fixed words** in the Xᵢ, 0, 1 are products of the named fixed values,
including the empty product, or 0. The bound 2ᵏ+1 is attained on k
distinct single letters. No extra fixed word can be obtained by waiting
for a word to settle. This says nothing about arbitrary closed terms
outside the words. Neither existence of M nor the full count is settled.

## Exact test

Write F(x) = ρ(x)² for retraction ρ. A word is a finite commutative
product, written as 0 if it contains 0. A row is A = B = A². Use B = A
to impose just fixedness. For any finite system of rows compute a record
for each query word W.

1. Return ZERO on 0. Otherwise start S at the letters occurring in W.
2. Activate a row if **either** nonzero spelling has all its letters in S.
   The empty product qualifies. If the opposite side is 0 return ZERO.
   Otherwise add all letters on both sides to S. Repeat to closure.
3. Return S and the exponents in W of the letters **uncovered** by the
   activated rows. Use zero for omitted exponents.

Two records coincide **iff** Fⁿ applied to both queries gives equal
results in this theory for some n ≥ 0. For the forward direction any
2ⁿ at least the largest letter multiplicity in any row suffices. Thus
squarefree rows give equality immediately, even for queries with repeats.
A word settles iff its record is ZERO or has no positive uncovered exponent.
Compare W with W² to see this.

For instance fixing xy and yz fixes xyz, even without fixing y. Fixing
x and xy still need not make y settle. Taking x = 0 leaves y free.
For rows only fixing squarefree words, a nonzero spelling settles exactly
when its support is a union of supports of rows contained in it.

## Why activation works

Work in the quotient. If e = e² = xy, then ex and ey are inverse in
the monoid eM with identity e. Triviality of its unit group gives ex = e.
Hence each active value absorbs every letter on both sides.

Put q = 2ⁿ as above. At every stage Wᑫ is divisible by each activated
value, and we can insert arbitrarily many copies of any covered letter
without changing Wᑫ. Indeed the side triggering the next row divides Wᑫ.
Original letters occur at least q times, and every new letter can be
inserted by a previous activation. This proves the invariant, including
the zero outcome. In the other case multiply Wᑫ by the product E of
the activated values. Each multiplication preserves Wᑫ by divisibility
and idempotence. Now E absorbs all covered letters, leaving E times
the uncovered powers scaled by q. Equal records give identical active
rows and the same result. If W was already fixed, W = Wᑫ. This proves
the asserted bound once we exclude coincidences between distinct records.

## One sequence defeats all extra proofs

Choose c in M with all powers distinct. Otherwise every power sequence
stabilizes by subgroup triviality (a repeating tail is a cyclic group).
The only limits are 0,1. The disjoint searches for a power equal to each
would classify every retracted input. A self-referential wait returning
the opposite endpoint on the first answer contradicts this, as in
[Finite joins §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/finite-joins.md#4-divisibility-required-in-the-two-idempotent-monoid).

Different records have an effective separating assignment in M.

* Use a non-ZERO closure S excluding some original letter of the other
  query, or use the non-ZERO one against ZERO. In the latter case the
  other query cannot start inside S unless it is literally 0, by
  monotonicity of activation. For different non-ZERO closures choose
  the orientation by the same monotonicity. Assign 1 inside S and 0
  outside. Active rows evaluate to 1 and both sides of inactive rows
  to 0. The answers are 1 and 0.
* For equal S with differing uncovered powers, change just one such
  letter inside S to c. No active row sees it. The answers are distinct
  powers of c and remain distinct after any common number of squarings.

Use one common search for a finite row system, two unequal records, a
time n and a proof of equality at n in the specified theory, on the
actual closed texts Xᵢ. On the first report each Xᵢ returns its assigned
value as above, defaulting to 0 outside S. Specifically take Xᵢ to be
ρ applied to the waiting program on numeral i. Compile these texts from
a proposed search index and use the recursion theorem for the index.
Generating a text never runs the wait. Proof enumeration is effective
since row instances are finite and the fixed rules are enumerable.
A report makes every premise true in β. Induction on the reported proof
makes the answer true in β as well, contradicting separation. So there
is no report. The rules must be chosen **before** this construction.

Finally with k singleton rows each subset has its own closure, all
covered, and 0 is separate. This proves sharpness. With no rows the
words form a free commutative monoid with zero, even under the rules.

## Falsification checks

Run `python3 -B experiments/route-c/product_tests.py`. On three letters
it compares partitions of 65 query words against all assignments to
0,1,c,c² in the free one-generator monoid with zero. It checks 1,036
systems of up to two squarefree rows and 3,082 systems allowing three
more repeated words. These test the separating assignments. The positive
proof above is needed for arbitrary quotients. In the monoid 1,t,0 with
t² = 0 the row fixing t² does not fix t immediately. In a cyclic group
of order three, x = y = g and z = g⁻¹ fix xz and yz while xyz never
settles. These algebraic controls explain both restrictions.
