# An exceptional parameter and a searchable cover

14 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/146#issuecomment-7716020627) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/146#issuecomment-7716259361) · [Stronger result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/146#issuecomment-7716547310) · [Hold](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-7716696373)

**Parked and conditional.** The argument below applies to all closed terms modulo β. It gives neither a finite count above one nor an exclusion of such counts. No searches on normal forms are assumed. The proof uses the [C021 list theorem](../research/claims/C021.md) and the searchable equation construction in [A105](joint-images.md). This is the ordinary argument. The working formal sources passed individual builds before the exploration hold was noticed and are outside the tracked tree. They have no full audit or clean replay.

## Which family would suffice?

There is a fixed value K such that every computably enumerable (c.e.) β-saturated predicate on two arguments is equivalent to E y x = K for some closed E. Choose a classifier J with one block consisting of terms whose first and second Church projections agree. This block is nonempty, c.e. and saturated. Take K = J⟨I,I⟩. By A105 §2 express the desired predicate as agreement of two functions on ⟨y,x⟩ and apply J to the pair of outputs. This works also on more arguments by pairing.

For closed F write S(c) for the fixed classes of F c. Seek a c.e. β-saturated relation D(c,x) such that

1. x ∈ S(c) implies D(c,x) whenever c ≠ K.
2. At K, every solution passing D agrees with a single B.
3. Some A ∈ S(K) differs from B.

In particular the first two conditions hold if every other row has a unique fixed class. Take B = Θ(F K) and test x = Θ(F c). More generally one can use x = B in the least closed applicative congruence adding c = K, searchable by finite proofs, provided this holds for every off-key solution.

## Proof and converse

Given any c.e. saturated P(y,x), use the tester and ordinary self-application to choose q with

    q y x = K   iff   P(y,x) or D(K,x) or D(q y x,x).

Here the tester takes an extra input for the recursive output. Define Q y x = F (q y x) x. Every fixed x forces q y x = K, since otherwise condition 1 triggers the last test. Hence the exact fixed set of Q y is S(K) intersected with {x | P(y,x) or D(K,x)}. For the reverse implication the first two tests already force q y x = K. In particular some fixed point passes D at K, by taking P empty and using the fixed-point theorem. Thus B is fixed there.

Taking P(y,x) to be y = K yields a new family with a unique fixed class B everywhere else and the same action on every closed input in the exceptional row. This is pointwise agreement, with no ω-rule. Consequently, for existence with prescribed exceptional action, a cover and uniqueness away from K are equivalent. Taking P(y,x) to be y = A and x = A yields precisely {A,B} at A and {B} at B. [C027](../research/claims/C027.md) gives all positive finite counts. No upper bound on S(K) was used.

## A failed source of examples

Every closed selector h solving all other rows must give h K = B. Indeed each of the predicates of c given by fixedness and by D(c,h c) is c.e. saturated and holds outside the class K. Omitting that class would decide it, contrary to [the zero avoidance theorem](zero-return.md). More generally, any c.e. saturated relation meeting the fixed set of every other row must contain (K,B). Apply the same argument to existence of a solution satisfying both that relation and D.

Even agreement of all selectors does not suffice. Let C be the [A108 operator](closed-choices.md) with infinitely many fixed classes and agreement of all pointwise choices there. Use the new key ⟨K,C⟩, still a tester value by changing the first component alone. Use F c = π₂c. Any selector solving the other rows solves all of them by the same cofinite argument. Restrict to c = ⟨K,t⟩ to obtain a choice at all t, hence agreement at C. But varying c = ⟨t,C⟩ keeps every C-solution fixed. Condition 1 forces D on each such solution for every t ≠ K, hence for t = K too. Condition 2 is impossible. This example and the recursive test were independently reviewed. The remaining gap is the existence of even one family satisfying all three conditions.
