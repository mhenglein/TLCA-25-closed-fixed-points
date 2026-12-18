# What the product equations force on raw closed inputs

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7837087014) · [Unit test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7837373424) · [Classifiers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7837516491) · [Review](../reviews/raw-products.md)

**Update, 18 December 2026.** [Tree presentation §4](tree-presentation.md#4-the-raw-product-and-the-stop) settles the question below for this implementation. Even the singleton instances of the return rule give two independent readings at every pin. All d(w) coincide. The conditional tests below are preserved as originally investigated.

We can impose a retraction and a commutative monoid operation using all closed terms directly. Does zero stay different from the unit, and can they be the only idempotents? A positive answer to both questions for one presentation would [give the whole spectrum](finite-joins.md#2-from-finitely-many-idempotents-to-every-count).

* There is an exact test by marking letters. Collapse has a finite witness. To exhaust the idempotents one must also show that each proved idempotent has a forced bit in all Boolean evaluations.
* If zero and unit stay different, the space of evaluations is effectively homeomorphic to the space of binary diagonally noncomputable functions. This remains true after any effective closed restriction leaving at least one evaluation. In particular no unique or finite nonempty set of such evaluations is possible. If a computable split on a fixed-point promise exists, the extension space in §4 still has this complexity.
* On a monoid with a closed retraction, distinct zero and unit and finitely many idempotents, every nonconstant closed observation must keep every closed payload up to reduction. In the literal implementation below even the printer structure alone forces this. A test excluding the [numerical labels](delayed-names.md#2-labels-with-literal-numeral-fields) therefore misses this implementation.

These are ordinary proofs and separate [focused checks](../reviews/raw-products.md). Neither separation nor exhaustion follows. [TLCA 25](../research/problem.md) is **open**. Equality of terms always means pure β, including throughout on inputs without normal forms.

## 1. A ground presentation with a closed return

Use finite words on letters [X] for arbitrary written closed terms X, and a separate letter z. Write 1 for the empty word. Pack a word by a literal list of Church pairs with distinct normal tags for nil, a z entry and an ordinary entry. The ordinary entry contains X itself as an operand. For example with ⟨a,b⟩ = λu.u a b and distinct Church numerals use

    pack(1)       = ⟨0,I⟩
    pack(z w)     = ⟨1,pack(w)⟩
    pack([X] w)   = ⟨2,⟨X,pack(w)⟩⟩.

A β equality of packets preserves all kinds, length and ordinary letter classes, by projections. We can form the packet of a fixed word pattern with closed arguments by a λ-term.

Let J be a list classifier, d(w) = J(pack(w)). Use the [literal syntax construction](congruence-feedback.md#3-self-reference-and-exactness) **without** the optional extra links of the guard. Print packets for every instance of the following word equalities in every concatenation context, with repetitions allowed.

    a b = b a             z a = z             [d(w)] = w

Here a,b are letters. Allow any extra computably enumerable (c.e.) word equalities, also in all word contexts. These can depend on the actual finite syntax of J. To spell out the installation, use the [six and four binder list](moving-stop.md#1-the-observations). From the code of one numerical program form the syntax of its list by guarded evaluation and forward decoding of the two indicated finite packets. At unused stages both packets are empty words. By the recursion theorem the program knows the resulting syntax and enumerates the required links. Only bounded simulations of enumeration are needed at a given stage. At a free numerical variable use application guards to make the print terms normal. At a supplied numeral remove the guards first and print the finite syntax by forward reduction. No quotation of arbitrary arguments is used.

Write E for the least monoid congruence on words containing the specified equations and [X] = [Y] for X =β Y. Then

    d(u) =β d(v)   iff   u E v.                                           (1)

Indeed the list realizes the least equivalence containing β and the printed links. On a path between packets every section between links consists of a β comparison between packets, so the projection test applies. Conversely all contextual steps have been supplied, including changes at individual letters by β. There is no extra closure of the **input relation** under λ contexts.

Put r(X) = d([X]) and m(X,Y) = d([X][Y]). These are closed programs. The third equation gives r(d(w)) = d(w) and m(d(u),d(v)) = d(uv). Thus the image is precisely the word quotient, a commutative monoid with 0 = d(z) absorbing and unit d(1), possibly equal. In particular r is a retraction on all closed terms, and m(X,X) has exactly the idempotents as its closed fixed classes. The equations are pointwise. No open lifting of a closed law is used.

## 2. Two finite tests at an idempotent

From a word v mark all its letters. Whenever all letters on one side of any equation have been marked, mark all on its other side. Use both directions, allowing an empty premise. Include β comparisons on raw terms and the equations for z. Use the least closure. Each mark has a finite derivation. A stage with only finitely many relators only needs the letters mentioned or supplied initially. Contexts need no separate treatment.

**A word u has all its letters marked exactly when u divides some power of v in E**, allowing the zeroth power. Every initial letter divides v. Divisors of powers are closed under multiplication by adding exponents, so they propagate along equations and to factors. Conversely the property of having all letters marked is preserved across every contextual step. Apply this to an equality vⁿ = u w.

A character means a homomorphism to {0,1} with multiplication, sending the separate zero and the unit to 0,1 respectively. When z is unmarked, the indicator of being marked is itself a character on letters and extends by products. In particular the constants separate iff z is never reached from the empty word. Equivalently there exists a β-invariant bit p on closed arguments with

    p(d(w)) = product of p(X) for [X] in w, with any z contributing 0,

respecting the extra equations on words. This is a statement about an arbitrary assignment of bits, with no λ implementation required.

For a word v with v² E v, the two tests are exact.

1. Its class is the unit iff its letters are all marked from the empty word. A unit idempotent is the unit of the monoid.
2. Its class is zero iff starting from v marks z. An idempotent with a positive power zero is zero. A zeroth power zero implies the whole monoid is trivial.

Equivalently, given separation, a third idempotent is precisely an idempotent whose bit varies across characters. The two witnesses for variation are obtained by starting at 1 and at v. More generally distinct idempotents have different divisor sets. If e divides f and f divides e then ef = f and ef = e. Thus distinct idempotents are separated by characters, including when the idempotents are incomparable.

A rule assigning zero to every circular presentation fails. Even [d(1)] equals its square. Nor is it safe to act on the first idempotence proof if neither test has fired. For example the finite presentation a² = a with the zero laws admits the later equation a = 1 while keeping 0,1 separate. Assigning a = z early would destroy this option. This finite example concerns the inference about partial tables. It makes no claim about the order of proofs in a particular λ implementation.

## 3. How many evaluations must remain?

Enumerate closed syntax effectively without repetitions, up to renaming of bound variables. An effectively closed class of bit assignments is given by a c.e. list of forbidden finite patterns. Emptiness after prescribing finitely many bits is c.e. Indeed search for a finite collection already impossible by a truth table. If there were arbitrarily long locally permitted prefixes, finite branching would give an infinite compatible assignment.

Here is the general statement used for the characters. Let C be **any nonempty effectively closed class** of β-invariant bit assignments on closed syntax. Suppose two terms b₀,b₁ have prescribed opposite values throughout C. This applies to the characters at d(z),d(1), imposing β by enumerating finite proofs and imposing each word condition by truth tables.

### Independent closed arguments

There is a computable sequence of closed terms Wᵢ on which *all* bit assignments occur in C. Further, none of the Wᵢ has an abstraction reduct. Use [waiting names](equivariant-numberings.md#1-setting). All Wᵢ share one deterministic search, using their own literal syntax.

* Search for a finite assignment to distinct indices i that cannot occur at the Wᵢ in C. On a first such report return b of the requested bit at each mentioned index, b₀ elsewhere.
* Also search for any abstraction reduct of a Wᵢ. If this report is first, all Wᵢ return Ω = (λx.x x)(λx.x x).

The recursion theorem on an ordinary index for the search suffices. From the index one can compile the closed terms using numerical simulation and decoding. Neither search needs to evaluate the terms it mentions. Returning means equality by β on this branch. A first report of the first kind would make every member of C satisfy the forbidden choice. A first report of the second kind contradicts confluence because Ω only stutters. There is no report. Finite feasibility gives simultaneous realization by compactness. The construction works uniformly with extra finite decisions that leave C nonempty.

### Exact comparison of the spaces

For a fixed acceptable programming system put

    D = { g ∈ {0,1}^ℕ | g(i) ≠ φᵢ(i) whenever φᵢ(i) halts }.

A nonbinary output imposes no restriction. D is nonempty by choosing a permitted value at each coordinate. For background on binary diagonal avoidance and separating sets see [§3, Theorem 3.20](https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf#page=33). Here is a direct back-and-forth proof that C and D admit **mutually inverse truth-table maps**. In particular each bit in either direction needs only a computable finite list of input bits specified before seeing any answers.

Both classes have the following resource. Given a partial computable prescription of a bit, even one depending on the new coordinate's own index, effectively choose a coordinate w forced to this bit throughout the class if the prescription halts. For C compile a waiting term returning b of the bit. For D choose an index outputting its complement on the diagonal. Self-reference is just the recursion theorem in each case.

Consider two nonempty restrictions A,B of the two classes by finite decisions. At an ordinary coordinate n of A match a coordinate w of B as follows. Use the resource of B with one deterministic search.

* If the first report says A has no member with bit i at n, prescribe 1−i at w.
* If the first report says B has no member with bit i at w, prescribe i at w.

The second case is impossible by nonemptiness of B. In the first case both sets of possible bits are the same singleton. Without a report both sets are {0,1}. Thus the possible next bits **agree exactly**. Restrict both sides to the chosen common bit.

Starting with C,D, alternate sides, requesting ordinary coordinates 0,1,… in order on each side, even if decided before. A path on either side determines the transcript by reading the selected coordinate on that side at each step. Every finite transcript so obtained leaves both restrictions nonempty. Compactness and coverage of all coordinates give a unique path on the other side. The same searches from that path reproduce the transcript. To bound the queries for bit n, generate the finite branching tree of transcripts until that ordinary coordinate is requested. Coordinate compilation is total even on infeasible prefixes. It builds a program and never waits for its prescription to halt. Hence these are truth-table maps, in particular a homeomorphism.

This applies unchanged after imposing any further c.e. list of forbidden patterns preserving nonemptiness. There can be no isolated evaluation. In particular a proposed effective restriction leaving just one evaluation would have to be empty. This does not forbid a distinguished **c.e.** set of positive letters, such as all units. Enumerating its positive bits gives no procedure for detecting all its negative bits.

## 4. Why this does not refute a classifier on fixed inputs

Take any closed F. Suppose a partial computable test, defined and β-invariant on all inputs with F X = X, takes both bit values there. A finite list of distinct exhaustive fixed representatives of size at least two would give such a test. Choose representatives b₀,b₁ giving the two values. Consider the class of **total** β-invariant assignments c agreeing with the test on the promise and satisfying

    c(F X) = c(X)   on all closed X.

This class is effectively closed. Restrict the promised computations by first enumerating fixedness proofs. It is nonempty. The components for the displayed equations are given by Fᵐ X = Fⁿ Y for some m,n ≥ 0. This is an equivalence since a later meeting can be reached by advancing the earlier one. Two fixed classes in one component agree. Assign the prescribed bit to any component containing a fixed point and either bit to any other component. Section 3 applies.

Moreover one may interleave the Wᵢ of §3 with starts of actual **complete backward histories** Uᵢⱼ, j ≥ 0. In the first search test finite demands at both kinds of coordinates, Wᵢ and Uᵢ₀. Keep the abstraction search only for Wᵢ. Use one stage enumeration with a deterministic first report. Through stage j, Uᵢⱼ checks for a report. With none so far use

    Uᵢⱼ = F Uᵢ,ⱼ₊₁.

On a first assignment report at h ≤ j use the requested fixed b at that row, with default b₀. On an abstraction report use any default. A bounded test at j suffices, using recursion to produce the next term. If there were a first assignment report, each requested start would equal Fʰ b = b. The same contradiction works. Thus all the displayed history equations hold in β. By joint independence every one of these components is distinct from all the others and misses **every** fixed class. This holds even if a component contains a proper cycle. Compare [the periodic assignment argument](choice-orbits.md#1-one-array-for-different-operators).

Thus even under the assumption of computability on the promise, the full extensions would carry all this complexity. For the monoid, the character conditions are stronger than invariance under squaring. They require each product bit to be the meet of its factors. If just the two distinct constants are idempotent, the split assigning them their own bits still extends to such characters by §2.

## 5. A test using missing subterms

Say W misses M cofinally if every reduct of W has a further reduct containing no reduct of the closed M as a subterm. Suppose a monoid on a closed retract has distinct zero and unit and only finitely many idempotents. Allow even a noncommutative product. Then **any nonconstant closed observation on any positive finite power of the monoid has no value missing any M cofinally**.

Indeed take F(X) = r(X)². Its fixed set is the finite set of idempotents. Hence the closed program S of [Delayed names §1](delayed-names.md#1-a-fixed-point-outside-all-classes-missing-a-payload) has a collision. For an observation H and a tuple d where H(d) differs from its value at the zero tuple, observe X by

    K(X) = H(r(X) d₁, …, r(X) dₖ).

The two answers occur at the fixed 1 and 0 respectively. If either missed any M cofinally, the collision theorem at that fixed point would give K(Fⁿ x) openly constant for some n, impossible by the same two inputs. This covers all values, since at least one differs from the zero-tuple value.

### The printer already passes this test

In §1 neither a finite count nor a proof of separation is needed for the conclusion. We give the argument for one coordinate. For several, keep the others fixed and change one at a time. The output remains the same throughout when it misses M cofinally.

Write P(X) = pack([X]). In the literal list for J suppose only that a packet P(Z) with Z = Ω M occurs as a print, up to β. In §1 one may print it by the third equation with w = [Z]. Take an expansion containing the old wrapper a P(X) and a separate control wrapper a P(Z), under the outer binder a. It suffices to replace the control operand by its indicated β-equal value since only the class of the starting term matters. For literal slots one can also choose the forward decoder of §1. Expand to the address by front steps, choose the required end by a front or a back, then decode the selected print. Use the same expansion for every X. Write the resulting presentation as

    C_X = λa.B(a; a P(X), a P(Z))
    D_X(R) = B(R; R P(X), R P(Z)).

Here B(a;u,v) is a finished field with just the two whole wrappers replaced by fresh distinct variables u,v. Other occurrences of a may remain. A field has no abstraction reduct even with an arbitrary term R for a. It suffices to consider a literal closed X and any other literal closed Y.

**Slot fact.** A reduction of D_X(R) to T has an endpoint decomposition, up to fresh names,

    T = N[L,K],                 B(R;u,v) →* N[u,v],
    R P(X) →* L,               R P(Z) →* K.

The two slots persist once each, as disjoint proper subterms. This applies also under other binders. For justification use the [unfinished field comparison](ordered-links.md#2-actual-joins-including-unfinished-reductions) on a single path. Factor the stage through the weak head prefix to its actual stop. The six-step front moves the old operand whole to a child. The four-step back leaves existing children intact. No head step consults R. At a stage stop with at least two operands, the wrapper operand and the tail reduce separately. With just the tail left, open the remaining binder with a fresh variable. The body now has the previous operand in a new child, and the actual tail is still a separate argument. Recurse in the smaller body and argument. A nonempty tail is a permanent application and splits. An unmarked terminal has no old slots. This proves the fact by induction on endpoint size, replaying with variables for the two operands. The exterior path can be taken with its root weak head prefix first, then with reductions restricted to the operator and operands. In particular the root at the stop is an application. The terms in the slots need no normal forms.

**Comparison.** For the fixed X,Y use a relation on possibly open terms given inductively by variables related to themselves, ordinary abstraction and application congruence, and the following two clauses.

    C_X →* T                         gives  T related to C_Y
    D_X(R) →* T   and R related to R′ gives  T related to D_Y(R′).

It is stable under simultaneous substitution of related terms, by induction. Here C_X,C_Y are closed, and in D only R can have free variables. A left reduction can be matched by zero or more right reductions preserving the relation. For work within a special clause absorb the reduction. For a root step at a structurally related application, if its operator uses the abstraction rule use substitution. If it uses the C clause, apply C_Y on the right and use the D clause. The reduced body on the left with its argument substituted is a reduct of D_X at that argument. The D clause cannot supply an abstraction. Interior steps use induction.

Suppose T is related to T′ and T contains no reduct of M. We claim T =β T′ by strong induction on the size of T. Structural cases follow at once. The C case is impossible since under the binder the control wrapper a P(Z) retains a reduct of M. Use the slot fact with the binder name free.

For the D case take the displayed decomposition. The path to K erases Z because the head Ω cannot reveal a binder and every reduct of Z still contains a reduct of M. Hence R P(x) →* K at fresh x, following the Z supplied in that packet only. Simulate this path starting from the related R′ P(x). Apply induction at the **proper subterm** K. This gives R′ P(x) =β K openly. Thus both old and control operands on both sides equal K, and L =β K.

For the rest of the field, simulate B(R;u,v) →* N[u,v] against B(R′;u,v). At its root take the same weak head prefix on both sides. Indeed only the normal generators drive that prefix and their arguments are related structurally at each stop. The remaining reductions are inside the operator and operands, so this simulation ends with a **structural application** at the root of the relation. Every proper subterm of N[u,v] is smaller than T and contains no reduct of the closed M. Replacing the two subterms by variables cannot create one. Apply induction on the two parts of that application to conclude B(R′;u,v) =β N[u,v]. This argument also covers the case where both slots at the endpoint have size one. Restoring the two arguments, both equal to K up to β, gives T′ =β T as claimed.

Finally reduce H C_X to a term missing every reduct of M, possible by cofinal missing and confluence. Simulate from H C_Y. The comparison proves H C_Y = H C_X. Since Y was arbitrary and C_Y = r(Y), the observation is constant on the image. Thus the simple failure of the numerical implementation cannot decide §1.

## 6. Outstanding step

In the delayed monoid on [program letters](finite-joins.md#5-exactly-two-idempotents-on-computable-names), each letter receives at most one instruction, and finite partial tables can be evaluated by substitution after assigning zero to cycles. Section 1 loses this feature. An arbitrary X can meet d(u) and d(v) at different reducts. Both readings then prescribe a value for the letter [X]. Even if X occurs as an operand of a comparison with a smaller endpoint, combining two such comparisons through X can require a new join. The smaller-endpoint induction for [literal nested labels](delayed-names.md#2-labels-with-literal-numeral-fields) no longer applies. In parallel rounds a rectangle gives a sum of the two budgets when composing through X. Two separate bounds below the original budget do not bound that sum below it.

The tests tried here do not prove that z remains unmarked or that every idempotent has a forced bit. The guard of [A149](congruence-feedback.md#4-what-the-guard-excludes) cannot supply separation. If used, the guarded r itself has only one fixed class, so the quotient collapses. The next question is whether a different implementation can prevent a raw name carrying conflicting prescriptions **before** taking this join. Any proof by finite partial tables needs to handle the aliases, even for the test at the empty word.
