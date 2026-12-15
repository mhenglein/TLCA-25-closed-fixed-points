# Two exits or one periodic input

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753567971) · [Rotation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753609436) · [Parity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753680661) · [All tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753747626) · [Review](../reviews/two-exits.md)

To rule out a finite fixed count above one, it would suffice to make the parity of **one** exit undecidable in the sense below. There is no need to force either verdict on an infinite computation. We show that this is exactly the problem of distinguishing the two finite exits of the [symmetric proof test](symmetric-proofs.md). It is enough to do this on a smaller family of programs commuting with a free operator, with no extra equations in their certificate.

There is a constraint even if only termination turns out undecidable on this smaller family. Any actual finite fixed set above one would then have to admit **a single infinite program acting like powers simultaneously on every finite rotation**, even after arbitrary transfers as in §3. The program has an open proof of commutation. On the original fixed set all its tails have to act as the identity. This excludes the [two variations of the operator parameter](shared-operator.md#2-the-two-requirements-on-a-proof) for these programs. We do not know whether termination is undecidable or whether these infinite programs exist.

Use finite untyped terms throughout. All equalities are by β alone except in the two expressly indicated theories on rigid names. Write S(F) for all closed fixed classes of a closed F. A classifier is partial computable on syntax and total and β-invariant on S(F), with integer outputs. A finite exhaustive list of distinct representatives gives exact classification by positive search. Neither the list nor the tests assume normal forms.

## 1. Two equivalent proof promises

For m ≥ 2 use these two problems. The extra equations generate contextual equivalence together with β, in both directions, with the indicated free letters kept rigid.

* **Several letters.** Given p on f and a₀,…,aₘ₋₁ with f p = p in the theory f aᵢ = aᵢ, report i if p =β fᵈ aᵢ.
* **One cycle.** Given q on g,x with gᵐ q = q in the theory gᵐ x = x, report n mod m if q =β gⁿ x.

The equalities defining the required outputs are ordinary β on open terms. Require termination on every promised input. In the infinite case any of the m outputs is permitted. One can ask separately that the answer respect equivalence in the indicated theory even in infinite cases. Searching for the proof suffices if no proof is supplied.

These are indeed the only alternatives to infinite unary outputs. Use [alignment](symmetric-proofs.md#2-the-two-paths-and-the-last-block). For one cycle mark maximal blocks gᵏ x and compare lengths modulo m. A β step replays since a block cannot supply a binder and reductions add the same number of layers to matched blocks. Confluence in the middle of a chain gives aligned β-reducts. Thus either there is a finite block or comparing q and gᵐ q exhibits m unary outputs of q followed by a term equivalent to q in the theory. Repeat. In the several-letter version match the same letter with lengths unrestricted and expose one layer. In either case a finite exit determines a unique answer, also invariant under the indicated theory.

### From letters to a cycle

Substitute λu.gᵐ u for f and gⁱ x for aᵢ. The periodic assumption gives every required equation. An exit fᵈ aᵢ becomes g^(md+i) x. Arbitrarily long ordinary unary prefixes yield arbitrarily long prefixes under the substitution.

### From a cycle to letters

Use Church tuples ⟨u₀,…,uₘ₋₁⟩ = λk.k u₀ … uₘ₋₁ with fresh k, and projections πᵢ. Set

    G z = ⟨π₁ z,…,πₘ₋₁ z, f(π₀ z)⟩,        v = ⟨a₀,…,aₘ₋₁⟩.

Substitute G for g and v for x, then project q(G,v) at coordinate zero. Openly, by the tuple projections,

    Gᵐ z =β ⟨f(π₀ z),…,f(πₘ₋₁ z)⟩.

This gives Gᵐ v = v in the several-letter theory. It gives the required fixedness there for the projected answer. An exit g^(md+i) x gives fᵈ aᵢ by ordinary β. An infinite input gives arbitrarily many f heads, since every m layers add one to the projection. Both substitutions respect the corresponding theories. This proves equivalence, also with the additional invariance requirement, and preserves the distinction between termination and infinite output.

### Relation to the entire fixed set

Suppose a classifier separates A,B in S(F). For two letters specialize to F,A,B and run the classifier. Report the appropriate letter at either of their labels and a default otherwise. For more letters do this repeatedly with B in just one position and A elsewhere. A finite exit gives exactly one B label. This yields theory-invariant answers on the entire promise. Conversely, impossibility of these answers even at one m would make **every pair** in every S(F) indistinguishable by such classifiers. In particular any two distinct members would force infinitely many. This implication uses actual exhaustion when applying it to the [fixed count](../research/problem.md).

In the other direction there is a limitation on direct coding. If p(t) satisfies the several-letter promise for every closed t, the outcome, including infinity and the exact finite exponent, is independent of t. Run at Ω. A reduction to a finite normal exit must erase all marked copies of Ω. A reduction to a prefix of f heads must leave any copies inside the remaining tail. In each case project to a reduction with free parameter, since the inert Ω cannot participate in a crossing redex. Then substitute arbitrary t. This excludes encodings by fixed λ syntax with a single supplied parameter. Computable constructions on the full syntax are a different matter.

## 2. One open equation

Use the [commuting promise](delayed-openings.md#1-the-end-of-a-normalizing-computation)

    T(g,g x) =β g(T(g,x))                                                 (1)

openly in the two names, with no extra equations. This qualifies for the cycle test at every m by iteration. The finite answers T =β gⁿ x have the same exponent at every modulus. The alternative is an infinite unary g computation. In particular the nonexistence of a partial computable procedure returning parity on finite answers and **some bit** on every infinite answer suffices for the negative direction of the original question.

Fix m ≥ 1 and use the same tuple operator G with F for f, interpreting m = 1 as G = F and π₀ as identity. The open formula of §1 shows that S(Gᵐ) consists of **exactly** the tuples from S(F)ᵐ, including at arbitrary nonnormal inputs. For m > 1 any solution is a tuple since it belongs to the image of Gᵐ. On an actual tuple fixedness is coordinatewise by projection. In particular if S(F) has k elements the count for Gᵐ is kᵐ. There is no use of tuple η on an arbitrary term.

Consequently under finite exhaustion every T in (1) gives computable tables on all these finite powers of the fixed set, simultaneously. Each commutes with rotation. Substitution of another such program for x composes the tables, since closed application respects β. Every finite answer acts by the same power of rotation at all m. Identity and all nonnegative powers occur. The full matrices of values require the finite list. For testing finite residues alone two distinguishable classes suffice.

## 3. If termination is undecidable

Suppose there is **no** decision of termination on the promise (1). Suppose also that some classifier χ distinguishes two members of S(F). Then there is an infinite T satisfying (1) and a single computable family of residues rₘ modulo m, compatible under divisibility, such that

    χ(H(T(G,v))) = χ(H(G^rₘ v))                                           (2)

for **all** positive m and closed G,v,H with

    Gᵐ v = v,                   H(Gᵐ z) = F(H z) openly in z.             (3)

Neither the tests nor the powers have to be bounded in advance. One can require (2) for any uniformly enumerable collection of such operators F with algorithms for their promised classifiers, together with the original χ. There is no assertion that classifier validity is enumerable. With exact labels (2) is equality of β-classes.

**Proof.** The two arguments of χ qualify by (1) and (3), since T(G,v) returns at m. Enumerate all test certificates. For any finite batch ask whether some n gives the label agreements in (2) with n used throughout. Check residues modulo the least common multiple of the moduli. All classifier calls here finish. A negative answer certifies an infinite computation, since a finite exponent would pass every test. If every infinite computation failed some batch, racing this procedure with ordinary normalization would decide the promise. Choose an infinite T passing every batch.

At each m take the rotations in §2, with H the first projection and with one B among copies of A, testing every position. They satisfy (3). The vector of labels determines exactly one residue, since B is distinguished from A. Compute it from T and the fixed data. Any finite collection of tests agrees with its prescribed residues by adding those rotation tests. This proves both (2) and compatibility. More generally, even without the undecidability premise a classifier gives a computable coherent extension of finite answers to all promised T. Process moduli 1!,2!,… in order. Keep the unique indicated residue when available and consistent with the preceding choice, and otherwise the least extension of the preceding choice. Reduce from a containing factorial for other moduli. This fallback has no claim to (2) off the finite cases.

**All tails.** Write T₀ = T and obtain Tⱼ₊₁ by exposing one g at Tⱼ. These open terms are computable from the chosen program. Cancellation at free g proves (1) for the next tail. At v as in (3) they are all Gᵐ-fixed and

    Tⱼ(G,v) = G^s(T(G,v)),                s = −j mod m.

The test with H after G^s satisfies (3) too. Thus Tⱼ passes (2) with each residue shifted by −j. The tails are pairwise inequivalent by taking m larger than the difference in indices and using the rotations. In any prescribed compatible finite list of moduli one may attain any simultaneous integer phase by going to a suitable tail. A single ordinary exponent across *all* moduli need not follow from compatibility.

In particular for every X in S(F),

    χ(Tⱼ(F,X)) = χ(X).

This cannot hold for any closed map on S(F) admitting both [parameter variations](shared-operator.md#2-the-two-requirements-on-a-proof) there. Indeed two applications of that map would have constant label by the common reset, but preservation of χ twice would distinguish A and B. Even one tail with the outer variation and another with the inner variation would contradict this argument. At an exact finite count all these tails would fix every member, with the open equations

    Tⱼ(F,z) = F(Tⱼ₊₁(F,z)) = Tⱼ₊₁(F,F z).

This is one way that actual exhaustion restricts the commuting family beyond individually selecting a terminal letter.

## 4. Why residues and composition do not decide termination on their own

Here is a control on computable names. It includes the infinite tail equations, simultaneous composition tables, and actual tests of all rotations as maps of finite sets. It does not realize the names by programs satisfying (1).

Use a commutative additive monoid with generator 1 and symbols bₑ,ⱼ for a machine index e and j ≥ 0. Measure any halting time h from 1. Include bₑ,ⱼ if no halt with h! < j has occurred. This is a decidable supply of symbols, by simulating j steps. When e halts at h impose bₑ,ⱼ = h!−j for all its symbols. For all e impose

    bₑ,ⱼ = 1 + bₑ,ⱼ₊₁

whenever the next symbol exists. Equality of finite sums is c.e. by the presentation. Ordinary nonnegative integers remain distinct. A sum represents an ordinary number iff each machine occurring in it halts. Indeed interpret in the group of finite integer vectors with a distinguished unit and one new independent basis vector vₑ per nonhalting e. Interpret bₑ,ⱼ for such e by vₑ minus j units, using the stipulated integers at halting e. This respects all relations and no nonzero positive coefficient of a new vector can disappear. Thus the finite case at bₑ,₀ is undecidable, by the ordinary halting diagonal.

Nevertheless the action on m positions is computable for every m. Simulate e for m steps. On seeing a halt use h!−j modulo m. Otherwise use −j since any later h! is divisible by m. Extend by addition and act by the indicated rotation on tuples over any finite alphabet. The equations hold, the rotations compose, and all moduli agree on overlaps. Even the first nonhalting symbol of each such chain acts exactly as exponent zero at every modulus. Replacing the factorial by a boundedly computed residue scheme requires the same care about later halts.

**Remaining question.** Can a genuine infinite commuting program satisfy (2) at every test of one finite exhaustive fixed set above one? In particular, can it avoid the two parameter variations on every tail? Excluding it alone would give a conditional result depending on undecidability. A direct obstruction to even one finite residue reader, or to the two-exit classifier in §1, would avoid that dependency. No such obstruction or finite example is proved here.
