# Variable return times and periodic points

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7751436853) · [Time sets](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7751531432) · [Converse](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7751663887) · [Classifiers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7751760198) · [Review](../reviews/variable-returns.md)

In the [weaker transfer test](quotient-representatives.md#a-weaker-sufficient-test) can each input use a different positive number of steps? Every finite set of tests still has a **common** time. A genuinely variable time on the decoder image is equivalent, at a given finite count, to a closed program choosing a periodic point on every trajectory with one extra inequality. This yields restrictions on classifiers and examples where there really is no uniform time. It leaves [Q001](../research/problem.md) open.

All terms in the ordinary argument are closed up to the indicated parameters. Use β alone, including on nonnormal inputs. A periodic point returns at some positive time. Its least such time is its period.

## 1. Synchronization

Let H and B be computable maps to ordinary closed syntax respecting equality, and let F be a closed operator. The domain can be closed terms up to β, with or without a fixed finite set of new symbols. It can also be any precomplete numbering. Suppose every input x has a hit

    L(x) = {r ≥ 1 | Fʳ(H x) = B x} ≠ ∅.

**The time sets have the finite intersection property.** Each individual set is decidable nonuniformly. It is a singleton if B x never returns. Otherwise it consists of the first hit and all its shifts by nonnegative multiples of the period of B x. This description needs no effective test of least periods.

Suppose some finite list has empty intersection. Hardwire its individual tests. On the syntax of its own waiting input z search for a hit r by enumerating β-proofs. Output a list member forbidding r. Then z is equal to that member, a contradiction. We use the [closed-term totalizer and program recursion theorem](periodic-open.md#why-the-indices-cannot-be-chosen-effectively). Precisely, make a program with its own index e search at the totalizer's always available name for e. On termination that name denotes its output. With symbols use a closed evaluator with the symbols as fixed parameters. Equivalently totalize after abstracting the symbols and reapply them. For a parametrized family apply this argument on the parameter, so no precompleteness of a subset needs to be checked separately.

* A singleton forces one time on **every** input. In particular this happens if even one H x has a nonrepeating orbit.
* Otherwise every finite intersection contains arbitrarily large times. Advance a common hit by multiples of the product of the periods. Successive searches on longer finite initial lists give a computable increasing sequence of times eventually correct on each input.
* Equal H-values give equal B-values. On cycles of any two lengths the requested shifts must agree modulo their gcd.

### Consequence for the fresh-symbol obstruction

Recall the [one-index theorem](quotient-representatives.md#4-at-most-one-orbit). In a theory T generated along a path, h is injective and the listed bᵢ exhaust its fixed classes. Write [t] for abstraction of all symbols, V(t) = J [h t] for a code respecting T-equality, and F x = V(D x) on ordinary inputs. Take a fixed l ≥ 0. Suppose at all symbolic terms t some positive r satisfies

    Fʳ V(hˡ t) = V(hˡ⁺¹ t).

On the tests Wⱼ = Ω h U I … I of that theorem, there is a computable choice of hits rⱼ such that, with at most one exception,

    D(F^(rⱼ−1) V(hˡ Wⱼ))   and   hˡ⁺¹ Wⱼ

have equal V-codes but belong to different components even in the merged theory M. A component allows forward meeting at any two offsets.

Indeed, if there is a singleton, take its time everywhere. Otherwise search for two different hits on each probe and take the later one. Any two hits after the first have β-equal immediate predecessors on the calculated trajectory. Choose a common hit for two probes late enough for both. At this time the left term is produced by one template on the abstracted input. It respects the collision between the two β-distinct terms U,U′ identified by T, since V does. Consequently it cannot land in the required components at both indices. The choices here are nonuniform in the given system.

If all V-fibers on T are finite then a uniform time is compulsory even without any assumption on components. The infinitely many hˡ⁺ⁱ Ω are distinct in M by their unary depths. Starting at V(hˡ Ω) the calculation visits all their codes. With no uniform time that trajectory would be eventually periodic. The same reasoning works at any symbolic start with infinitely many distinct forward classes.

If the kernel of V is also an applicative congruence, just one of the cross-component collisions x,y gives an infinite fiber. Make an infinite Church pair stream constantly x by self-application. Replace entry i by y for each i, restoring the constant tail after it. All the streams are equivalent in the kernel since a finite prefix was changed. Projection distinguishes any two of these in M, and each has unary depth zero there since the head is a pair abstraction. Thus even their M-components differ. Neither this congruence condition nor finite fibers are assumed in the weak test.

## 2. When a single time on the image fails

Fix n ≥ 1. Use all theories in the weak test, including equality after an ordinary interpretation. Proper cycles of h are permitted. These two existence assertions are equivalent.

1. There is a weak transfer with n distinct anchors and **no common time on the image of D**.
2. There are closed G,K with exactly n G-fixed classes, satisfying on all ordinary inputs

       K x is a periodic point on the forward G-orbit of x,
       K x = G x  implies  G x is fixed by G.                             (1)

For example if G² x is periodic for every x take K = G². This includes a constant and, dropping finiteness of the anchor list, the pair swap. In the second example the action genuinely has proper cycles.

**Necessity.** The weak conditions are distinct V(bᵢ), D(V(bᵢ)) = bᵢ in T, and at every t = D x both the positive-time simulation Fʳ V(t) = V(h t) and reflection V(h t) = V(t) ⇒ h t = t in T. Every fixed x of F equals V(D x), so the two tests force D x to be a listed anchor in T. Conversely all anchor codes are fixed.

Use G = F, K x = V(h D x), closed by abstracting symbols before binding x. Apply §1 with H x = F x and B x = K x. Without a common time all K x are periodic. If K x = F x, reflection gives a fixed anchor class at D x, so F x is fixed. This proves (1).

**Sufficiency.** Starting with (1), first impose unbounded waiting times by [A120](periodic-open.md#3-losing-all-closed-laws-while-keeping-every-cycle). With Church pairs, first projection L, the classifier C and stable field c there, put

    F x = ⟨G(L x), C ⟨F,x⟩⟩,          P x = ⟨K(L x),c⟩.

The F-periodic points are exactly ⟨a,c⟩ for G-periodic a, with the same action on first coordinates. At all sufficiently late times j depending on x, Fʲ x = ⟨Gʲ(L x),c⟩. In particular P x is reached arbitrarily late and is periodic. If F x = P x then G(L x) = K(L x), so (1) makes F x fixed. For every r there is an x for which Fʳ⁺¹ x is still nonperiodic. This last assertion uses the [entry time exclusion](../formal/FrontierResearch/PeriodicOpen/Lift.lean#L160), stronger than mere failure of a power identity.

Now encode a second operator. Use four-tuples built of nested Church pairs, with projections d,p,q,w in order. Use a [C010](../research/claims/C010.md) classifier B on inputs ⟨u,t⟩, grouping u-periodic t by **both** p t and q t at a common u. These blocks are uniformly enumerable by finite β-proofs with the two keys and u as parameters. By projections two intersecting blocks coincide. Outside the blocks equality of outputs requires equality of inputs. Solve by ordinary self-application

    g t = (p t, q t, F(p t), B ⟨g,t⟩).

It is injective on every closed input. Equality of outputs implies equality of inputs or periodicity of both. In the latter case apply further steps up to a common multiple of their periods. Two g-periodic points with the same p and q have equal g-images by the classifier, hence are equal.

Use a fixed combinator to define s(u,v) = (u,u,v,z) with z fixed by

    z ↦ B ⟨g,(u,u,v,z)⟩.

Here and throughout the construction only one chosen solution for each such equation is needed, uniformly given by a term. If F a = a then s(a,a) is g-fixed. Conversely at a fixed t the field equations force p t = q t = F(p t), and uniqueness over the two coordinates gives t = s(p t,p t). Thus this list is exhaustive without any tuple η-rule.

Interpret h by g and bᵢ by s(aᵢ,aᵢ) for the complete list of F-fixed aᵢ. Let T be β-equality after this interpretation. Let J apply the abstracted term to the interpreting constants and read d. Then V(t) = J [h t] is the p-field of the interpretation of t. Use

    D x = s(F x,P x).

Consequently V(D x) = F x and V(h D x) = P x. This proves simulation, and the preceding equality test for F x,P x proves reflection since in that case D x = s(a,a) at a fixed a. The codes of the anchors are exactly the aᵢ, and D aᵢ = s(aᵢ,aᵢ) since P aᵢ is on that constant orbit. A common r on the image would make every Fʳ⁺¹ x equal to the periodic P x, contradicting the entry time exclusion.

The construction only requires simulation on the image. It interprets h by a pure term. It does not supply such an interpretation inside a path-generated theory. The no-common-time condition is **additional** to the original counting question.

## 3. Constraints on the cycle lengths

Assume (1). On each finite list of inputs K agrees with a single positive G-power, by §1. In particular G and K commute. On every cycle of period p the map K rotates by a common residue aₚ modulo p, independent of the cycle. A common time for a periodic point and a start that reaches that cycle also forces K to use that same phase at the start, measured from time zero. In particular K maps onto the periodic part, and (1) says exactly that aₚ ≠ 1 modulo p for all p > 1 that occur, given the periodic orbit condition. For the reverse direction a hit K x = G x already puts G x on a cycle.

For m ≥ 0, l ≥ 1 the closed operator Gᵐ Kˡ has the same periodic points as G. Every output is periodic for the new operator since it acts by rotation on the old cycles. Its fixed set is exactly the union of cycles with

    m + l aₚ = 0 mod p.

For finitely many prime divisors of the periods take m = 1 and l their product (empty product one). Then the fixed set is unchanged. Without a finiteness assumption, G K^(j!) agrees with G on every cycle of length at most j. Its extra fixed points have periods above j. No claim that some j excludes all of them follows just from arithmetic. For instance the compatible residues aₚ = 2 if all primes occur would make every positive m+2l divisible by some proper period. This is a test of the arithmetic, with no claim of realization by closed terms.

## 4. A limit on promise classifiers

Let A,B be distinct fixed points of a closed G for which **every orbit eventually repeats**. No K is needed. For p > 0 call a partial computable function successful at p if it is total and β-invariant on inputs satisfying Gᵖ x = x and gives distinct natural numbers at A,B. No requirement is imposed off the promise.

Given any procedure listing at most k candidate programs on input p, one can **compute a p where all listed programs fail**, even requiring p to be a multiple of any prescribed positive number. The procedure may list nothing or run forever after its final output.

Take k waiting terms zᵢ, with simultaneous access to all their names via the program recursion theorem and totalization. They perform the same deterministic search for m ≥ 0 and p as required with

    Gᵖ⁺ᵐ zᵢ = Gᵐ zᵢ                   for every i.

The search halts since each trajectory repeats and finite lists have common delays and common multiples of the periods. This gives the promised computable p before any answers from the candidates. Term i now waits for the i-th program at p and runs it on A,B and Gᵐ zᵢ. If the three calls halt and the first two disagree, output A if the third answer differs from the first, and B otherwise.

Any successful program would force these calls to halt. Then zᵢ is β-equal to the selected fixed point, so its m-th iterate is too. This contradicts invariance on promised terms. The argument is uniform in the listing procedure and the given bound k. It also applies to programs computing on any precomplete numbering with c.e. equality under a computable action. For bounded periods, a single common multiple already gives a promise on which **no** program succeeds, by using just one waiting term and that period.

This obstruction concerns menus across powers. A finite exhaustive list at p = 1 gives a classifier on fixed inputs by search and is compatible with the obstruction. The [periodic assignment theorem](../research/claims/C029.md) also supplies infinitely many disjoint proper cycles if the fixed set is finite with more than one class and all orbits eventually repeat. Neither implies a third **fixed** class. Can the separators exist nonuniformly at every power, even on names? In pure β, can finite exhaustion give a bounded menu for the power promises, or can one force an inseparable pair at power one without extending the promise?
