# Infinite products and the equations that lose their shifts

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865180704) · [Closed histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865192554) · [Distances](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865246131) · [Review and replay](../reviews/deep-products.md)

A monoid with just two idempotents on a closed retract would give [every positive finite fixed count](finite-joins.md#2-from-finitely-many-idempotents-to-every-count). Here are two different requirements on such a monoid.

* In pure β, **each** a with nonrepeating powers acts by left multiplication as a shift on an integer orbit of distinct classes. One can choose a single a with disjoint such orbits indexed by **all** closed β-classes. There is a closed program for this family.
* Suppose also that some element has no abstraction reduct. In **every** theory maximal among those keeping the absorber 0 and unit e distinct, **every** complete backward orbit under left or right multiplication is constant. In fact each element admitting preimages to every finite depth under that translation is fixed by it. Even some changes of multiplier must have no effect.

In particular these extensions must identify distinct β-classes inside the monoid itself, with no need to recover the labels of opaque programs. The first result is a control against transferring that stationarity to β. We do not know how to exclude all such monoids. [Intrigila's question](../research/problem.md) is **open**.

Use all finite closed untyped λ-terms, including divergent terms. A theory here is an equivalence containing β and compatible with application. Write a product by juxtaposition only inside the indicated algebra. A retraction ρ satisfies ρ(ρ x) = ρ x for every closed x. We take a closed multiplication making its image M a monoid. Use p to multiply after applying ρ to both inputs. This gives associativity on **all closed inputs**. The additional condition used for the distances is that p(x,y) at distinct free variables has no abstraction reduct. It follows if even one member of M has none, by using that member and e as the arguments. No commutativity of M is required.

## 1. A distance for an arbitrary theory

Fix a theory R and closed s,t different in R. There is an extended pseudometric d on the R-classes, with d(s,t)=1, such that

    d(H(x₁,…,xₖ), H(y₁,…,yₖ)) ≤ maxᵢ d(xᵢ,yᵢ)                            (1)

for every closed program H of positive arity. For **every** closed associative product p as above with the no-abstraction condition, whenever u,v commute in R,

    d(u²v,uv²) ≤ d(u,v)/2.                                               (2)

This part needs the condition at free variables and associativity on closed terms. It needs neither a unit nor an absorber. We allow distance ∞ outside the component of interest. The relation d=0 is a theory containing R. If R is maximal separating s,t, then d is an extended metric there.

**Construction.** List the equations of R on closed syntax and let Rᵢ be generated over β by the first i. This list may be noneffective. Each Rᵢ separately is computably enumerable by finite proofs and separates s,t. On its classes take a tolerance Tᵢ, a reflexive symmetric relation compatible with application, with shortest path distance Dᵢ between s,t satisfying

    i < Dᵢ ≤ 2i+1,                 i ≥ 1.

Use [Symmetric pins §2](symmetric-pins.md#2-several-paths-at-once) with one pair. Its waiting programs search for positive certificates in Rᵢ, and the contradiction on a hit uses just β unfolding and substitution of equals. Thus there is no search assumption on R itself.

Pull back graph distance to written terms and divide by Dᵢ. Each distance obeys (1) by following the paths together, pausing at the end of shorter paths. Take a single convergent subsequence on all pairs by countability and compactness of [0,∞] with its point at infinity. The triangle inequality, symmetry and (1) survive the limit. Every R-equation holds eventually along the sequence, so the distance on that pair tends to zero and the limit descends to R. Maximality gives the last assertion since the zero-distance theory still separates s,t.

**The factor 1/2.** Commutation in R holds in every sufficiently late Rᵢ. Write L for the unscaled distance of u,v there. If 0 < L < ∞, take a midpoint on a shortest path and use the tolerance Tᵢ raised to power ⌈L/2⌉. By the [two-colour comparison](product-paths.md#2-what-happens-to-paths), the unscaled distance of u²v,uv² is at most ⌈L/2⌉. This comparison works in Rᵢ because the witnessing programs for the chosen midpoint come with β-identities, and the two inner products need only commute in Rᵢ. See [Symmetric pins §4](symmetric-pins.md#4-consequences-for-products). At L=0 use equality. For a finite limiting distance the L's are eventually finite along the subsequence. Division by Dᵢ makes the rounding error at most 1/(2Dᵢ). This proves (2), with infinite right side automatic.

## 2. How much of a power is enough?

Take s=0 and t=e in §1. Every x in the image monoid in R has distance at most one from 0 by multiplying 0,e by x. Thus the diameter is at most two. The image monoid is the image of the induced retraction on the quotient because every argument there has an ordinary representative.

Set mᵣ = (3ʳ−1)/2. For commuting u,v, r iterations of the transformation in (2) give

    ((uv)^mᵣ u, (uv)^mᵣ v).

Indeed m₀=0 and mᵣ₊₁=3mᵣ+1. The entries continue to commute. Consequently for **every** w in the monoid,

    d(u z,v z) ≤ 2⁻ʳ d(u,v)           if z=(uv)^mᵣ w.                    (3)

Right multiplication by w uses (1). One can instead take z=w(uv)^mᵣ and compare z u,z v. There is no need for w to commute with either factor.

**Cost in an equational proof.** More generally keep arbitrary s,t from §1. Suppose a proof from R and additional equations identifies s,t. Count a finite chain of contextual uses of the additional equations, in either direction and with R steps free. For link i suppose the equation used is as in (3), with factors uᵢ,vᵢ and exponent parameter rᵢ, or its right-handed version. Assume its factor pair is connected in R plus s=t by kᵢ contextual uses of s=t. All factorization and commutation hypotheses here hold in R. Then

    ∑ᵢ kᵢ 2^(−rᵢ) ≥ 1.                                                   (4)

Each context is a closed unary program, allowing constants. Thus d(uᵢ,vᵢ) ≤ kᵢ by (1) and the triangle inequality. Apply (3) along the given chain. Contextual chains suffice for ordinary theory generation because they form an equivalence and changing one argument at a time gives compatibility with application. In particular, recovering u=v from the single equation at depth r, taking s=u,t=v distinct in R, requires at least 2ʳ uses if it is possible at all. This is a bound on a chain, without sharing a derived equality for free.

**Arbitrary depth.** Every R separating 0,e has an extension still separating them in which the following implication holds internally, even for equations that appear only in the extension. For commuting u,v,

    z ∈ ⋂ₙ (uv)ⁿ M     implies     uz = vz.                              (5)

Here and below M denotes the image in the indicated theory. Take a maximal extension of R keeping 0,e apart and apply §1 afresh there. This accounts for any *new* commuting pairs. Such an extension exists by the maximal principle, since the union of a chain still separates the terms. In fact **every** such maximal extension satisfies (5) by (3), since d is faithful there. The statement with M(uv)ⁿ on the other side holds simultaneously. Arbitrary new factorizations are allowed and they need not be coherent as n varies.

In any such maximal extension,

    {z | az=z} = ⋂ₙ aⁿ M = ⋂ₙ closure(aⁿ M)                              (6)

for every a. Closures are metric closures inside M. One inclusion uses z=aⁿ z. For the other take u=e, v=a in (3). For each r the bound holds throughout the closure of a^mᵣ M since multiplication by a is nonexpansive. Let r grow. The right-handed assertion follows by left multiplication in the proof of (3). In particular a complete history zᵢ=a zᵢ₊₁ must be constant, since zᵢ₊₁ itself has preimages to every depth. The sequence need not be given effectively.

For instance x=a x b implies x=aⁿ x bⁿ for every n. It follows that ax=x=xb in these maximal extensions. Maximality for a different pair, say x and ax, would not justify this inference. In the metric separating that pair the distance from e to a could be infinite.

There is a useful case where (4) **does** give equality already in β or in any chosen R. If x=x²y then x=x⁴y³ and x²=x⁵y³. Use s=x,t=x². These elements commute and their first transformed pair is x⁴,x⁵. Right multiplication by y³ would recover s,t in a single use, impossible if distinct. Hence x=x².

## 3. Distinct shifts on actual closed terms

For this section drop the no-abstraction assumption. Suppose M has just the two idempotents 0,e. We can choose a nonunit c with no repeated power. To see existence, a repetition implies an idempotent power, by choosing a positive multiple of the resulting period beyond the start of periodicity. A positive power equal to e gives a unit. The tests for a positive power equal to 0 and for being a two-sided unit are disjoint because 0 ≠ e. They are c.e. on closed inputs after ρ. They cannot cover all terms. A program waiting at its own text for the first positive certificate and returning the opposite endpoint could never see a hit. Such a program uses the [ordinary self-reference on syntax](equivariant-numberings.md#1-setting).

**Every c with nonrepeating powers works for one orbit.** Make closed zᵢ in M by the following scheduled instructions. Arrange every candidate finite β proof

    cᵖ zᵢ = cᑫ zⱼ,                   p−i ≠ q−j,                           (7)

at a stage N ≥ i,j. The ordinary instruction at N returns c times the next call z(N+1). On a valid proof return e instead. More explicitly, use a numerical program knowing the code of the whole stream by the recursion theorem. Check a finite proof on the literal stream expressions at the indicated numerals. The closed λ implementation uses the numerical test, returning the product with the next call unevaluated on a miss. Retract each call so all results belong to M. No instruction needs to decide an inequality of λ-terms.

A first exceptional return at N would give zᵢ=c^(N−i) and zⱼ=c^(N−j) by finite unfolding. The two powers in (7) would then have different exponents, impossible. Thus zᵢ=c zᵢ₊₁ everywhere. Equal offsets give equal terms by expanding both to the same stage, and (7) proves the converse. In particular the integer k=p−i uniquely indexes the value cᵖ zᵢ. Multiplication by c adds one. These classes cannot reach 0 since it absorbs c. For a nonunit c they also cannot reach e, since a predecessor would provide a right inverse. Indeed c d=e implies d c is a nonzero idempotent and hence e. Under the no-abstraction hypothesis the [unit group is trivial](symmetric-pins.md#4-consequences-for-products).

**An entire family for one multiplier.** We give the details because a uniform construction for arbitrary c and a family indexed by ordinary closed β-classes have different requirements. Use [Separated products §§1–2](separated-products.md#2-one-product-for-every-stream) with one new test. Recall its letters g(y) and tails P(f,i) satisfying

    P(f,i) = g(f i) P(f,i+1)

at Church numeral indices. If P(f,i) divides a finite word of letters and tails, there must be a tail P(h,j) in that word with h=f as a term. Divisibility allows arbitrary left and right factors in M. These conclusions use disjoint tags for raw letters and streams, and a proof search at the first exceptional stage. They hold for all closed arguments, including terms that use the construction itself.

At a fresh set of stages test equality of two words having the same number of tails but different values of

    number of letters − sum of starting offsets of the tails.               (8)

Schedule each proposed proof at a stage N past all the offsets. At a valid proof return the tag function giving c on every letter and e on every tail. Choose c as above. This is one finite case distinction on the *tags*, regardless of the raw arguments. If this were the first exceptional stage, each earlier letter would give c by forwarding. Each earlier tail with offset i would give c^(N−i). Thus the words would give different powers, since the exponent on each side is (8) plus N times the common tail count. If the first exceptional stage were an old one, the old proof still applies. It uses only the ordinary returns at earlier stages and the specific instruction at this one. Hence all returns are ordinary. Unlike the general divisibility comparison for multiplicities in [Separated products §3](separated-products.md#3-repetitions), this equality test uses no commutativity. On a terminal answer even the interleaved factors are powers of one element.

Use I=λx.x, K y=λw.y with w fresh, and put

    f(y,x) = λn.n I (K y) x,
    a(y) = g(y),           Z(y,x,p−i) = a(y)ᵖ P(f(y,x),i).

Each Church numeral n gives f(y,x) n = y. Nevertheless the **term** f(y,x) determines both y and x. Apply to a fresh variable n and use confluence at its rigid head. This distinction also holds for unsolvable data. The recurrence therefore makes Z independent of the presentation of the integer p−i as a difference of naturals.

If two displayed Z values agree, the left tail divides the right word. The only right tail has to have the same stream term, recovering both y,x. Test (8) now recovers p−i. Conversely all inputs equal give equal outputs. The family is given by a single closed program on y,x and two Church numerals, using iterated multiplication. For each fixed y, left multiplication by a(y) adds one simultaneously on all these disjoint integer orbits. The multiplier itself has no repeated power, since otherwise multiplying the repetition by a tail would violate (8).

**Effect of §2.** In the no-abstraction case every maximal theory separating 0 and e identifies the entire integer orbit at each fixed y,x. In fact the same holds for every one of the first construction's orbits. This follows from (6) at all their positions. In β the integer orbits contain no fixed point of their translation. They are disjoint from the two idempotents in the no-abstraction case. The conclusion in the quotient does not assert that different orbits remain separate, nor that any new idempotent is forced there.

## 4. Next test

The genuine β orbits rule out the inference that arbitrary divisibility already forces stationarity. The equations of (5) still hold collectively in a separating extension, even when their premises were established by earlier uses of (5). The construction has no reason to preserve an extra cancellation rule or a finite exhaustive list of fixed classes.

Can finite exhaustion supply a contextual recovery of the original endpoints from these orbit equations, or more generally a proof violating (4)? It would suffice to rule out this monoid in the no-abstraction case. A reverse implication using the very extra cancellation property one wishes to preserve would not suffice. For operators outside the product construction even a source of the contraction (2) is missing.
