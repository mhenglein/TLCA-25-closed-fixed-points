# The first failure after changing one copy

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849106040) · [One operator](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849300269) · [Shortest display](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849342276) · [Review and tests](../reviews/finite-damage.md)

Can a finite proof of fixedness tell us how many levels to check after damaging one occurrence of a fixed point? The proposed use in [§95](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#95-replacing-leaves-independently) is to recognize an unwanted solution while proving that two intended solutions stay separate. Here are two obstructions in pure β.

* There is **one closed operator with exactly one closed fixed class** for which all finite depths after a single change form a Π⁰₁-complete test on a computable family. Every original spelling reduces from the **same term**, and every changed site originally contains the same literal P. One can supply proofs of the fixedness and equality of the originals. The operator is held fixed throughout this test.
* Across operators, the changed site can be the **only occurrence of P**, on a shortest display when one exists. There is no uniformly computably enumerable sufficient test for all depths which handles even this one change whenever the original spelling represents a **third** fixed class. The failure occurs with an arbitrarily large gap between that shortest depth and the least depth among the prints. We also specify how the full count varies.

These are ordinary proofs using the single normal list of [Earlier releases](earlier-releases.md). The second example uses that family itself, with a new choice of site. The first uses a different register and controller. Neither proves an obstruction for the particular program accepting only negative certificates. [TLCA 25](../research/problem.md) is **open**.

## 1. What the depth sees

All terms are finite. Write = for β-conversion, →* for forward reduction and use fresh names. Take

    I = λx.x,       K = λx y.x,       E = λx y.y,       ⟨x,y⟩ = λc.c x y,
    Ω = (λx.x x)(λx.x x),             s(n) = λb c.c n,   tⱼ = sʲ⁺¹(K).

Use the [single list](earlier-releases.md#2-the-list) with parameters p,q. Under a field binder a use the templates

    G(t) = q p q a t,             H(t,x,v) = p p q a t (a x) v,
    B[x] = λa.H(t₀,x,G(t₀)),      F = λx.B[x],
    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (G(s(t)))) v),
    g = λp q a t.H(s(t),U(t),G(s(t))) G(t).

Inside the templates V,U use p,q free, then bind them as shown in f,g. Install p=f,q=g in the other expressions. A finished field is the binder over a stage H at address zero with the installed normal generators and the indicated numeral. At address j the tail is G(tⱼ) or a stage at j+1 applied to a tail at j, recursively. Payloads x in the wrappers a x are arbitrary, keeping enclosing names free. We use the same terms at all depths.

A front block of six head steps adds V(tⱼ) at j and moves the old wrapper into a new first child. A back block of four steps adds U(tⱼ) in a new last child. Thus

    B[V(tⱼ)] = B[U(tⱼ)].

Use j equal fronts to descend with the old wrappers, then a **back on the V side** and a **front on the U side**. Every old wrapper persists. To recall the reading argument, stage stops have six down to one pending operands through a front block. On reaching a six-operand stop the wrapper and tail reduce independently. A stage cannot reach an abstraction, so the root of a nonempty tail cannot contract. The immediate operator at an unfinished terminal can still reach an abstraction and hence the block must complete to meet such a tail. By exact weak head factorization and recursion on a finished target these blocks describe the old slots and all additions, even if work inside arguments was done first. Completing any partial blocks and working inside the tails gives finished extensions of arbitrary reducts of a finished field. See also [Ordered links §2](ordered-links.md#2-actual-joins-including-unfinished-reductions) for the unfinished stops.

Depth zero imposes no condition. Depth n+1 requires a reduction to a finished field with **every** payload of depth at least n. Write d for the supremum, possibly ∞. In both constructions all raw prints represent the same S with S →* B[S]. By iterating this last path, S and hence each term reducing to S has every depth. More generally d is β-invariant, and for any exhibited finished field

    d(field) = 1 + min { d(x) | x a payload }.                            (1)

For clarity, prove this at successive thresholds. At threshold n, assume β-invariance and that S has this depth, hence so do all prints. At n+1 join a witness with any reduction of its source, and finish the witness side again. Old payloads have only reduced and new ones descend from prints. This proves forward stability, and prepending gives the reverse direction. Joining two finished presentations also retains each of the old payloads, proving necessity in (1). Sufficiency follows by the definition. This is the one-field version of the full-tree test. It asks for no normal form of any payload.

In particular d(Ω)=0, d(B[x])=1+d(x). A *display* is different. It follows **one** wrapper at each level in finished fields by forward reductions, ending at literal P. Its depth counts the wrappers. We use displays only in §4.

## 2. One operator, one class

Use the normal halves and default of Earlier releases,

    Q = λe.e I e,      D = λi r a.i p p q a t₀ (a (i Q r)) (i q p q a t₀),
    P = Q D,          L = λl v.B[l l v],                   S = L L I.

Then P →* B[P] and S →* B[S]. Use a stream with identical entries and a fixed register on return,

    Z₀ = λb x.⟨x,b b x⟩,         Z(x) = Z₀ Z₀ x,           z = Z(P).

For each natural e consider the machine with index e on input e. Use any effective bijection between even addresses j and pairs (e,h) of natural numbers. The expressions A(t,y) = M y t below have the following behavior at tⱼ.

* At an even j, if machine e first halts at time h, return entry e of y, starting at zero. Project with e copies of E and one K. Otherwise return S.
* At an odd j check a proposed closed term x and a finite proof F x = x. Range over all such data. On success return x, otherwise S. This decision and answer ignore y.

Here and below a returned term is reached by forward β steps. This specification has a finite installation. Use the [index construction](delayed-register.md#1-no-extra-stage-argument) with the syntax of this F. To spell out the dependency, from a program index i build templates which invoke i on the address, returning an instruction for default, projection with the given number of steps, or decoding a given finite term. The generating function on i checks the proofs against these very templates with index i. Apply the ordinary program recursion theorem to that generating function. Constructing the syntax from i uses no call of i. All actual decisions are bounded simulations or finite syntactic checks. A decoder for arbitrary x may use the [forward SKI translation](../formal/FrontierResearch/Generator.lean#L52) with its tree interpreted by application. Under abstractions it can leave the original redexes intact. Thus a divergent x poses no problem. A projection count can be interpreted by the Church iterator for y ↦ y E, leaving y free until use.

Specifically put c(t) = t I (λu.I). It is neutral at free t and c(s(n)) →* I even at free n. Write M = λy t.N where N implements the preceding decisions. Guard applications inside N by replacing an application m n by c(t) m′ n′ recursively, using fresh binders and leaving the inserted guards alone. This makes M normal at free p,q and undoes the guards at a supplied index. In f,g take

    R = λt i.i M (i Z₀ Z₀ (i Q D)) t,
    V(t) = c(t) R t I,                      U(t) = c(t) L L I.

These are normal at the free index and parameters. In particular the outer i before Q matters. We have

    V(s(n)) →* A(s(n),z)                 with n free.                     (2)

This reduction stops before any test on n. At the numerals the prints are all fixed, since every stream entry is P and every accepted x has a proof. The backs yield S. By the link of §1 every printed term therefore equals S. Conversely **every closed fixed input** has a proof at some odd j, so it equals S. Both P and S are in that class. No assertion of their separation is used.

### The stored stage

Use a fresh variable name l for the code to be repeated. Put

    r₀ = λa n x.H(s(n),x,G(s(n))),
    Φ(r,y) = λa n x.H(s(n),A(s(n),y),(r a (s(n)) x) G(s(n))),
    J = λl r y a.r a K (l l Φ(r,y) y),         T(r,y) = J J r y.

Here K at the stage acts as Scott zero. Reduce one front in r₀ and use (2). The result is also obtained from Φ(r₀,z) by doing the three substitutions in its child. Thus r₀ = Φ(r₀,z). Exposing T(r₀,z) gives B[T(Φ(r₀,z),z)], proving fixedness. This proof uses no machine test at any unknown address.

For any y use rₗ₊₁ = Φ(rₗ,y), starting at r₀. In the direct exposure of T(rₗ,y) there is the continuation T(rₗ₊₁,y) and there are exactly the l stored slots

    A(tⱼ,y),                     0 ≤ j < l.                              (3)

Indeed the new outer substitution adds the first front and passes the successor to all the previous ones. When l=0 there is just the original wrapper. Every listed field can be finished without performing the address computations. This is a chosen reduction. Necessity of each depth bound follows from (1), without any assertion that other reductions occur in this order.

## 3. The damage test on this one operator

Expose the first e+1 cells of z and replace just the entry at e by q. Call the result yₑ(q). Put

    Cₑ[q] = T(r₀,yₑ(q)).

Each Cₑ[P] is a reduct of T(r₀,z). In particular a uniform proof of equality to P is available by the links, even before running machine e on e. The marked site is a single closed occurrence, not permission to change any other literal copy of P.

If e never halts on e, **every** Cₑ[q] has all depths. Otherwise, with j the unique even address of the first halt,

    d(Cₑ[q]) = j+2+d(q).                                                  (4)

Indeed in (3) every odd slot is full and every even slot has value S or P, except at that j where its value is q. This uses the actual projections, including when they skip an arbitrary earlier entry. The first occurrence is at l=j+1. Iterating (1) gives (4), since the cost to that occurrence is l+1 and all later occurrences cost more. Formally unroll through any proposed finite depth, imposing no condition on the continuation at the bottom. The same argument works for an arbitrary finite collection of changed cells, taking the minimum over their active addresses and ∞ for the empty minimum.

Consequently the indices e giving all depths at q=Ω are exactly the complement of the diagonal halting set. This proves Π⁰₁-completeness **on this indexed family**. The same conclusion holds for any fixed finite d(q), including the first missing leaf in a finite nest of fields. The question of fullness for **every** q is equally hard. The first failed threshold in (4) is j+3+d(q) for finite d(q). In particular no computable bound, even partial but total on all these proof-carrying inputs, bounds the finite first failures. Otherwise test the finitely many addresses through that bound.

For any given computably enumerable sound certificate rule there is an e, effectively obtainable from the rule, for which Cₑ[Ω] is full and fails the rule. Have a machine on input e search for such acceptance for e and halt on finding it. Take its index as the input. By (4) acceptance would refute soundness. One can include the rule accepting every term with a positive F period. It is sound since following predecessors on a cycle gives all depths. Thus for the very same original fixed class a single change can leave a full nonperiodic term unrecognized by the given system. This quantifies over one effective system at a time.

## 4. A single site on a shortest display

Could a single sound semidecision, uniform over list programs, recognize the change whenever the original represents a third class? In §3 there was no third class. We now vary F and keep track of the chosen route.

Use [Earlier releases §§2–5](earlier-releases.md#2-the-list), including the optional positive instructions strictly **after** success. Fix u ≥ 5. Given a machine on one input let k be one plus its first stopping time when this exists. The syntax is computable without knowing whether k exists. Here are the changes from §2.

1. Now Z₀ = λb c x.⟨x,b b c (c x)⟩ and Z(x) = Z₀ Z₀ F x. Use R = λt i.i M (i Z₀ Z₀ F (i Q D)) t, with F inside R taken at free p,q so the template stays normal. The initial stream z = Z(P) has entries Fⁱ P. At address k, A(tₖ,y) reads entry uk of y. At j > k the optional proof checks return the read at uj from Z(Y) for a certified fixed Y, **independently of y**, or the default S. All remaining addresses, and all addresses on nontermination, return S. Each test is bounded at its actual address. The program visits every proof arbitrarily late. As in (2), the front at a free successor can expose A(s(n),z) before the test.
2. Write prepend(v,y) = ⟨v,y⟩, and prependᵘ for u insertions of v. Use b(w) = λx y l.x y l w. At free v put

       Jᵥ = λl r y b a.r a K (l l Φ(r,y) (prependᵘ(v,y)) b),
       Tᵥ(r,y,w) = Jᵥ Jᵥ r y b(w),
       C[q] = (λv.Tᵥ(r₀,Z(v),I)) q.

   Only the prepended entries in Jᵥ use v. The ordinary generators in Φ and r₀ are unchanged. Write X = C[P]. Its first step at the root gives exactly T of Earlier releases with tag I. The **only literal P in X** is this operand. The normal generators have none, the test code in Φ has M applied to the stream parameter, the F in Z uses the ordinary generators, and the prepend expressions have the variable v. Neither the reader half nor the stage and tag applications are Q D.

For the original v=P we have r₀ = Φ(r₀,z) by the free-successor comparison, and z = prependᵘ(P,z). For the latter expose u cells on the left, then join with the right by using P →* B[P] in the entries and the tail, and F x → B[x]. Thus exposing the field and comparing the continuation gives X = F X. The fixedness data are independent of a decision of halting. They do **not** prove the same for C[q]. The left of (2) still produces the unaltered z.

Every print equals S by the links, since P, S and the accepted Y are fixed. If k exists the count is **one** by the arbitrarily late proof checks. In the other case the count is **ℵ₀** and X differs from P and S. We use the separation and tag injection of [Earlier releases §§4–5](earlier-releases.md#4-minimum-over-arbitrary-reductions). In brief, without k a shortest display from S or an installed print would have to continue with a shorter one. This excludes equality to P by completing a join on the P side through its successive old slots. The same argument includes T and its direct continuations, whose installed slots all return S. To separate T from S, the pending T call has last operand b(I), different from I or a Scott address. At fields the unfinished comparison follows the T continuation into a strictly smaller common target against S or a print. The substitutions of the stored stage still have a binder-capable continuation last, whereas a stage proper has a binderless tail. The argument in §5 there treats the reading stops, arbitrary tags and all other pending shapes. The initial sharing above is a β expansion, so it preserves these conclusions.

### Exact depth after the change

If there is no k, d(C[q])=∞ for every q. If k exists then

    d(C[q]) = 2k+2+d(q).                                                  (5)

Follow l direct continuations without taking any joins. The stream at that level has ul copies of q followed by Z(q). In the stored slot at j < l the stream has instead uh such copies followed by Z(q), with h=l−j−1. This follows by induction as in (3). The new front uses the stream from just before the last update, and the former fronts move up one address without changing their streams. The only stored slot that can lack full depth is j=k. Its read yields F to the power max(uk−uh,0) on q, including when the projection ends in the prepended part. Thus the branch contributes

    l+1 + max(uk−uh,0) + d(q),          l=h+k+1.

By (1) take the minimum over h ≥ 0, or no restriction in the absence of k. Up to h=k the finite offset decreases by u−1 each time, then increases by one. This gives (5). Equivalently do the calculation only to a proposed finite threshold, cutting off the continuation at that depth. No test of an infinite computation is used in a witness.

For X the least display depth, when k exists, is **2k+2** and the minimum among S and the prints is **uk**. These use [the forward bounds](earlier-releases.md#4-minimum-over-arbitrary-reductions), distinct from (1). The later positive checks keep the initial uj fields before their accepted terms. The added sharing cannot give an earlier display. Before the root contraction the last operand is a reduct of P and cannot give D, which is normal with three binders while P exposes a field with a binderless body. A positive depth also needs that contraction. Factor it first by weak head factorization. At h=k the read skips just the uk prepended entries. It may take **literal P from the initial Z(P)** as the whole ending, still a copy of the indicated single operand. Thus with q=Ω the first failure is exactly at the level following this shortest display. Given any fixed finite margin we can delay the machine to make uk−(2k+2) larger than the margin on all successful runs.

### What is impossible

Suppose a c.e. rule, uniform on these instances, certifies d(C[Ω])=∞ whenever X is distinct from both P and S, with soundness required also **before knowing separation**. Run the rule and the machine in parallel. If the machine never halts, X is a third class and the rule must succeed. If it halts the rule cannot succeed by (5). This decides halting. The contradiction survives supplying any comparison data computable totally from the instance, including proofs for any specified finite set of auxiliary slots of the original input. These data need not hold after the damage. In fact a uniform algorithm can supply the proofs at arbitrary specified addresses separately. It would even suffice for soundness to exclude a successful display at that site below the raw minimum by the stated fixed margin.

The same proof refutes a total computable cutoff on the required inspection depth. The fixedness promise is genuine in both cases. If k exists and q has any finite depth, the first failure in (5) is 2k+3+d(q). If there is no k, the whole open expression C[q] has all depths, including at a fresh name. Thus making the damage a single missing leaf at a later level does not avoid this example.

## 5. Which implication still needs work?

The invariance of depth after masking a field initially suggested comparing two reductions at the depth of the first failure. That depth need not be accessible from their common source and the supplied proof. Uniform certification, using a larger finite cutoff and using proofs of all the auxiliary equalities have the obstructions above. In §3 the common fixed class itself provides no additional information, and in §4 even a shortest display using the selected occurrence can invalidate the test. Freeze these routes to a local stopping rule.

The first successful print in §4 is unfiltered. The examples also use a single field, with a free-successor exposure (2). They do not treat a program requiring a negative certificate at **every** possible first release, other choices of sites in later spellings or the two specific generators of §95. Can the proof at the **next** release in such a chain prevent an infinite succession of uncertified sites? That would need a property of the whole schedule, beyond these local data.
