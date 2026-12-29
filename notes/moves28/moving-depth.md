# Arbitrarily deep open equations with one closed action

29 December 2026 · [Plan](moving-plan.md) · [Lean fragment](Shifted7.md) · [Limits](moving-limits.md) · [Replay](moving-replay.md) · [Reviews](../../reviews/moves28/moving.md)

## Result

Work with finite terms and β alone. A selector h has X(h X) = h X on every closed input X. Let z be any closed term. Use the actual [repeated list and raw call](twin.md), with R defined there as V. The following display defines the operators, with K the first projection, I the identity and ⟨b,c⟩ = λp.p b c.

    W(z,x) = λa.Ω a L(z,a,x)        F X = W(z,h X)
    T x = h(W(z,x))                 H u = h(W(u,u))
    Q = λl w.(w K) (T(l l w)) L(z,T(l l w),l l w)
    R(x) = Q Q ⟨Ω,⟨I,x⟩⟩
    Dⱼ x = h(W(Hʲ(R(x)),x))        j ≥ 0.

A power is ordinary iteration, starting with the argument at zero. Suppose F has only finitely many closed fixed classes. Then for **every** j the following hold.

1. Dⱼ agrees with T on every closed input. Consequently their full sets of closed fixed points coincide. These sets correspond bijectively to the fixed points of F.
2. Let A be any closed fixed point of Dⱼ. For **any** one finite binary term B, if both equations

       B(x,A) = Dⱼᵏ x              B(A,x) = Dⱼˡ x

   hold in the free name x, then **A = z and k,l ≥ j+2**.
3. By contrast T admits such equations at z with k = l = 1 by [the preceding construction](axes.md).

The lower bound k,l ≥ j+2 holds on its own **without finiteness**, at any closed A with no abstraction reduct, even when A is not fixed. In particular at j = 0 the earlier power-one construction fails for every such centre and every opposite power. There is no claim of sharpness. See `lower`, `exactly`, `ringOpen` and `finiteBound`.

## Why the name survives

Count applications by |m|. A variable contributes zero and a binder adds no cost. For a finite term m with only the possible free name x the following properties are equivalent.

* It has no closed reduct. Equivalently it is not convertible to any closed term, by confluence.
* For every N there is a closed t such that **every** reduct of m[t/x] has size at least N.

For the forward implication take a rigid, non-lambda Ω tree t of size greater than N. Concretely start at Ω and repeat the transformation u ↦ Ω u Ω for N+1 steps. Every reduction on the filled term lifts through this substitution by [the quiet substitution argument](naked.md). A reduct of size less than N cannot contain even one substituted copy of t. Indeed after weakening back to the original variable set, substituting the variable in place of t would leave that entire reduct unchanged. This follows by induction under binders, since shifting preserves size. Thus a closed reduct already existed before filling. Conversely a closed reduct works unchanged for every t, giving an upper bound. See `Present.mass`, `Heavy.present` and `smaller`.

Every reduct r of R(t) admits a strictly smaller reduct of t. At an early contact invert the two packets, retaining the actual reduction of the last field under the binder. At a late contact the list is a strict subterm. Apply the [two-list comparison](fresh.md) to the same list path twice. It supplies a smaller reduct of the old R(t). Recurse on its size. This proves `printedTag`. In particular if m has no closed reduct then R(m) has none by the two properties above, without any condition on h. This applies even under the assumption that R(t) = z for every closed t.

For an open layer Ω b L(a,b,m) with m having no closed reduct, a closed reduct r of the layer is likewise impossible. Substitute a closed t requiring size at least |r| for m. The head shape and the same two-list comparison now give a smaller reduct of m[t/x]. By confluence the argument also applies to a term β-equal to this layer. See `layerLive`.

## Following either print

Use the [streams](veil.md) again. For a stream q write

    S(a,b,q) = q[W(a,b)].

One head calculation q →* f q′ with q′ a stream gives

    S(a,b,q) = Ω c L(a,c,b)         c = S(a,b,q′).

The input b is the old value. This formula uses no open selector law. The particular q = h f is a stream by the two closed probes. By the previous section S(a,b,q) has no closed reduct whenever b has none.

Use the following two inductive descriptions of the possible open terms.

* A left term of height 0 is x. At height n+1 it is S(a,b,q) with b of left height n and **any** a.
* A right term of depth 0 has no closed reduct. At depth n+1 it is S(a,b,q) with **both a and b** of right depth n.

All right terms have no closed reduct, and one may lower the certified depth. For a right term of depth n+1 the displayed c has depth n+1 too, since the two inputs stay unchanged.

As in [the fixed-centre proof](axes.md), say a pair is related when it reduces on each side to matching syntax with x opposite reducts of A in either direction and no x/x clause. The relation respects β when A has no abstraction reduct. A pair of left height n and right depth n is **never** related. At zero, a free name would have to meet a reduct of A. Otherwise expose the two layers. Compare the last lists by `Pivot.Test.look` and follow the old on the left. On the right one obtains either its old value, a print of the parameter, or a print of the stream tail. Each has right depth at least n−1. This proves the induction in `cut`.

The open power Dⱼᵏ x has left height k and right depth min(k,j+1). For the second assertion R(m) keeps the name when m does, and H adds a layer with the same argument in both positions. Thus Hʲ(R(m)) has depth j. Each step in the power increases the available depth by one until reaching j+1. The proof uses the actual term in `it`, with `ringOpen` and the [independent iterate check](moving-replay.md) relating it to application of the closed operator.

The substitutions into any B are related immediately. If k ≤ l and k ≤ j+1, lower the right depth of Dⱼˡ x to k and use `cut`. For l ≤ k use the opposite orientation. Hence both powers exceed j+1.

## The centre even for larger powers

By [the raw collision result](twin.md), finite total for F forces R(t) = z for **all closed** t. Each R(t) is fixed by T, so T z = z. This gives H z = z. Consequently Hʲ(R(t)) = z, proving agreement on closed arguments. The [fixed set correspondence](selector.md) applies. It identifies A as a T-fixed value and gives A = Ω A L(z,A,A). In particular A has no abstraction reduct.

To see A = z track the specialization of each term at A. Every iterate takes value A there. Each stream tail in the displayed calculation still has value A, by cancellation of the first Ω field. Each moving parameter Hʲ(R(m)) takes value z there because m[A/x] is closed. This is the invariant of `Trail`.

Again follow the old value on the left. On the right an old value or stream tail continues the induction. Every such term retains the name. If the right side instead supplies its parameter, specialize the related pair at A. The left specializes to A and the right to z. This proves `joinTrail` and accounts for the centre even above the depth bound. The [remaining question](moving-limits.md) concerns those larger powers at z itself.
