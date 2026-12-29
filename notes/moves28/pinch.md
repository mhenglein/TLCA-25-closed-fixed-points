# Prescribing the one label that hits the anchor

29 December 2026 · [Plan](pinch-plan.md) · [Lean fragment](Pinch5.md) · [Limits](pinch-limits.md) · [Replay](pinch-replay.md) · [Review](../../reviews/moves28/pinch.md)

## Result

Use the [original repeated list](twin.md). Equality means β-conversion. A selector h satisfies X(h X) = h X on every closed argument X. Recall

    W(z,x) = λa.Ω a L(z,a,x)        P(z) = λa.Ω a L(z,a,a)
    F(h,z) = λX.W(z,h X)            H_h  = λq.h(P(q))
    p(h,z,x) = h(W(z,x)).

Write ⟨a,b⟩ = λp.p a b, first w = w K, and define the following literal terms, with l l w abbreviated by y in the first line.

    Q_h,q    = λl w.(first w) p(h,q,y) L(q,p(h,q,y),y)
    B_h,s    = λq.Q_h,q Q_h,q ⟨Ω,s⟩
    V(h,z,t) = Q_h,z Q_h,z ⟨Ω,⟨I,t⟩⟩
    U(h,z)   = λt.W(z,V(h,z,t)).

**Choose any closed label t and selectors g,h.** Take z = g B_h,⟨I,t⟩. Then

1. H_h z = z. In particular P(z) is fixed by F(h,z).
2. V(h,z,x) = z iff x = t. Equivalently U(h,z) x = P(z) iff x = t.
3. For every closed selector a, the map x ↦ U(a,z) x injects all closed β-classes into the fixed points of F(a,z).

Thus an exceptional fibre can really be nonempty. This construction prescribes the input class of its sole member. It does not produce a collision of two inequivalent labels. In fact for fixed g,h the parameter g B_h,s itself reflects and preserves equality of the whole tag s. See `anchor`, `pinKernel`, `injection`, `single` and `prescribed`.

## Why the required label hits

Write b(h,z,s) = Q_h,z Q_h,z ⟨Ω,s⟩. For z = g B_h,s selection gives z = b(h,z,s). Reducing the packet gives

    b(h,z,s) = Ω p(h,z,b(h,z,s)) L(z,p(h,z,b(h,z,s)),b(h,z,s)).

By the selector law on h the right side is p(h,z,b(h,z,s)). Thus p(h,z,z) = z. The link gives W(z,z) = P(z), proving the anchor equation. In particular the input t works when s = ⟨I,t⟩.

## Why a second label cannot hit

The [earlier comparison](nest.md) allowed a set D whose members all came from streams applied to literal two-argument Ω layers. Permit one more kind of member. At a fixed tag s a member y may itself be b(h,v,s), provided v and p(h,v,y) also belong to D. These are `Packet` and `Region`.

Compare any left packet with tag x, including an independently chosen program and parameter, against a right member at a common reduct r. Every right member is equal to a two-argument Ω term. The new early case is a pair of exposed packets. Their last arguments still contain their tags at a common reduct smaller than r. A mixed case is impossible by the first-field test. A late pair permits reducing the common prefix to Ω while retaining the last argument. In the new packet case its right list has old value y, print v and index p(h,v,y). All three belong to D. In the stream case [the previous argument](nest.md) yields the same closure. The literal two-list comparison and peeling the identity or constant applications give a strictly smaller common reduct with a right member. By induction on application count, any successful comparison forces x = s. The actual statement `strict` preserves a strict size bound for the tag join.

## The set used for this choice

Contract the two head steps of the body of B_h,s and project the first field of its packet **under the binder**. This gives a reduction to

    C = λq.Ω p(h,q,b(h,q,s)) L(q,p(h,q,b(h,q,s)),b(h,q,s)).

Here the remaining occurrences of b are untouched. Let m,n range over the two-probe streams of [W37](nest.md). Include the following terms in D.

* Outer values v = m[C].
* Middle packets y = b(h,v,s) for those v.
* Inner values n[W(v,y)] for each such pair.

A residual outer call exposes a list with entries v, p(h,v,y), y for some residual v. The inner value with n = h f is p(h,v,y). A middle packet is permitted by exactly these two other members. An inner call exposes a list at v with the next inner value as index and the same middle y. This proves `region`. In particular m[B_h,s] has a representative in D even if m merely passes the two probes. The full selector g gives this special case with m = g f.

Apply tag comparison to a left raw input x. It forces ⟨I,x⟩ = s. If two raw inputs reach the parameter, their labels therefore agree by projection, even for different programs. This proves uniqueness of the prescribed class. The [W34 collision criterion](twin.md) now gives injectivity for every choice of a, and the supplier is already fixed on every input.

## A necessary condition for a finite count

For any selector a and arbitrary parameter z, the equation U(a,z) x = P(z) is equivalent to B_a,⟨I,x⟩ z = z by `acceptsIff`. If F(a,z) has finitely many closed fixed classes, [W34](twin.md) forces every such equation at once. Yet z cannot equal **any** m[B_h,s] with m passing the two probes and h a selector. Otherwise applying the comparison to I and Ω would give I = Ω. This is `finiteObstruction`. It includes the singleton total as a hypothesis and supplies no example.
