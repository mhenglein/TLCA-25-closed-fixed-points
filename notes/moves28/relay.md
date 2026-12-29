# Arbitrarily many early labels and an exact test for genuine contacts

29 December 2026 · [Plan](relay-plan.md) · [Lean fragment](Relay9.md) · [Limits](relay-limits.md) · [Replay](relay-replay.md) · [Review](../../reviews/moves28/relay.md)

## Two levels of evidence

Use the [raw programs](arc.md) R = run(j,h,z), with either value of j and arbitrary closed h,z. Write A(s) = ⟨Ω,s⟩, where ⟨u,v⟩ = λp.p u v and Ω = (λx.x x)(λx.x x). Put K = λx y.x and I = λx.x. The program has two specified head steps

    R w →wh →wh (w K) P(w) L(w).

Here P is the word and L is the actual list with the fields of the indicated program. Their internal structure is not needed for this test.

An early endpoint for label s has shape k w with A(s) →* w. The **weak test** asks that k (λp.p (λu v.I) b) =β I for every b, even if b uses p. A **genuine** endpoint for R,s requires R →* k. This implies the test since first projection returns λu v.I.

For any term y, a contact means that y reduces to such an endpoint. This is a directed condition on y. The following three assertions are different.

* The weak labels at a particular y =β Ω a b occupy finitely many β-classes by [W39](display.md).
* Fix any R and s. At R A(s) the weak labels comprise exactly the β-class of s. Yet for **every** finite list T of labels there exists a y →* R A(s) exhibiting **all** the weak labels in T.
* For genuine contacts, any two endpoints comparable by reduction have equal labels modulo β. Two branches admit the exact open test below. We have no proof yet that their labels agree in full generality.

## The finite list construction

If k passes the weak test, so does

    J(k,s) = λp.k ⟨p K,s⟩.

Indeed the alternative packet projects to λu v.I. On the ordinary packet the term J(k,s) A(t) reduces to k A(s) for every t. Thus we can expose t earlier, keep the same later labels, and ensure the new term is a predecessor of the original target. Prepend the desired labels one at a time, starting with R A(s). The empty list requires no changes. This proves `many` and `sameClass`.

Any alleged common finite list of potential pairs for all these predecessors misses some label by the [three projections](display.md) of `Cascade.cutoff`. Use the construction just for that one missing label. Thus even on the predecessors of a single raw call there is no such uniform list. See `noBound`.

## Where actual reductions help

Split an arbitrary reduction from R A(s) at the first two weak-head steps. If it stays below the spine before either step, it supplies the actual reductions of the two operands. Otherwise its operator after first projection has the Ω shape which precludes a weak early endpoint. This proves `parts`. Two weak labels at one endpoint are equal by projection. Hence `fixedLabel` follows, with the converse supplied by Church–Rosser applied to equal pairs.

A genuine endpoint k w is itself a reduct of R A(s). Thus any subsequent weak early endpoint must have label s modulo β. This is `serial`. This reasoning only compares successive endpoints.

## Exact open test for two branches

Let R,S be any two pending programs and s,t closed labels. There exists one closed y with genuine contacts for R,s and S,t **iff**, in one of the two orders, there are terms p,q with at most x free satisfying

    p q =β R x           p[A(s)/x] =β S           q[A(s)/x] =β A(t).

The first equality is in open syntax. The specializations in the other two are closed. See `peak`.

**From contacts to head paths.** Factor each reduction from y into a weak-head path followed by reduction below the spine. At the end of the first part the term is k w where k =β R and w =β A(s), or has the analogous property for S,t. Call this a cut. Conversely a cut suffices for a genuine contact, by taking a common reduct separately in the operator and argument. Determinism compares the two paths. In the corresponding order we have k w →*wh u v with the first and second cuts at the two ends. Their individual reductions below the spine need not be comparable. See `heads` and `order`.

**Replace the first argument with x.** Since k x =β R x, the open term k x has a weak-head path to x b c d with b →* K. To see this, join with the two-step form of R x. Every reduct of its variable spine preserves all three arguments as positions and leaves K intact. Factor the reduction from k x to that join, obtaining the required head path. This is `preview`.

Specialize this path by x := w. At its endpoint the left child w b′ c′ is equal modulo β to Ω c′ because w =β A(s) and b′ =β K. From here onward no further weak-head step can change the last argument or expose an operator passing the packet test. Consequently the second cut occurs earlier. Follow the open path just up to that point. Each open step specializes to a weak-head step. Determinism gives an exact prefix ending at a term which specializes literally to u v. This term must itself be an application p q, since a variable or a lambda could not have the remaining open path to the specified three-argument spine. This proves `beforeQuery` and `interpolate`. Replacing w by A(s) in both substitutions preserves β-equality.

**Conversely** take y = (λx.p q) A(s). The operator λx.p q is equal to λx.R x. In this specific case λx.R x =β R since R reduces to a lambda and its renamed open application reduces to the body of that lambda. This is the β calculation `closeGate`. No general η rule occurs. Thus y has the first cut. A single head step produces the second cut. The two cuts yield the two genuine contacts, as claimed.
