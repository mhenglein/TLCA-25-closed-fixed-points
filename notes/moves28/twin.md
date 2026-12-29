# The sole possible collision is at the anchor

29 December 2026 · [Plan](twin-plan.md) · [Lean fragment](Twin21.md) · [Limits](twin-limits.md) · [Replay](twin-replay.md) · [Review](../../reviews/moves28/twin.md)

## Result

Let h be any closed term with X(h X) =β h X on every closed input. Take **any** closed z. In the notation of [the preceding construction](veil.md), with L the [literal list](fresh.md), put

```text
W(z,y) = λa.Ω a L(z,a,y)         P(z) = λa.Ω a L(z,a,a)
F      = λX.W(z,h X)            p(y) = h(W(z,y))
Q      = λl w.(first w) p(l l w) L(z,p(l l w),l l w)
V(t)   = Q Q ⟨Ω,⟨I,t⟩⟩          U    = λt.W(z,V(t)).
```

All equality of term values is β-conversion. A pair is λk.k a b, first applies it to λa b.a, and Ω = (λr.r r)(λr.r r). All labels t and s below are arbitrary closed terms. Then

1. U t is fixed by F.
2. U t = P(z) iff V(t) = z.
3. U t = U s iff t = s **or** V(t) = V(s) = z.
4. If F has finitely many closed fixed classes, V(t) = z for **every** t. Thus h(P(z)) = z is necessary. A single V(t) different from z proves infinitude of the full fixed set.

These are `kernel`, `nonAnchor`, `mustCollapse` and `otherwiseInfinite`. In particular all z failing the anchor equation are settled. [The earlier proof](veil.md) supplies a particular z satisfying the anchor equation where all V(t) avoid z. No claim is made that every fixed point of F occurs among the U t.

## What has to be read from a finite reduct

We have V(t) = p(V(t)) by the selector law and the two literal head steps. This proves fixedness of U t and reduces its kernel to that of V via [wrapKernel](Fresh12.md). The early/late argument of [the previous proof](veil.md) still works up to the point where z was required to have a special shape.

An early endpoint retains its last pair. Equality there gives equality of the labels. The packet test excludes a mixed early/late endpoint. A common late endpoint has a first argument which is itself a common reduct of p(V(t)) and p(V(s)). That argument is strictly smaller in application count. It suffices to prove the following claim.

**Claim.** Suppose x and y both have Ω followed by two arguments to arbitrary finite depth, continuing into the first argument each time. Suppose x or y differs from z. From any common reduct r of p(x) and p(y) one can extract a common reduct of x and y with fewer applications than r.

This claim applies to V(t) and V(s) because the selector tests imply the depth property, called `Always`. It allows descent at the actual endpoint without building a larger Church–Rosser diagram.

## Projecting the open calls

Use one distinguished free variable f. Call a term live if for every n it can make n consecutive calls. One call is a weak-head path to f a with exactly one argument, followed by continuation at a. Call a term possible if some substitution of the ordinary variables by terms open in f makes it live, leaving f unchanged. The two closed probes in [streamStep](Veil20.md) imply h f is live. So is h (λa.f a). Each call there takes one extra head step. This argument uses no η equation.

The relation `Paint` connects projected syntax to an actual term. It copies ordinary variables, applications and binders, shifting the distinguished name under each binder. Its special rule relates

```text
projected      f u
actual         Ω a l
```

when u projects a, and for some b =β a the term l is a reduct of L(z,b,x). The value x is the parameter being traced. In particular λa.f a projects W(z,x). This is a relation on finite trees. It does not purport to execute a lambda program which extracts the argument of Ω.

An actual parallel reduction can be lifted to a parallel reduction of the projection. At an ordinary root this uses simultaneous substitution. A special node retains its Ω and both arguments, so reduce its first projection and compose the two pieces of evidence about b and l. Iteration gives `Paint.lift`. Conversely, weak-head steps on the projection can be followed on the actual term since the special f u has no such step. This gives `Paint.trace`. Liveness of a projection survives β by confluence, factorization and rigidity of a variable applied once. Consequently r has **two live projections**, one for each input, even if every W has already been applied under binders.

## When can two projected streams coexist?

The relation `Clash` has ordinary matching variable, application and binder cases, with f excluded from the matching variable case. Three further cases are allowed.

* f u faces Ω a l.
* Ω a l faces f u.
* f u faces f v, and the two arguments cannot both be possible.

This relation survives simultaneous substitutions that respect it on ordinary variables and preserve f. In the last case, a newly possible argument would already have been possible by composing substitutions. This is why a local failure to call f would not suffice. A head step on the left can be matched by a reduction on the right, with the Ω case allowed to repeat itself. Follow the left path up to f u. An Ω prefix cannot be live, and a call at a live root has a live argument. Both remaining possibilities are excluded. Thus two live terms cannot be in `Clash`, by `disjoint`.

Here is the test that handles binders. If a term is possible, its next open call is either already exposed by a weak-head path, or some weak-head path first reaches an ordinary variable with a finite stack of arguments. This follows by lifting a path after substitution until it first depends on a substituted operator. If the second alternative occurs, `Paint.trace` gives the same kind of ordinary variable spine in the actual term. Substituting a sufficiently long constant lambda for every variable sends that spine to I. The lambda uses **zero** applications. In particular, if every such closing of the actual term has the Ω depth property, the second alternative is impossible. In the first alternative the actual term reaches a special node. Depth passes to its first argument by cancellation. Repeating for any finite call budget proves `fully`, namely that the projection was live without substituting anything.

## The descent

Define `Sync z x y` as follows. If b differs from y and c differs from x, any common reduct of L(z,b,x) and L(z,c,y) yields a strictly smaller common reduct of x and y. **Only the case where x or y differs from z is needed here.** If x differs from z, look from the old x into the second list. A literal there is equal to c or z, both excluded. Hence the old values meet. Reverse the direction if y differs from z. This uses the given reduct in the two-list lemma.

Assume no common reduct of x and y has application count below that of r. Show by induction on the two projections over r that they are in `Clash`.

* Structural nodes descend directly. When just one side marks Ω a l, the other projection still has Ω with two arguments. No special mark could have been placed on Ω itself or on Ω a. This gives one of the unmatched cases.
* When both sides mark Ω a l, consider any closing of the ordinary variables by a constant term with zero applications. If the resulting a lacks the depth property, both list indices b and c lack it too since they are convertible to this a. They cannot equal x or y. Applying Sync to the common closed l gives a forbidden smaller common reduct. Closing by such a term preserves the application count exactly.
* Thus every tested closing of a has the depth property. If both projections of a were possible, both would be live by `fully`. The induction result for a contradicts `disjoint`. Hence the simultaneous marks also satisfy the last case of `Clash`.

At the root both projections are live, a final contradiction. This proves `subjoin` and `shrink`. By descent at a late endpoint, any collision of V values outside z forces the labels equal. The converse follows by congruence or via z. The proof does not use a direct old-to-old contact when both values equal z.

## From one exception to infinitely many classes

Under finiteness [Flexible.finite](../../formal/FrontierResearch/Flexible.lean#L145) supplies some k such that any closed map taking k and another input to fixed values takes them to the same class. Apply it to U at k and every other input. All U values agree. Comparing I and Ω excludes the equal-label case and forces V(I) = z. The exact kernel now gives V(t) = z for every t. Since V(t) = h(W(z,V(t))) and W(z,z) = P(z), this implies the anchor equation. Neither the finite-range argument nor the exact kernel gives a converse to the necessary condition.
