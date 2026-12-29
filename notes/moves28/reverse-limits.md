# Which hypothesis is still missing at a changing program?

29 December 2026 · [Proof](reverse.md) · [Review](../../reviews/moves28/reverse.md)

The [two-branch test](relay.md) asks for p(x) q(x) =β R x openly together with p(A(s)) =β S and q(A(s)) =β A(t). Here the value p(A(s)) is never used. The result requires information about p at other, non-packet inputs. A proof that their forms follow from the three equations would still have to connect these two kinds of information.

## An invalid discriminator

The [first review](../../results/moves28/reverse/Reverse-archive.json) considered a term of the form

    p(x) = x (λ_.I) S (R x)        q(x) = A(λ_.I).

At x = A(K), the first term yields S. The proposed next step would use the value of q as the operator of the discriminator. However, the open application is

    x (λ_.I) S (R x) q(x).

It has four arguments at the free head x. Every reduct preserves those positions. R x has a reduct headed by x with three arguments, each preserved thereafter. Confluence rules out the first equation. In particular these expressions give no example with distinct labels. The failure occurs even before asking about the two probes.

## Why an open head is useful

More generally take p(x) y with x,y both free. At y = q(x) its target head is x with three arguments. At x = A(s) its target head is y with three arguments. The first free head queried before either specialization is a separate question. The arity objection just made excludes a particular x-headed term. It leaves the three-argument case, including a possible use of y inside the argument consumed by A(s).

Even proving the result for all such open tests would exclude two genuine contacts from a common source. This would not supply that source for general β-equal closed calls. For the finite-count problem in [W34](twin.md) a uniform collapse of the entire supplier is necessary. It remains unknown whether the collapse is possible or what other solutions would then exist.
