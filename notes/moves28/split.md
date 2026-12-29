# The first projection is forced in the actual open test

29 December 2026 · [Plan](split-plan.md) · [Lean fragment](Fork7.md) · [Limits](split-limits.md) · [Replay](split-replay.md) · [Review](../../reviews/moves28/split.md)

Let A(s) = ⟨Ω,s⟩ = λk.k Ω s, K = λx y.x, I = λx.x and Ω = (λx.x x)(λx.x x). Let R,S be [pending programs](relay.md). Both may use either mode and arbitrary closed parameters. Neither needs a selector law. Let p and q be finite terms with at most x free. Suppose

    p(x) q(x) =β R x            p(A(s)) =β S            q(A(s)) =β A(t).

The first equation is open. The labels s,t are arbitrary closed terms. Then

    q(x) K →* x K

in open syntax. In fact there are terms C,D in x,y such that

    p(x) q(y) →* y K C(x,y) D(x,y)
    R x       →* x K C(x,x) D(x,x).

The right sides have the indicated literal shapes. The result uses no assumptions on p at non-packet inputs. See `emerge`, `recolor` and `first`.

## Split one reduction

Use the two weak-head steps R x →* x K B E for the actual word B and list E. By Church–Rosser take a common reduct with p(x) q(x). Every reduct of x K B E still has x K in those positions. Apply [unrename](../../formal/FrontierResearch/Recurrence.lean) to lift the reduction on the p,q side through the map identifying x and y. This works even though the two names have a single image. A contraction of an application with a lambda operator can be lifted because renaming cannot put a lambda where there was no lambda.

The lifted reduct has head x or y with three arguments. The first is still literally K. Indeed both lambdas must already have been present and the bound occurrence at their body has no free preimage. This is `liftHead`.

## The head cannot come from p

If the head were x, specialize y to A(s) and use the packet equality. For some B′,E′,

    p(x) A(t) =β x K B′ E′.

Join the two sides. There is a reduction of the left term to x K B″ E″. Replace the first field Ω of this particular A(t) by a new name. Inserting Ω is inert, so the reduction lifts with no additional root contraction created by the substitution. In the lifted target, the prefix must remain x K. The whole prefix is too small to contain even one inserted Ω. The two outer applications must also remain applications since neither can be an insertion of the literal Ω. See `replaceFirst`.

Now put λu v.I in the new field. At x = A(s) the resulting term equals I, since S passes the packet test. At the same substitution the surviving prefix is A(s) K =β Ω, with two more arguments. This cannot equal I. This proves `badOrigin` and `wrong`. Only the packet test of S is needed up to here.

## Cancel after splitting

The surviving head is y. Setting x = A(s) in the split term gives S q(y) =β y K C′ D′. The two head steps for S give q(y) K with its word and list as trailing arguments. The operator q(y) K cannot reach an abstraction. Substitution of A(s) for y would yield an abstraction at q(A(s)) K =β Ω.

In a reduction to a common reduct, both trailing positions consequently remain in place. The other side has rigid prefix y K. Reading the reduction at the prefix gives q(y) K →* y K. This is `peel` followed by `first`.

The proof concerns the two fields asymmetrically. Recovering the packet label requires tracking the list, as the [projection counterexample](split-limits.md) illustrates.
