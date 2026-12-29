# Which fixed points admit two open equations?

29 December 2026 · [Plan](axes-plan.md) · [Lean fragment](Pivot10.md) · [Limits](axes-limits.md) · [Replay](axes-replay.md) · [Reviews](../../reviews/moves28/axes.md)

## Result

Work in finite λβ. All equations below are β-conversions unless specified. Use the actual [repeated list](fresh.md) and [selector](selector.md) terms

    L(z,a,x) has fields (I,I,λ_.z,a) and old value x
    W(z,x) = λa.Ω a L(z,a,x)
    P(z) = λa.Ω a L(z,a,a)
    T x = h(W(z,x))                    F X = W(z,h X).

Here Ω = (λr.r r)(λr.r r). Assume h is closed with X(h X) = h X on every closed X. Let z and V be closed with T z = z and T V = V. As W(z,z) = P(z), the first hypothesis is equivalent to h(P(z)) = z.

**There is a finite binary term B with no other free names and positive k,l satisfying**

    B(x,V) = Tᵏ x              B(V,x) = Tˡ x

**as open equations if and only if V = z.** Necessity even allows either exponent to be zero. Sufficiency uses k = l = 1 and works without any hypothesis on h. Thus imposing equal positive exponents gives exactly the same criterion. See `Pivot.necessary`, `Build.sufficient` and `classification`.

The point of the open qualifier is that the variable in each equality is genuinely free. A binary body is precisely a term with its two possible free names indexed by false and true (`T Bool`). For a closed combinator D take the body D false true, where the two Boolean indices denote variables. Conversely abstract those two names in order. Substitution in this representation is exactly `Fork.hand` by the clauses for variables, application and binder lifting. In the two axes the one remaining free name is none in `Option Empty`. The open power is defined by replacing the previous term u by h(W(z,u)), starting from that name. Substituting any closed X yields Tᵏ X by induction, using `wrapSub` at each successor. This explains the representation. Pointwise closed equations would not justify the open ones.

## Why the centre is forced

At a fixed value d equal to z or V the selector law gives

    d = T d = W(z,d) (T d) = Ω d L(z,d,d).

In particular no reduct of V is an abstraction. Use the following relation on pairs of open terms over a distinguished free variable f. Pair a reduct of V with f, in either order. Pair any other variable only with itself. Also use matching applications and abstractions, shifting f at a binder. Copies of V may reduce independently.

Both substitutions into B are related by construction. If either side takes a parallel step, the other can follow with a parallel step retaining the relation. At a paired copy of V simply keep f. At a root contraction whose operator is an abstraction, the opposite operator must be an abstraction as well. A paired copy of V cannot have supplied that abstraction. The body and argument relations pass through substitution, including duplication and erasure. By confluence on each side, the property of **having related reducts** therefore respects β-conversion on either side. Denote it by R. Substituting V for f on both sides of R gives equal terms modulo β. These are `Across`, `Together.move` and `Together.join`.

### A family closed under taking the next stream tail

Write m[A] for substitution into a term with one possible free name. Use the [two-probe streams](veil.md). Each such m has a weak-head path to f n with n again a stream. The term h f is a stream by testing h only on Ω and Ω Ω.

Start at height zero with f. From a term u of height k admit at height k+1 a term

    b = m[W(z,u)]

for a stream m provided b[z] = z and b[V] = V. Every open power belongs at its stated height. Indeed both specializations hold inductively and h f is allowed. The free name in u is preserved when the outer stream is filled. Taking its head step gives

    b = Ω a L(z,a,u)             a = n[W(z,u)].

The new term a still belongs at height k+1. To see it, substitute d = z and d = V separately into this equation. The displayed Ω equation for d lets us cancel the first field and obtain a[d] = d. This is the reason a closed selector suffices in an open calculation. See `Tower`, `openTower` and `powerTower`.

### Decrease on one side

Compare any left and right terms from this family related by R. Induct on the left height alone.

* If either is f, the other reduces to a reduct of V. A reduct of a closed term cannot equal the free name and the relation has no f/f clause. Substitute z into the other term and use its specialization to infer V = z.
* Otherwise expose both layers. Move the related pair of reducts to those layers and read the last operands, using rigidity of Ω. The comparison `Test.look` adapts [the open list argument](branches.md). A free stage name under the list binder stays distinct from the distinguished name. At the old value on the left one obtains related reducts with either the old right value or a literal right print.
* In the first case both heights drop. In the second, the print reduces up to β to the right a or z. The former preserves the right height. In both of these recursive cases the old left value loses a level. In the remaining case R relates the old left value to z. Substitute V and use the specialization at V to get V = z.

Thus the two powers related through B force V = z. No placement of a common reduction path for the two axes was assumed. The proof does not identify a unique surviving occurrence of the argument.

## A single binary expression at z

In the list body under its stage binder write O(x) for the front `slot` at index zero, G for its back `tail`, C(x) = O(x) G. Data are I,I,λ_.z,a throughout. For every open continuation r,

    O(x) r = O(a) (C(x) r)           G = C(z) G.

The front step increments the index in C and the back step does so in its new item. Each increment contracts by I, while the two printed values contract to a and z. These are `Build.front` and `Build.back`. Hence C(a) = C(z), by expanding G in C(a) and using the first equation backwards.

Use this body between the same binders and with the same Ω field in W, then apply h.

    O(a) (C(x) (C(y) G))

At y = z the last application C(z) G equals G. The front equation backwards gives C(x). At x = z replace C(z) by C(a) and use the front equation backwards twice, first at a and then at y. This gives C(y). The equalities are open under the binders. `Build.mergeSub` and `wideSub` check capture-avoiding substitution for the very same syntax in both orders.

## Application and scope

The [separate result on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8178867450) gives an injection or both open equations at an iterate for any specified [guarded call](../resolution/ranked-paths.md) of T. **Conditional on that result**, if there is no closed injection of all β-classes into the T-fixed classes, every such call equals z. This includes the case of finite total. The [old supplier](twin.md) already has to collapse in the finite case. These two suppliers have distinct definitions. Neither has been shown to exhaust the fixed points. See [the limits](axes-limits.md) for the transfer to F and the distinction between choosing a call and choosing a fixed value.
