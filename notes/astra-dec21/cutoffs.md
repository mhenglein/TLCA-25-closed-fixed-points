# Arbitrary finite cutoffs in the two-axis test

21 December 2026 · [The bound](mixed.md) · [Injective version](depths.md)

Use only ordinary finite λβ. All displayed term equalities mean β equality. Set I=λu.u, K=λu v.u. Define maps on
arguments and their iterates by

    D v = v I,               J t = λv.t (D v),
    Δ a = λc.a (J c),        F x = λa b.x (Δ a) b,
    U = λa b.b.

Power zero always acts by literal substitution, with no η. Thus
Jⁿ t = λv.t (Dⁿ v), Δⁿ a = λc.a (Jⁿ c) and Fⁿ x = λa b.x (Δⁿ a) b
when n>0. The corresponding applied equations hold even for n=0.
The unchanged F fixes U and every λa b.C for C closed, so has
infinitely many distinct normal fixed points.

For any integers d,d′≥1 and L≥0 set

    P(x,y) = λa b.x (Δᵈ a)
                  (y (λc.x (λu.(Δᴸ a) I) (a (Jᵈ′ c))) b).

All binders are fresh. Then P(x,U)=Fᵈ x and P(U,y)=Fᵈ′ y openly,
since U discards its first operand. For any closed zeros X,Y
(no abstraction reduct, e.g. T u and T v for any zero T),
any p,q,r≥0 let

    M = P(Fᵖ X,Fᑫ Y),    A=p+d,   B=q+d′,   m=min(A,B,L).

Claim. The largest s such that Fʳ M = Fˢ w for some closed w
is exactly r+m. This one P gives this cutoff at every p,q,r.
The same is true with L absent and m=min(A,B) for the simpler
P(x,y)=λa b.x (Δᵈ a) (y (Δᵈ′ a) b).

Proof. Since Δ fixes any constant function by β reduction,

    M = λa b.X (Δᴬ a)
             (Y (λc.X (λu.(Δᴸ a) I) (a (Jᴮ c))) b).

This factors through Fᵐ. Subtract m from A,B,L on that right side
to define w. Applying Fᵐ gives M, using
(Δᵐ a)(J^(B−m) c) = a(Jᴮ c). No binder is dropped at m=0.
For the simple P subtract m from A,B in its analogous expression
λa b.X (Δᴬ a) (Y (Δᴮ a) b).

Write Rₙ z=Kⁿ z and let aₙ=λt.t(Rₙ I), a′ₙ=λt.t(Rₙ(K I)).
Then (Δⁿ aₙ) I=I, (Δⁿ a′ₙ) I=K I, while
Δⁿ⁺¹ aₙ=Δⁿ⁺¹ a′ₙ, since D I=D(K I)=I. In particular
z=K is omitted on the common-time quotient. Fⁿ K distinguishes
the two at second operand I while Fⁿ⁺¹ w cannot, at every n.

Use n=r+m. At arguments aₙ,I and a′ₙ,I the outputs of Fʳ M differ.
Indeed equality would force agreement of both arguments of X, and
then both of Y. Each such equality cancels a spine of applications
at a zero by taking a common reduct. At the body of the λc first
argument of Y, open the binder jointly and cancel X again. This
forces agreement of Δ^(r+A) a, (Δ^(r+L) a) I and a(J^(r+B) c)
for a=aₙ,a′ₙ. If m=A apply the first equality to I. If m=L use
the second. If m=B set c=I in the third. Each gives I = K I,
impossible. The same cancellation without the inner X gives the
simple version. But for s>n all Fˢ w identify these tests. This
proves the exact maximum. It makes no claim about injective F,
all outputs being zeros, or finite fixed sets.

## Check and scope

An independent reviewer confirmed the axes, the factorization at zero
powers, the cancellation and the m=B comparison, including ties. This
is an ordinary proof. For fixed d,d′,L one P works for all powers and
all the indicated inputs. The mixed value itself varies with those inputs.
The [Lean syntax test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7930659301)
checks a simpler example with F₀ x = λa b.x (a I) b, the same U,
P₀(x,y) = λa b.x (a I) (y (a I) b) and predecessor λa b.x a (y a b).
It verifies both axes, the first predecessor, two distinct fixed points
and omission of K at every common time. It does not check the present
three-way minimum.
