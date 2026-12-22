# A strictly weaker local fibre test, and what it excludes

Same notation as onto.md. This gives another sufficient condition for the *open cancellation* (735). It excludes closed inverse programs at width one. It cannot exclude bare surjectivity of the common-time shift, even together with the other structural hypotheses of onto.md.

Let F be nonconstant on closed classes. Suppose there is one closed zero c such that

    for every closed zero v with F v = F c, at least one reduct of v
    has no proper closed subterm beta-equal to c.                       (L)

Then (735) holds, without any width assumption. In fact suppose H(z) is an open zero, F(H z)=F z openly, and H z is not z openly. Here H z denotes insertion into the expression, possibly written as an application. Every reduct of H z still needs z, since otherwise F z is constant. Every reduct of H c projects through the inserted zero. It must retain at least one whole copy of a reduct of c. Such a copy cannot be at the root, since the projected open reduction would reach z. Thus **every** reduct of H c contains a proper closed subterm of class c. This contradicts (L) with v=H c, a zero by inert substitution.

Condition (736) implies (L) at c=Omega, since v=Omega reduces to literal Omega. In (L) the fibre may contain multiple classes and c need not be clean. In particular, if for some clean c all zero preimages of F c are clean, then (L) holds. The weaker check can still require nontrivial information about *all* zero preimages of this one value. It is not a decision procedure.

For strictness, build a **separate** version of §§2-3 by also printing one link between alpha Omega and alpha T, with

    A=λx y.x x y,                 T=A A I.

The two terms are different clean zeros. Deterministic weak head steps alternate between A A I and (λy.A A y) I. Reductions under binders need not stay at these stops. The complete development of T is (λy.A A y) I, whose own complete development is the same up to renaming. By cofinality of iterated complete developments every reduct continues to this stage, which is an application with no proper closed zero. It differs from the stuttering Omega. Give this extra instruction its own padded address, with e.g. saving 20 per raw side. Install the same change in every computed literal. The chain and call instructions are otherwise exactly those of onto.md, for this new F.

No R, S or X descriptor can be either clean zero, since W_i and every literal F shell have a permanent proper Omega. Neither can any A_i or B_i*. Hence in the separation proof the first new dash cannot be reached: the preceding port would be an old child or a B* of a chain traversed A to B*, both impossible. The proof of separation, width one, the fixed injection, S collapse and onto still apply. The only new kernel component is precisely {Omega,T}. It violates (736) and meets (L) at Omega. Consequently (735) still applies. The rooted injection statement for D0 from §4 is not transferred to this variant, since these two roots now meet.

Even without (L), for any nonconstant F with divergent weak head at a fresh variable, **no clean zero is F of a zero**. Project a join to a clean stage through the inserted zero. Loss of every mark would give a constant open F and a mark at the root would give F z=z. This leaves an impossible proper closed zero. Hence no clean zero lies in im F^2 when every F value is zero. At Omega, under (736) and excess n>=2, the first possible equality F^r Omega = F^(r+n) w has r>=2. At r=1, (736) would give F^n w=Omega, already excluded at r=0. For excess one alone a possible nonzero direct predecessor is not ruled out by this argument. In the main example of onto.md there is no such predecessor and delay 2 is achieved for excess one.

One can also arrange sharp delay 2 at Omega for **any prescribed fixed excess n>=1** while retaining (736), width one, call collapse and onto. In the first instruction alone take B_0*=F^(n+1)[W_0] and A_0=F[Omega], with saving 20(n+1)+20. Retain the full enumeration of closed terms by the positive even indices. Separation uses only the distinct B chain heights, the charges and the lack of any restriction on A. The kernel again avoids Omega on all inputs. This gives F^2 Omega=F^(n+2)W_0 directly in this separate version. The unit-shift formula (F) and the no-gap proof in §5 rely on the exact step sizes there and are not claimed for this last version.
