# Two closed calculations can determine an operator

27 December 2026. Private, S26-2040/C0, [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-8107781568). Current base 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. See [statement](test.md), [complete Lean check](../../lean/coordinator/diagonal-two/Diagonal.md), [independent derivation](../two-audit/report.md), input and output hashes.

## Result

Let Ω=(λx.x x)(λx.x x), Tᵢ=λx.xⁱ x and Zᵢ=Ω Tᵢ. Here i=0 gives λx.x. Take any four distinct indices a,r,b,s, any closed L,M injective on the closed beta classes, and set

    A=λx.Zₐ (L x),          B=λx.Zᵦ (M x).

For a concrete test use a=1,r=0,b=2,s=3 and L=M=I. Take any closed G. Suppose for any nonnegative p,q the following two equations hold in ordinary beta.

    G Zᵣ A = Aᵖ(Zᵣ A),                  G Zₛ B = Bᵠ(Zₛ B).

Then p=q=n. At that n the allowed G are **exactly** the classes of

    λy f.fⁿ(y f),            λy f.fⁿ(y (λu.f u)),
    I only if n=0.

These lists include no eta rule. The distinct displayed normal forms give two classes of operators at positive n and three at zero. Every one has countably infinitely many closed fixed classes. In fact one closed injection independent of all the tests works at once for every one of them.

This gives a finite test for a special class of programs. It does not force any of these computations for arbitrary G, even when G has two known fixed points. Q001 open.

## Why these tests

In paired-spectrum the protected choices are obtained by using **one** program Y evaluated at two injective operators with different rigid tags. One possible translation to a single equation would seek G with (G Y) A = A(Y A) and likewise at B, and with fixed programs determined by their two values. Even asking for those translations on different rigid inputs, once each, forces the infinite count before checking any identification on fixed programs. This restriction is separate from guarded-representations. It does not assume any values of an observer on a fixed solution or a complete history. In the actual paired example L and M pack and insert the argument into the corresponding lists. Their injections rely on that example's separate ordinary proof. The two-test theorem itself uses no such list assumptions. In particular for L=M=I there is no installation at all.

## Argument

1. **Recover a head.** Use letters y,f, with the two assignments σ=(Zᵣ,A), ρ=(Zₛ,B). In a reduct of an instance of an open term keep a corresponding reduct of that term. An ordinary constructor stays an ordinary constructor. Mark Zᵣ for y, an abstraction λx.Zₐ U for f, and a whole Zₐ V for f Q after a supply. Changes in a marked piece keep its shape, since Ω only stutters. A supply of the f abstraction forms the third kind of mark. A beta step crossing ordinary syntax substitutes on both sides, retaining any entire marked application even if the actual argument is no longer visible inside its payload. The loose relation allowing arbitrary U,V,Q suffices. It is the reduction of the original open term, separately instantiated, that gives the conversion needed for cancellation. See View.pass and View.follow.

   If the two instances have heads Zᵢ X and Zⱼ Y with i≠j, use confluence at the first literal tagged head. No mark can occur in the two halves of Ω or inside a normal tag. Thus the corresponding open reduct has form Zᵢ Q, y Q if i=r, or f Q if i=a. The literal possibility would give the same tag on the other assignment. The others determine its tag as well. This works even if a computation under a binder has erased the payload.

2. **Count the f's.** Apply the previous step to G y f. If the exponents are positive, the common source reaches f Q. Cancel the two injective operators on the actual closed specializations of Q and iterate. A positive exponent and a zero exponent cannot occur together, since the four tags differ. At zero on both sides we must reach y N. Cancel the two rigid heads to obtain

       G y f →* fⁿ(y N),                Nσ =β A,      Nρ =β B.

3. **Recover the last argument.** For k distinct from r, the same step on N Zₖ, followed by cancellation, gives N Zₖ →* f Q with Qσ =β Zₖ. Lifting a join at rigid Zₖ leaves the literal Zₖ since it cannot be a y mark. Thus N Zₖ →* f Zₖ. If this keeps the outer application then N →* f. Otherwise N →* λu.D. Mark the occurrences of Zₖ supplied for u in the residual comparison, using k=r+1. The endpoint f Zₖ is rigid. Removing the marks gives D →* f u or D →* f Zₖ. The latter is impossible by the same test at r+2. The only other form for N is λu.f u. These are beta reductions. There is no assumption of open cancellation from closed injectivity.

4. **Recover G.** For a fresh variable v, if T v reduces to R, the outer application either survives with operand v or T reduces to λv.R up to renaming. In the latter case the first supply simply renames the formal parameter. Strip f, then y. A surviving final application on f can occur only at n=0 for y f. It gives G y →* y and G →* I. Otherwise both abstractions are forced. Conversely E(A)=λu.A u reduces to A up to renaming because A is already an abstraction. The same holds for B. Direct evaluation gives both tests for every displayed form.

5. **All fixed classes in the lower bound.** For arbitrary closed t set

       D=λx v.f (x x v),        U(t)=λf.D D t.

   D D t →² f(D D t). Substituting E(f) in D reduces under the binders to D by supplying the application that is already there. Thus both programs fix U(t), as does identity. In a common reduct of two U's strip the binder. For any reduct of D D t, factor through its first two weak-head steps. Either it is H t' with H not literally f and t →* t', or it is f R with D D t →* R. In the first pending case H is an application, in the second a lambda. At a join the two cases cannot mix. Either cancel the two final operands there, or continue in the strictly smaller R. Thus β equality implies β equality of the original t's, without any requirement on their normalization or observations. This proves an injection on the full closed quotient. Countability follows from finite syntax. It is unnecessary to exhaust the other fixed points in proving this count.

## Verification and adverse cases

Lean 4.33.1 on the unchanged project library, warnings fatal, stdin only. Final source SHA-256 0fa4344f44170544993e3276d177d662ed775ef781e56ee1bb8ade927169e989. From formal/ use LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin with Diagonal.lean as input, via the shared helper. Source, two successful replays and declaration readback are recorded. No holes or added axioms. The axiom report contains at most propext, Classical.choice and Quot.sound. The project predicates are FrontierResearch.Beta, Fixed, Unique and Infinite. exactTest proves both directions, given the six tag inequalities and the two payload injections. diagonal uses injections of the two operations, equivalent by injTest. exampleTest specializes to the concrete inputs above. singleMap supplies the same closed embedding for every Form. oneProbe constructs a singleton example for any one equality. This is a private stdin experiment with the project library. No repository-wide reproduction claimed.

Initial attempts used normal tags only as arguments of U. After independent review I generalized its factorization proof to arbitrary t and checked the closed embedding. Early Lean runs corrected dependent elimination on tag indices, under-binder renaming, rigid inverse applications and typing of the generalized suffix. The first verified tag-only version is retained in control/. No failed elaboration was treated as a counterexample.

The independent reviewer received only the conjectured statement and the three predecessor notes. The ordinary derivation passed before inspecting any implementation. Its adverse controls include a singleton when the first injection is dropped. Use L=λx.I, M=I and G=λy f.f(Zₛ f). This passes with exponents 2 and 1 respectively. The review also examines each tag collision. One equation alone always allows G constant with value λv.Aᵖ(Zᵣ A). Stop this representation test.

**Remaining question.** A way to combine the evaluations would have to avoid these two test computations, as well as avoiding the earlier obstruction on observed fixed classes. The general issue is whether an argument can reach every proposed solution without already forcing such an open law.
