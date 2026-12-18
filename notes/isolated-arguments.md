# One change to a proof gives infinitely many isolated fixed points

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843884795) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843958245) · [One input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7844031592) · [Separation check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7844180251) · [Exact bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7844215605) · [Review and checks](../reviews/isolated-arguments.md)

Change one calling application and its matched binder in **one finite join** proving fixedness. The resulting family here contains infinitely many different β-classes Xₘ. Yet **no nonconstant closed program into the fixed points can hit even one Xₘ**. This remains true if the program can give arbitrary closed classes in the intersection of all the iterated images. Neither a different proof of the same answer nor any new representation of it can supply such a program. In particular there is no way to pad the two sites with arbitrary data and preserve the answer at one setting while varying it at another, even if we drop the requirement to respect the proof.

All the Xₘ are closed and root-active. Their arguments are invisible even on descent through permanently pending frames. The operator itself is injective and **also** has a closed injection of the entire closed β-quotient into other fixed classes. The example rules out a way of using two given answers. It leaves [TLCA 25](../research/problem.md) open.

There is also an exact answer about closed programs receiving the **operator** instead of an auxiliary argument. [Section 7](#7-all-programs-giving-a-particular-answer-at-f) gives a finite word for every such program hitting Xₘ at F. A second test operator already prevents it from being a fixed-point choice.

The [previous test](encoded-arguments.md) realizes every computably enumerable partition of its records but allows a free field in a different proof. Here the obstruction is independent of all proofs through a prescribed point. [Unlisted returns](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/53d124122f288cd2bf429f0efaa2d1ec7587549e/notes/return-components.md) obtains isolation at different delays of tested programs. We give one joint change of two sites, hide the entire calculation behind a recurring root redex, use one fixed test input, and get a sharp bound at **every** parallel price. These are ordinary proofs, with the full separation argument for the particular terms also checked by [Lean stdin](../experiments/captured-arguments/isolated_lean.py).

## 1. Operator and quantitative statement

Use pure β on finite λ-terms up to renaming of binders. Equality denotes β unless stated otherwise. Write

    Ω = (λv.v v)(λv.v v),    I = λv.v,    J = λp q.p q,
    G = λg u.g g u,           P(x) = λs.s x,
    H[x] = G G (P(x)),        F = λx.H[x].

All binders are chosen fresh as needed. Hʲ[x] is literal iteration of this template, with H⁰[x]=x. The depth of a closed class is the largest j with that class in the image of Hʲ on closed classes, or ∞ if it lies in all the images. Images are nested. A parallel round contracts any selection of existing redexes, inside first, and can be idle. Count the rounds on just the first arm of a join, allowing arbitrarily many on the other.

For all integers m,q≥0, put Lₘ=2m+8. Among closed Y,t satisfying

    Xₘ →* U ←* Y t    with at most q parallel rounds from Xₘ,
    Y z ≠ Xₘ            at a fresh free z,

the **maximum** depth of Y Ω is

    2 + floor((q+3)/Lₘ).                                               (1)

The same maximum holds even if Y is required to vary on closed inputs. The upper bound assumes only an open inequality. At m=0, prices 0 through 4 allow depth 2, prices 5 through 12 allow depth 3, and price 13 first allows depth 4. The first split of an operand supplies the three-round offset. For example, knowledge of a hit and the depth of Y Ω tests whether Y is constant openly without any assumption of continuity at closed arguments.

Indeed if all closed values are in the intersection, a hit gives a finite q by confluence, and (1) forces Y z = Xₘ openly. This includes a family fixed at every closed input, and even a family yielding periodic terms of possibly different periods. For the implications about families one can just use the coarser bound q+2 in place of (1). The proof of exactness concerns a single chosen spelling of Xₘ.

## 2. Calls with no unused code

Put

    Z(a,w,b) = λg d.g g (P(d a w b)),
    E(w,b)   = λa.a (Z(a,w,b)),
    D = λr w b.w (b (E(w,b))) r,
    R = λk.k G D.

Use fresh binders each time. For m≥0 form the two normal terms Wₘ,Bₘ by

    A₀(a) = a,             Aₘ₊₁(a) = λh.h (Aₘ(a)),
    C₀(f) = λv.f v,        Cₘ₊₁(f) = λv.v (Cₘ(f)),
    Wₘ = λp q.p (Aₘ(q)),   Bₘ = λf.Cₘ(f),
    Xₘ = D R Wₘ Bₘ.

Thus W₀=B₀=J. At fresh f,a,

    Wₘ (Bₘ f) a →* Cₘ(f) (Aₘ(a)) →* f a.                               (2)

At a successor contract the binder on v, then the binder on h, leaving the preceding index. At zero apply the last binder. This head path demands **every node** of Wₘ and Bₘ, including the local variable occurrences. In particular a neutral cut anywhere in either term blocks passage to f a when f is then used and a is demanded. Both are demanded below. At every index Wₘ calls p with just one operand. The [open request records](encoded-arguments.md#2-a-finite-record-and-its-exact-meaning) distinguish the indices and have no holes.

With w=Wₘ and b=Bₘ the literal head path is

    Xₘ →³ w (b (E(w,b))) R →* E(w,b) R
       → R (Z(R,w,b)) → Z(R,w,b) G D →² H[Xₘ].                        (3)

In the middle use (2) by substitution and leave the newly enabled application for the next step. This is a forward return, giving a fixed point of F.

**One original proof.** Take just m=0 in (3), with F X₀ → H[X₀] on the right. Use the components of [the reconstruction rule](encoded-arguments.md#1-the-changes-being-counted). The body application of the first J fires against the **second** binder of the second J during (2). The binder that eventually supplies E(w,b) is applied by the body application of that second J. The two selected vertices have no other contraction partners, and each occurs once inside the recursive operand in H[X₀], matched to itself on the right. Their component is exactly those two vertices. Here is the entire incidence check at that pair. Count an operator or a body by 0 and an operand by 1. In X₀ the two source addresses are 0100 and 10. The three initial binder steps put each code once in the active call and once in Z. In the active part the next three steps consume the two binders of the first J and the outer binder of the second. The seventh contraction pairs 0100 with 10. No active copy of either vertex remains. The four further steps pass the other copy in Z unchanged. At the final positions 1010100 and 10110 the two arms therefore give respectively the self-pairs (0100,0100) and (10,10). The right contraction involves only the ground vertex. These are all edges at the selected vertices. The [origin test](../experiments/captured-arguments/isolated_check.py) tracks every application and binder in both arms.

Keep all other operations ordinary, using I,I on independent components. Choose Wₘ,Bₘ as decoder and encoder of this one component. The altered J terms are

    λp q.Wₘ p q,        λf.Bₘ (λx.f x).

They reduce to Wₘ,Bₘ respectively, the latter since the f in Cₘ(f) is applied to an argument. Thus every Xₘ is obtained by the same proof and on the same two sites. This is a computable sequence on syntax. It is not an assertion that a varying program into the fixed classes can enumerate them.

## 3. Separation at the actual endpoint

Write V for the grammar

    V ::= G G  |  λu.V u,

with no dependence on u in the inner V. Every reduct of H[x] is V (P(y)) with x →* y. This follows directly by induction on reductions. G is normal, a step of G G gives the second form, and contracting a member of the second form on an operand passes that operand on unchanged. In P the head s is rigid, and weakening a closed field under the binder reflects reductions and equality. The same assertions hold with free names kept fresh. Every such reduct can reach a root redex, so H[x] is root-active. Its head path alternately contracts G G and the resulting binder on the field. The bottom argument is consumed repeatedly. No argument remains permanently pending. In particular, the field can be cancelled in β by confluence, whether or not any observer can evaluate it. This proves injectivity of F, also with open inputs. The head path of (3) has the same loop after its finite prefix.

### Canonical endpoints

Every reduct of Xₙ can reach a literal Hʲ[Xₙ] for some j. In fact one return (3) extends the full development of Xₙ, since D R is its only initial redex. In an enclosing H layer, a full development contracts G G and develops inside the field. Close the resulting application once to restore the enclosing layer. This works simultaneously in all layers, so the transition Hʲ[Xₙ] →* Hʲ⁺¹[Xₙ] always extends a full development.

We use this [parallel triangle](../formal/FrontierResearch/FastestPoint/Development.lean) consequence also in §4. If Tᵢ →* Tᵢ₊₁ always extends a full development, then every endpoint reached by q parallel rounds from T₀ can reach T_q. At an induction step join the next parallel step from the current endpoint against its reduction to Tᵢ, obtaining one parallel step from Tᵢ by strip. Its result reaches the full development of Tᵢ. Continue to Tᵢ₊₁. A sequence of ordinary β-steps counts as such rounds.

### Matching the number of arguments

Given Xₘ=Xₙ, take a common reduct and use the preceding argument on the Xₙ arm. We now have Xₘ →* Hʲ[Xₙ]. Use [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean) on this path. It leaves a weak head prefix, then only reductions inside the body of the head abstraction and in the arguments. In particular the number of arguments **applied to that first abstraction** is unchanged in this last part. This counts applications on the left spine, without looking into the first binder.

Before H in (3), only the initial stop has three arguments. Its last argument Bₘ is normal. Every stop with two arguments has last argument Bₘ, R, Aₘ(R) or D. To check the continuation segment, Wₘ has two operands, then one. The call Bₘ E has Aₘ(R) after it. The calls Cᵢ(E) (Aᵢ(R)) and Aᵢ₊₁(R) (Cᵢ(E)) each have one argument. E R and R Z have one, Z G D has two and its successor one. All the possible final operands at two-argument stops are normal. None is a P applied as template to an application. For Aᵢ₊₁(R) the field of P is always an abstraction. Bₘ and D have further binders, and R has two arguments on k.

When j=0, Xₙ has three arguments, hence Bₘ and Bₙ must agree literally, giving m=n. When j>0 the target has two with final operand P(Hʲ⁻¹[Xₙ]). Its field is an application, excluding every pre-exposure stop. The head path after H has only the two-argument G G (P(Xₘ)) and its one-argument successor. Thus j=0 is impossible there and j>0 forces

    Xₘ →* Hʲ⁻¹[Xₙ]

by reading the last argument below the binder. Induction on j proves separation. No comparison of β-inequivalent codes by a mere observation is used.

In passing, F has other fixed classes with a closed injection. Take

    U = λd v.G G (P(d d v)),          J₀(v) = U U v.

Then J₀(v) reduces to H[J₀(v)] with v free. To see injectivity for arbitrary v use a pack also at the **pending** operand, taking J₁(v)=U U (λs.s I v) instead. In a reduct of J₁(v), weak head factorization gives either a pending last two-field tuple or an exposed last one-field tuple. They cannot agree. Two pending readings at one endpoint give common reducts of the payloads. Two exposed readings give a strictly smaller comparison of the two original J₁ terms by the grammar of V. Induct on the size of the endpoint. This extra family will miss all Xₘ by §6.

## 4. How long the two uses of R stay together

The following synchronization of full developments gives the exact upper estimate. Use L=Lₘ, w=Wₘ, b=Bₘ, e=E(w,b), Z₀=Z(R,w,b), and write e R for the **pre-split** term. Its spine has one copy of R. In its contractum R Z₀ there are two.

One block of L waves runs Xₘ to H[Xₘ]. A wave extends one full development. For the last wave we will specify also a possibly partial parallel step reaching the same answer. The first four full developments are

    0    D R w b
    1    (λw b.w (b (E(w,b))) R) w b
    2    (λb.w (b (E(w,b))) R) b
    3    (λq.(b e) (Aₘ(q))) R
    4    Cₘ(e) (Aₘ(R)).

Use the displayed outer w,b for the terms supplied, and bound letters locally inside the displays. For example the third wave contracts the newly available Wₘ redex **under the pending binder on b** as well as the outer redex. Likewise the fourth wave contracts Bₘ on e under q. No redex is available inside E at this stage.

For m=0 term 4 is (λv.e v) R. One internal step gives e R without duplicating R. For m>0, in term 4 the occurrence of e applied to a bound variable at the bottom of Cₘ(e) can now also fire. In this wave it changes the bottom C₀(e) to e. Write C′₀=e and C′ᵢ₊₁=λv.v C′ᵢ. Thus at step 5 we have Aₘ(R) C′ₘ₋₁. Step 6 gives C′ₘ₋₁ (Aₘ₋₁(R)). Both pieces are normal. Continue in pairs of steps down to e R at step 2m+4. Each of those later steps has a single redex. For all m the end of the calculation is

    L−4    e R
    L−3    R Z₀
    L−2    Z₀ G D
    L−1    (λd.G G (P(d R w b))) D
    L      H[Xₘ].

At m=0 the full development from the **unmodified** term 4 directly gives term 5, since it also contracts e v. At L−1 the full development gives (λu.G G u) (P(Xₘ)). The end of the wave closes just the outer application. Contracting only the outer redex of term L−1 is a single parallel round to H[Xₘ]. Consequently L actual parallel rounds suffice for a block, and L−3 suffice to reach R Z₀. For upper bounds we use the extensions of full developments. For attainable prices we use the actual rounds and leave the enclosing H layers unchanged.

At every wave of the upper calculation restore every preceding H after its own full development as in §3. By the triangle consequence, **every** endpoint after q parallel rounds from Xₘ reduces further to

    Hᵖ[e R],                p = floor((q+3)/L).                         (4)

Indeed extend to the next pre-split stop, including a stop already reached. In a block the last price p before its value increases is at remainder L−4. This is why one cannot treat the single copy of R as two independent inputs from the start, or wait until the next complete layer before separating its uses.

## 5. Independent replacements from one input

We explain exactly how we use Ω instead of making assumptions about residuals at a join. A mask is a whole subterm headed by the free letter z with zero or more operands, in its local scope. Keep disjoint masks covering all the z's. A **cut** replaces a subterm by just one fresh free letter not bound in the expression. It is not required to produce a closed expression.

**Lifting.** Given a finite reduction Y t →* T with t closed, there is a reduction of Y z to T with disjoint subtrees replaced by masks. At each mask, filling t reduces to the former concrete subtree in that scope. Start with the argument as a single mask. For steps inside the concrete part of a mask, leave it alone on the open side. A step using that part as an abstraction in operator position extends the mask to include the application and argument, adding an operand on the open side. At other steps use the actual substitution, carrying, erasing, duplicating or nesting marks. Retain only the outermost masks. These rules preserve the reduction property by substitution, also under binders. One may split parallel steps into ordinary contractions.

**Projection to a single cut.** Suppose that at Ω such a masked term belongs to the image of Hⁿ for n≥1. Then for **any one** of the replaced sites in T, the term T with a single cut at that site belongs to the open image of Hⁿ. The open image means equality to Hⁿ[V] with V allowed free variables. In this statement restore all other subtrees of T exactly. It is important to control the scope of these restorations.

Take a join at Ω with Hⁿ[V]. The target arm has n nested layers with the grammar in §3. No subterm literally Ω can occur in those layers outside the last field. G has none, G G differs from Ω, the further V applications use a variable operand, and the pack and outer applications also have different forms. In contrast, a mask filled at Ω keeps a literal Ω in every reduct. No such mask can supply a binder across its boundary, even when further applied. On the mask arm carry whole copies of the masks under substitution, omitting internal work. Every surviving copy must lie wholly inside the last field. Indeed the binder and variable-head applications on the way to the field cannot have a zero head, nor can the outer application of a layer coincide with an Ω-headed spine. For the latter its operator is V, with an abstraction reduct. A subterm inside the separate V operator cannot contain Ω. The only remaining positions are inside the field itself.

Write M(z) for the **result** of the first lift, so Y z →* M(z). There are two different paths. We do not change or replay the first one.

    Y z →* M(z)       with one mask per replaced site of T,
            M(Ω) →* Q ←* Hⁿ[V].

We need a single cut at T, which corresponds to a choice at the **source M(Ω)** of the second path. We do **not** need a single cut at Q. If two masks in M(z) were copied from one source during the first path, we may still distinguish them here. We will never claim that the changed term is an instance or a reduct of Y z. For example, let Y=λx.H[x I] and t=λu.A with A closed. Take T=H[A], M(z)=H[z I] and n=1. The selected mask corresponding to A is the **entire** z I, and M′=H[z′], not H[z′ I]. There is no attempt to run the local calculation (λu.A) I with a neutral operator. For a chosen site make the following changes at M(Ω).

* In that one mask replace the **whole** Ω-headed subterm by a fresh free letter. Carry this mark on whole copies, ignoring reductions inside them.
* In each other mask restore **only** the marked Ω occurrences to the original closed t. This includes marked Ω's inside its operands. Keep all the operand syntax. Carry marks on these closed leaves, skipping just their Ω self-steps. In particular **replay** original reductions in the operands of those other masks, including any that erased variables.

No redex crosses an original marked boundary by using it as a binder. Replay all other steps, leaving any new redexes uncontracted. By induction, the new endpoint is the old one with just the indicated changes at disjoint surviving copies. Discard marks inside a dropped whole mask, including if substitutions put them there later. The changes affect only the innermost field. That field remains independent of all the pack selectors, since the replacements at the endpoint are by closed t or a fresh external letter. Thus the changed endpoint still belongs to the open image of Hⁿ. At the changed **source**, each undropped mask is now filled by t and reduces in its local scope to the actual subtree it had replaced. Thus for the altered source M′ we have

    T with one cut ←* M′ →* Q′,

where Q′ may have **any number** of changes in the last field, including zero. For instance a later step (λx.C[x,x]) Ω → C[Ω,Ω] with the operand selected becomes (λx.C[x,x]) z′ → C[z′,z′]. No mixed result at this step is required. If instead copying happened before M(z) and the two masks there are z,z, the two separate source changes give z′,t there without any replay from before M(z). This proves the required single cut by conversion through M′. In particular erasure of the chosen copy on this second path does not weaken the conclusion. It is the cut on T that the next test excludes.

**[Lean check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7844890851).** The [stdin test](../experiments/captured-arguments/isolated_lean.py) proves the needed implication directly. For every closed Y,t,T, from Y t →* T and Y Ω = Hⁿ[u], either Y z →* T with z free or **some single cut** on T belongs to the open image of Hⁿ. In the test one first continues the join at Ω to literal layers Hⁿ[u′]. This is possible by the full developments of §3, with a new development of u for the field.

This is the [corrected scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7844375809) of the claim. Arbitrary new terms in a mask's scope need not work. Already under a binder λs.s Ω replacing Ω by s would introduce dependence on the selector. Also, projection alone does not eliminate a neutral in the last field. That needs the following calculation on the **particular** pre-split term.

## 6. Which cuts get through?

**One layer.** If H[x] with one or more cuts outside x is still in the open image of H, with cut names fresh for the surrounding binders, then no such cuts actually occurred. For the pack, a neutral replacing it, its body or the head s cannot reach a pack. If a cut covers the outer application or G G, it gives a neutral head, impossible. Consider the two G's as possibly cut separately. In a successful computation a copy applied to v and u must pass on

    v v′ u′

where v′ is v or a cut letter and u′ is u or a cut letter. Every other cut in λg u.g g u gives a neutral head when this copy becomes active. A neutral head is impossible at any later stage, by the grammar in §3 and confluence. The first G activates the second G. If v′ was damaged in the first, the following call uses a neutral operator. If damaged in the second, the same happens at latest on the fourth activation. Thus only cuts at the operand u can remain in these copies.

A missing u replaces the last argument of the loop by a fresh neutral permanently. Advance to such a call. Both weak head stops from then on have that neutral last operand. By exact factorization all its reducts still end with this neutral. A genuine H layer always ends in a pack, impossible. This proof also works when the two copies have the same cut. A cut strictly inside x is just passed along, and can be tested by cancelling H **in β**. It cannot be tested by demanding an observable descent into the loop.

**The pre-split term.** Write e=E(w,b) with w=Wₘ,b=Bₘ. Every single cut anywhere in e R takes the result outside the open image of H³. We check even cuts at the applications, variables and binders themselves.

* To give the first H layer, (λa.a Z) R must still use a to call R, which must use k to pass its arguments G,D to Z. Replacing the application, active binder, active variable or any of these calling prefixes by a neutral blocks. In Z the binders on g,d must survive, and the g g and P spine, together with G, are checked by the one-layer test. In particular both uses of a in the body of e are accounted for separately. The use in d a w b is discussed next.
* If a cut is in the recursive expression d a w b of Z, then after cancelling the first H we have D R w b with that cut. A cut at a left prefix or the head d gives a neutral head. A cut of a itself supplies a neutral as R, which (2) calls at the next activation. A cut in w or b blocks (2), since every node there is used. Thus in this case the next layer fails.
* It remains to cut D within R. After the first layer we have D′ R′ w b, with precisely that cut in the first D and a copy in R′. The active D′ must provide all three binders. Its application spines w (b E) r and b E and the occurrences of w,b and r there are all demanded in (2) and the following application of E. In particular cutting r makes the latter a call on a neutral. If this reaches the next layer, the active E and the G,D argument passing must work as in the first bullet. The only remaining possibility for the active cut is in the recursive d a w b of this copy of Z. A cut at either of its variables w,b now supplies a neutral in place of a whole code. The second bullet applies at the next call, even with the same damage in its D′ and R′, since the outer application of the codes and the call of the operand precede any use of the next recursive expression. This excludes a third layer.

These are finite head calculations to a displayed **piece of syntax** followed by an exact field comparison. No requirement that weak head reduction display the field has been imposed. The reduction to the next layer inside the field can be made independently.

**Upper bound.** Given the join in §1, continue to (4) and lift the resulting reduction of Y t as in §5. If the depth at Ω were at least p+3, any mask would give a single cut on Hᵖ[e R] still in the open image of Hᵖ⁺³. The one-layer test and cancellation force the cut into e R, contradicting the three-layer test. With no masks the open path itself gives Y z = Xₘ. This proves the upper inequality in (1).

### Attaining every maximum

Inside the copy of D in R **only**, change the d of d a w b to z d. Use a fresh free z. Denote these terms by D′,R′, retaining z in the notation. At I the original terms are restored by reduction. At free z two calls give

    D R′ w b →* H[D′ R′ w b] →* H²[z D′ R′ w b].                     (5)

At Ω the term under those two layers cannot be an H value. Its head keeps a permanently pending argument, or directly its immediate operator has no abstraction reduct whereas that of an H layer always has one. The application spine outside Ω cannot be consumed. Thus (5) realizes depth exactly 2 at price zero.

For p=floor((q+3)/L)>0 use instead

    Hᵖ⁻¹[R (Z(R′,w,b))].

At I reduce the altered subterm back to the original inside the continuation. This gives the same term as (p−1) blocks and the first L−3 rounds of the next block on the Xₘ arm, a total of pL−3 ≤ q rounds. At Ω the additional independent copy of R supplies one more layer around (5). Cancelling the p layers gives depth exactly p+2. Abstract z to obtain the required closed Y in each case. Each family genuinely varies at I and Ω since Xₘ has infinite depth.

## 7. All programs giving a particular answer at F

We can make a different test with **the operator** in the parameter position. Let f be a free variable. The following [word calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7844448352) holds for every term M with no other free variables.

> M(F) = Xₘ if and only if M(f) is equal by **open β** to a finite word of the two operations f(·) and H[·] applied to Xₘ. After deleting all trailing H letters the word is unique. If a join at F costs at most q parallel rounds on the Xₘ arm, this reduced word has length at most
>
>     floor((q+1)/Lₘ).                                                  (6)

Here M(F) means literal substitution. A written program Y may use M(f)=Y f. The cost refers to the spelling used for the join. Every word of positive length n ending in f admits a spelling attaining its minimum possible price nLₘ−1. The empty word admits price zero. Formula (6) has a **different offset** from (1).

In particular put P₀=λx.P(x). For every such M the depth of M(P₀) in the images of P₀ is exactly the length of the **initial** run of f letters in the reduced word. Each literal P layer cancels by its rigid head. The remainder is either Xₘ or an H value, both with no abstraction reduct. This excludes a closed fixed-point choice giving Xₘ at F even if one asks for a fixed value at just F and P₀. No assumption of an open fixed-point equation on M is needed. Also no productive open program can give Xₘ at F, since one more unary f head cannot be exposed after that initial run.

**Proof.** From any such join advance to

    Hᵖ[Z(R,w,b) G D],          p=floor((q+1)/Lₘ),

by the same waves. This time use the last position at remainder Lₘ−2. Mark the supplied F's on the path from M(F). The two allowed forms of a mark and their readings are

    λx.V (P(x))       read as f,
    V (P(U))          read as f followed by the reading of U,

where V is the grammar of §3. An unsaturated mark stays in the first form under reduction within it. On application it consumes its operand once, becoming the second mark. The second never supplies an abstraction, even through the repeated root contractions. Inside it retain only the other marks belonging to U. Its field is weakened under the fresh pack binder and every step inside the field comes from an ordinary step before weakening. In the second form this also covers occurrences of surrounding variables from the operand. The supplier never binds any of those variables. All exterior substitutions commute with the reading, copying, dropping and nesting marks in operands. These rules give the same open β-class as M(f) throughout. They use only marks descended from the original parameter occurrences. No syntactic recognition of an unmarked copy of F is assumed.

At the selected endpoint every saturated mark must cover a **whole** H layer. Indeed Z(R,w,b) G D has just one redex, Z(R,w,b) G, and its only nonnormal subterms are that redex and its application to D. The final arguments G and D are not packs. All its proper abstractions are normal. Among enclosing layers the pack binder has a variable head, and the G G subterm does not end in a pack. There is no unsaturated marked binder anywhere. Thus the reading simply replaces some of the p layers by f. The remaining tail equals Xₘ by (3). Conversely at F every word does give Xₘ. Cancel identical initial symbols using the neutral free f or §3. An f head cannot match H or Xₘ, which are root-active. An empty suffix can be expanded by H using fixedness until any first unmatched f. This proves uniqueness after deleting trailing H's.

For sharpness let the last f of the reduced word stand for the expression

    (λd.f (d R w b)) D.

This is f Xₘ by β. At F it reaches the stop at Lₘ−1, before applying that pending binder. All preceding letters can be reduced to literal outer H layers. By §4 this gives the claimed price nLₘ−1. Formula (6) rules out a smaller price at **any** spelling of the same open class.

## 8. What this rules out

Changing the proof, the coding of the application or the fixed representative cannot produce a nonconstant closed family of fixed answers **through any of these particular hits**. Even a finite chain of such moves cannot start from one of the Xₘ. This is a stronger obstruction than failure to interpolate two records through the decoder equation. The same F supports the closed injection of §3 elsewhere. The examples also do not give a general upper bound on the dynamic duplication forced at finite count. They show why even a genuine infinite sequence of hidden histories in a fixed proof need not be enumerable by varying a parameter over the full closed domain while remaining in the fixed classes.

The global issue for two records survives. Is a different injection elsewhere, or another infinite sequence, compulsory for an **arbitrary** operator if changing a matched call and binder gives two distinct answers? Neither the finite-count examples **within** one proof in the previous test nor isolation at prescribed points establishes that implication.
