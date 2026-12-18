# Which fixed points can the first back expansion identify?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824966819) · [Unexpanded operand](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7825232859) · [Labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7825353232) · [Checks](../reviews/first-back.md)

In [One instruction per level](level-proof.md) a special print fixes P at just the intended parameter K. A trial is allowed to identify another solution with the default. Can the position of the special print let us recognize when we must withhold that permission?

1. With the full approval rule there is a realization in which **P equals the default**, even though the special back prints the literal packet with the unexpanded P. The corresponding final filtered operator has exactly one fixed class, counting every closed input.
2. A different rule on the same templates realizes **exactly n classes on a promise**, for every n ≥ 2. It includes all the first-back solutions in row K, all ordinary fixed-point combinator answers, a larger class tested on two divergent inputs, and all fixed points with sufficiently cheap returns through arbitrary words of the rows.
3. That operator has **countably infinitely many** fixed classes in total. A single closed program injects all closed classes into solutions outside the whole promise, including outside every productive specialization. The escaping terms delay the packet inside their first binder. A delay before reaching the binder alone would give no charge against an arbitrary productive head path at a common application.

The positive-level approvals cover different sets in the two examples. The first uses a particular realization of one print. We have no merger theorem for a prescribed decoder computing every packet from its closed syntax alone. The original [TLCA 25](../research/problem.md) remains open. These are ordinary proofs in finite pure λβ. There are focused Lean tests of two inferences.

## 1. One modified occurrence

Write = for β-conversion, →* for forward reduction, I = λx.x, Ω = (λx.x x)(λx.x x), and ⟨x,y⟩ = λs.s x y with fresh s. Nest pairs to the right. All arguments are closed unless names are explicitly free. All displayed syntax is by insertion with fresh binders.

Recall the [normal list generators](finite-without-return.md#2-normal-generators) with the [spine indices](fixed-endpoint.md#forcing-both-charged-prefixes). Use Nₖ = λh.h I … I with k+1 operands, t₀=N₀, S(t)=λh.t h I, and tᵢ₊₁=S(tᵢ). Under a binder a the generators with front and back programs E,D are

    f₀ = λf g t y u.f f g t (a E(t)) ((f f g S(t) y (g f g S(t))) u)
    g₀ = λf g t.(f f g S(t) (a D(t)) (g f g S(t))) (g f g t).

Write L(q) = λa.f₀ f₀ g₀ t₀ (a q) (g₀ f₀ g₀ t₀). A front expansion inserts E at the node and carries the old packet into a new first child. A back expansion at the terminal supplies a new last child carrying D. There are two indices. A **list address** counts child descents. A **recursive level** is written in a packet. Put

    J(i,c,q) = L(⟨i,c,q⟩)
    T = λd i c x.J(i,c,d d S(i) c x)
    Rᵢ(c,x) = T T tᵢ c x                A_c(x) = J(t₀,c,R₁(c,x))
    V_c = λu.A_c(u u)                   b(c) = V_c V_c
    α = ⟨t₀,K,Ω⟩                        P = L(α).

Use K with an abstraction reduct, specified further in §3. There is one special address, zero. Its ordinary front gives α. Its ordinary back gives ⟨t₀,K,R₁(K,P)⟩. At positive addresses use the instructions of §2. These never print a level-zero packet.

Here is the change enabling a uniform fixedness proof. Replace the back program in **just the leftmost g₀ of the terminal** of P, obtaining

    X(z) = λa.f₀ f₀ g₀ t₀ (a α) (g_z f₀ g₀ t₀),        g_I ≡ g₀.

The modified back at address zero gives, with z free,

    Q(z) = ⟨t₀,z K,R₁(z K,X(z))⟩.                                      (1)

Its new child and its remaining terminal use precisely the original f₀,g₀, because these are the two supplied arguments. Write B₁(q) = f₀ f₀ g₀ t₁ (a q) (g₀ f₀ g₀ t₁). The comparisons

    X(z)               →* λa.f₀ f₀ g₀ t₀ (a α) (B₁(Q(z)) (g₀ f₀ g₀ t₀))
    A_{z K}(X(z))      →* λa.f₀ f₀ g₀ t₀ (a α) (B₁(Q(z)) (g₀ f₀ g₀ t₀))

use one back and one front respectively. In particular X(I) is **literally** P. Removing the two I K heads in Q(I) gives the ordinary packet, without changing P at all.

### Finite syntax for (1)

Fix h≥B≥2. Use h extra copies of I on a spine. Define

    C_z(v) = λn.n I Iʰ v v I n z
    D_z(t) = t I C_z(V) t ⟨t,λr.r z⟩.

Here V is a closed normal program independent of z. Use an independent normal front program with its own V, z=I and a disjoint normal marker, say λp q.p. Both programs are normal on free t at the installed z=I. The V in the back is constructed as follows.

* In all back controls use v in place of V. This gives actual finite expressions Lᵛ, Rᵛ and Xᵛ(z), the last one changing the single indicated g. Write Qᵛ(z) for (1) with these replacements. The front control in these expressions has no literal occurrence of the back V.
* Take V = λv e n z.M. At n=N₀ have M select the branch λw s.(Qᵛ(z)) s. The w argument is the discarded final tag. At positive indices use the ordinary numerical program below. Protect the applications of M by e, replacing U W recursively by e U′ W′, leaving normal subexpressions alone. This makes V normal. In particular the two displayed v's in a new control are neutral arguments, and the free z is allowed in its marker. The supply v:=V reinstalls the entire literal program.
* For the zero test, n feeds k+1 identities to a receiver followed by a sentinel. Ignore the first identity. With J₁=λx y.x and J₂=λx y.y take d=λd b u.u J₁ J₁ I (d d J₂) b. Then n (λl.d d J₁) J₁ returns J₁ just at k=0 and J₂ otherwise. Indeed u J₁ J₁ I selects the first branch for I and the second for J₁. The front at zero uses the same test and α.
* For a normalized index the raw program takes 2k+h+7 steps to V V I Nₖ z ⟨Nₖ,λr.r z⟩. These are k+3 up to the control, one supply of n, k+2 for Nₖ I, and h+1 through the last I V. Each next redex is new. Even at arbitrary z only work inside the two copies of z can precede or accompany these steps. The control and marker can advance independently. In the rest of the head calculation the marker stays last through the w binder, and is consumed just as the first binder of the whole output appears. The head path uses no step in z. In the zero case, from this first binder one parallel round removes any remaining e guards at e=I. One more removes the application of the literal pair to s under λs, recovering the pair up to renaming. At z=I this second round can also remove both I K heads by parallel substitution. The cost is at most two even if K has no normal form.

The insertion of s is justified by the literal pair constructor. For the guard calculation, removing an I head on the spine leaves the same application with its arguments still suspended. Substitution in those arguments copies the protected expressions. The selected zero branch was an argument throughout selection, so after supplying w only the protected pair application under s needs cleanup.

At k>0 use the numerical calculation and last-argument continuation of [Fixed endpoint §3](fixed-endpoint.md#literal-dispatch-and-sparse-addresses). It computes a syntax number before discarding the tag. From the first binder the finite decoding path to the exact packet has computable length depending on the packet and fixed continuation. As there, use a program template given its own index to compute both literal normal generators. The front uses the index to reconstruct the back when calculating packet **syntax**. It needs no inlined back program. The back inserts the front control as ordinary finite text. Thus constructing the two controls from an index is a terminating text computation, also for templates containing X(z). In particular neither the installation of V in (1) nor a proof check requires execution of the object being constructed.

The positive sparse addresses and budget calculation are as in [One instruction §1](level-proof.md#1-the-two-programs). An instruction has arbitrarily many possible padding numbers. Use only the first address where both savings suffice, testing smaller padding numbers for that same instruction. The positive packet texts and decoding bounds are independent of this choice. The longer prefix only improves the bound. All other positive addresses use a reflexive filler with first field I. The syntax experiment for the literal zero branch is separate from the positive numerical dispatcher.

## 2. A merger in the full program

For each approved trial i≥1 with literal terms cᵢ,uᵢ, print at a separate positive address the endpoints

    ⟨tᵢ,cᵢ,Rᵢ₊₁(cᵢ,uᵢ)⟩,        ⟨tᵢ,cᵢ,Rᵢ₊₁(cᵢ,b(cᵢ))⟩.              (2)

The [list link](finite-without-return.md#realizing-links) and insertion into the i previous levels imply A_{cᵢ}(uᵢ)=A_{cᵢ}(b(cᵢ))=b(cᵢ). For the full schedule take all finite actual proofs uᵢ=A_{cᵢ}(uᵢ), except when the search for cᵢ=K has succeeded by stage i. Use a coding bounding the whole proof script by i. Then each approved uᵢ equals b(cᵢ) and every row c≠K has just b(c) fixed. This uses actual equalities and includes nonnormal inputs.

By §1, X(z)=b(z K) whenever z has no abstraction reduct. Indeed z K has none either. The equality is a c.e. β-saturated test of z. By [zero avoidance](zero-return.md#2-all-zero-arguments) it holds for all closed z, so **P=b(K)**. Equivalently, if it failed somewhere, a self-referential wait returning that counterexample upon acceptance and Ω on seeing its own abstraction reduct could do neither, giving a missed zero. No claim about the full count of A_K follows from this merger alone.

For the final filter of [Nested lists §1](nested-lists.md#1-from-the-proposed-count-to-the-first-obstruction) take a tester key K and q such that

    q(y,x)=K    iff    (y=P and x=P) or x=b(K) or x=b(q(y,x)).

At any fixed x of x ↦ A_{q(y,x)}(x), off-key uniqueness forces q(y,x)=K, since otherwise the last test fires. The equivalence now gives x=b(K), and b(K) really is fixed. This counts **all** fixed classes of that filter, for every y.

### What cannot be read from the script

Even asking for the entire specialization of the displayed proof does not give a decision procedure for z K=K. Take z waiting for any specified computation to halt and then returning I, with no abstraction reduct on failure. The closed fixedness proof is available before waiting. On success z K reduces to K and X(z) reduces to the original P. On failure z K has no abstraction reduct. Thus positive instances are c.e.-complete on these scripts. There is no total computable bound on a positive equality certificate from the script when it exists, in any effective coding with finite bounded search.

In particular a c.e. signoff containing all off-key scripts must include some positive instance in this very family. This applies even after omitting any finite set of positive script codes, by hardwiring the exceptions. For stage cutoffs there are arbitrarily late positive trials of precisely this form, whose inputs actually reduce to P. The earlier [common family example](protected-class.md#2-one-ordinary-open-fixedness-proof) installed a forward reduct of a named solution as the permanent address of recursion. Here the printed packet can first be restored with its original operand and the occurrence to change is in that operand's untouched terminal. The numerical-only realization need not expose this occurrence.

## 3. An exact count on a promise

Fix n≥2 and set r=n−1. Choose a closed value T₀ testing any c.e. β-saturated relation by equality, as in [Nested lists §1](nested-lists.md#1-from-the-proposed-count-to-the-first-obstruction). Put

    K = λa₁…aᵣ.Ω a₁ … aᵣ T₀
    Eⱼ = λx a₁…aⱼ.x a₁ … aⱼ                (0≤j<r).

K still tests by equality by putting the result of the original test in place of T₀. The spine beginning with Ω cancels all its operands by confluence. The Eⱼ are different normal forms, with E₀=I. Each Eⱼ K reduces to K up to renaming.

**Test on a promise.** Suppose z K=K. Look at z x with x fresh, following weak head steps and entering at most r successive binders. Either one sees all r binders, or one stops at j<r binders with head x, in which case z=Eⱼ.

Indeed z has an abstraction reduct, since z K does. Thus λx.z x=z by reducing through that abstraction. An infinite search for the next binder or variable head at j<r would persist on substituting K and contradict the r binders. A previous bound name as head is excluded in the same way. If the head is x with l arguments, the substitution contributes exactly max(r−l,0) further binders. Hence l=j. Under the r binders the first j arguments after substitution must reduce to the respective bare variables a₁,…,aⱼ by confluence at the rigid Ω spine. Their head calculations cannot consult the substituted K, which can never yield a variable head at any arity. Thus the same reductions to those bare variables are possible openly, proving the claim. In particular reaching r binders is incompatible with any of the protected Eⱼ. This uses no η.

Let F be the literal λx.A_K(x). Use the following **different** schedule of (2), in row K only. Give every eligible script its own i. The price j(M,N) is the least sum of the two parallel lengths to one common reduct, with infinity for no join. The [rectangle calculation](join-cost.md#1-what-changes-when-we-apply-f) gives the triangle inequality. Choose Wᵢ>1. Each instruction saves Wᵢ on comparing its raw end with an old literal packet. Take Wᵢ strictly greater than any C below in that script.

| Trial input u | Evidence |
| --- | --- |
| X(z) | z K=K and z x reaches r binders at fresh x |
| u | Some positive period under F and a join u=W(u) of price C<mB for a word W of m≥1 layers A_d |
| Y F | Both Y Ω and Y (Ω Ω) return at positive powers of their respective operators |

In the third row the tests are Ωᵖ(Y Ω)=Y Ω and (Ω Ω)ᑫ(Y (Ω Ω))=Y (Ω Ω), p,q≥1, where powers denote iteration. All tests use finite scripts. The words in the second row allow independent arbitrary closed letters. In that row the A_K fixedness proof can be replaced by a positive period since A_K(u)=b(K) makes every positive iterate b(K).

In the first row u is fixed by the displayed proof of §1. In the third row use the [two divergent tests](closed-choices.md#2-why-the-tests-can-be-repeated). The term Y f on a free variable has a weak head path to f p(f) such that λf.p(f) passes the same tests. To recall the argument, lift the path exposing an Ω application at Ω, where no copy can supply a binder. The literal Ω head alternative contradicts the second test, leaving f with exactly one operand. Both zeros cancel their operands, giving the tests again for the operand. Hence Y F=F(p(F))=b(K), using the link for the new passing program. No assumption of fixedness at F entered this approval. Consequently **all** the printed ends in (2) are pairwise equal within their own instruction in β, under this schedule too.

Consider the following promise on closed x, allowing all changes of spelling.
* x=X(z) for some z with z K=K.
* Or x has a positive period under F and a mixed word certificate as in the second row at some spelling.
* Or x=Y F for a Y passing both tests.

The first clause covers exactly those X(z) which are F-fixed. In fact a fixed X(z) gives A_{z K}(X(z))=A_K(X(z)). The [list kernel](finite-without-return.md#reading-a-finished-forest) forces the parameters equal since every link preserves the second field at level zero. The points on this promise are all fixed, and yield at most the following n classes by the preceding argument.

    X(E₀), …, X(E_{r−1}), b(K).                                           (3)

All are attained. In particular b(K) has a one-step return and B≥2. The last test covers every ordinary fixed-point combinator, including any choice satisfying the fixed-point law on all closed inputs. We will prove distinctness and at the same time find infinitely many further answers.

## 4. Putting the delay in the packet

For a closed t put τ(t)=λs.s t and g(w)=w (λk.I). Use

    M(u) = ⟨t₀,K,R₁(K,L(u))⟩.

Choose l≥B+1 and protect M(u) at g(w) by the guard rule of §1. Then replace u by g(w) d Iˡ d w. Put the resulting expression under l unused binders followed by d,w to obtain N. Define

    U(t) = N Iˡ N τ(t)                    Z(t) = L(U(t)).

N is closed normal. Until all l+2 supplies a round can take at most one spine contraction, with the only independent work inside t. In particular the occurrence of d in the recursive application is blocked by w even after d is supplied. The final supply immediately gives a packet binder since the outermost constructor in M is a pair. After any such prefix the label is some reduct t′. The guards g(τ(t′)) go to I in two steps and their heads disappear in the next parallel round. This also removes the guard on d and restores precisely M(U(t′)). Thus Z(t) is F-fixed for every t.

Before that binder the final operand is τ(t′). It cannot equal the tag ⟨N₀,λr.r w⟩ on a pending special back because the rigid heads have respectively one and two arguments. Two unequal labels cannot give a pending match between two U's either. To a common binder we can deduct l+2 on that arm, later spending at most three on the other arm by the rectangle. This saves at least B. We make both compulsory deductions before either cleanup if both sides pay.

## 5. The two comparisons

Use as protected sources S all X(z) with z=Eⱼ for some j<r and all Z(t), at arbitrary closed spellings of the labels. Let

    d = min { j(S,v) + Wᵢ | S protected, v a literal end input uᵢ or b(K) at i }.

The minimum of the empty set is infinity. This definition is mathematical. In particular the printer never decides whether a source is protected.

For a join of a protected S with A_c(y) at total price p, we obtain another protected S′ of the same kind with its label reduced and

    p ≥ B + min(d, j(S′,y)).                                             (4)

For a comparison with X(w) at a label unequal to that of S if S is an X, the same bound holds with y=X(w′) at a reduct w′. This statement also applies to every Z(t) against X(w). For Z(t) against Z(s), t≠s, use y=Z(s′).

Here are details ensuring (4) despite reductions anywhere under binders.

**Positive levels.** A comparison of Rᵢ(c,S′) with Rᵢ(e,y) at i≥1 gives price at least min(d,j(S′,y)). This is [One instruction (1)](level-proof.md#2-the-comparison-down-the-recursive-levels), weakening the minimum to d. In brief a pending application still compares the actual last operands. At exposed binders, follow the old left packet. At old against old the comparison of the next recursive levels is inside a smaller endpoint. At old against a print its level is i and the saving Wᵢ gives a cheaper comparison to the corresponding R call on an end input v. Induct on price, then endpoint size, using Wᵢ+j(S′,v)≥d. The pending arguments need not normalize.

**Order at the root.** Apply the [matched expansion calculation](ordered-links.md#2-actual-joins-including-unfinished-reductions). It factors to the actual endpoint with the given budgets. With f fronts and b backs the sequence at address zero consists of f copies of the α front, the original packet and b back prints, including their origins. For X only, the first back is its changed print (1). The matched expansion still works because the altered terminal has exactly the same three supplies with unchanged children and tail after those supplies. The supplementary pending case is below. The earlier front expansions preserve that terminal exactly once. At the pending last supply of a front the comparison of the bodies prepends a child to the fresh tail variable, which is then replaced by the separately compared tails as in the cited proof.

At every comparison of level-zero packets in corresponding child forests the actual input occurrences meet directly at the same budgets. A first separation would have to use a later list address preserving the numeral t₀. No such print exists. This holds also for U(t), whose level is seen by conversion to the packet of §4. There are now only three possibilities.

* Against A, a Z has equal front counts. A discrepancy would put one packet whose last field has a binder reduct against an α, with last field Ω.
* Against an X, an A or Z must have **exactly one more front** than that X. Equal or fewer would match its old packet against α. Two or more extra fronts would match the first changed back against α. Thus the old A or Z packet meets precisely the first changed back. This is also why an ordinary later back cannot take its place.
* Two X's have equal front counts or an α would meet a back. When there is a back the two first changed backs must meet. Likewise two Z's have equal front counts and their old packets meet.

**Before either first back.** In a comparison of X(z) with X(w), one expanded and one pending terminal cannot agree. The expanded child as operator has no abstraction reduct. At any head stop before completing the back the immediate operator still has one, even after the restricted suffix by confluence. At two pending stops the number of remaining arguments must agree. Supply any missing f₀,g₀ to the equal partial operators and use a fresh name t instead of the still unsupplied final index. By congruence this gives equal first children applied to the terminal at t. Cancel the last application since the child as operator has no abstraction reduct. Its old packet is D_z(t) or D_w(t) with head t. At later addresses all prints use Sʲ(t), j≥1, retaining this index in their final pair tag. With t free, applying that numeral expression to I has neutral head t after the successor steps, so no tag can be consumed. Its first field cannot equal t. Thus the two old inputs must align by the same ordered comparison on free terms. Their final markers give z=w. This handles work under the partial binders before the index supply. We use no price bound in this case.

**Prices.** The required old packet of A is literal. U(t) against an A or another unequal label or a changed back pays the charge of §4. A pending match of two different changed backs is impossible by the last markers ⟨N₀,λr.r z⟩. In the binder case §1 gives at least h+7 compulsory rounds on each changed arm, then at most two rounds of cleanup. The surviving label comes from the control, regardless of reductions in the marker. The back index is already N₀. For the label variant z′ the resulting packet has exactly R₁(z′ K,X(z′)), with no need to normalize the parameter. The two raw arms, or a raw arm and a delayed packet, pay their compulsory prefixes before the rectangles restoring the literal packets. At least B is saved in every required comparison. Projecting the R fields and applying the positive-level result proves (4).

## 6. Why the count stops at the promise

Let the rivals be all X(w) with w K=K and w x reaching r binders, and all p(F) with p(f) exposing arbitrarily long chains of unary f heads by open reduction. The second collection includes every Y F of the third trial type. It need not be c.e. An open head computation of such a p reaches f p′(f) with the same productivity property for p′. On substituting F its first binder is precisely A_K(p′(F)). Every S is already a binder. Thus the [budgeted head factorization](../formal/FrontierResearch/Directed/Budget.lean#L81) allows this first binder on the rival side at the original price. For the first collection any reduct of w still satisfies both requirements and differs from each Eⱼ.

Consequently if a protected source meets any rival at a price below d+B, (4) gives a comparison of a protected source with another rival at strictly smaller price. This cannot continue. The same argument applies to an unequal pair of protected labels, or to a Z against an X.

If d is finite take S,i,v attaining it. Write p=j(S,v)=d−Wᵢ. A rival v is already excluded. Otherwise v has a word return of price C<mB and C<Wᵢ. This includes the default at C=1. By triangle and m applications of (4),

    p+C ≥ j(S,W(v)) ≥ min(d+B, mB+p).

Indeed after m transfers every remaining S′ satisfies j(S′,v)≥d−Wᵢ. An earlier trial exit retains at least d+B. Both alternatives contradict the bounds on C. Thus d is infinite.

All comparisons just excluded at prices below d+B are now impossible without qualification. In particular the protected X's are distinct from one another and from the default. Every Z(t) differs from them, from the default and from every productive specialization. Two Z labels agree in value precisely when the labels agree, with the converse following by congruence. This proves the exact count in (3) on the promise and the infinite lower bound outside it. The upper bound of countable infinity follows from finite syntax.

### Resumption

Freeze recognition just from the first back and from the three families in §3. In the full example a fixed proof can carry a changing parameter in a generator while restoring the literal prescribed operand on specialization. In the finite promise example the entire first-back family in one row has the intended count. The escaping points survive every approval mechanism satisfying the same two comparison and return hypotheses. Adding all those proofs still leaves the original problem open.

The question for a separation proof with the numerical-only decoder is whether a **different** specialization through P is forced, or whether all late key trials can be excluded before assuming separation. A different route to a finite example would need a condition covering solutions such as the arbitrary inside-packet delays while retaining the desired exceptions.
