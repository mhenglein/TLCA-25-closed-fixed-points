# Transporting an argument through a fixed-point equation

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7805913650) · [Prior test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7806082176) · [Two consequences](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7806245275) · [Review](../reviews/open-transport.md)

**Question.** Can the extra solutions of a transported equation distinguish closed fixed points of its base? We can force a strong failure. A closed injection of all β-classes into these solutions can give just **one** value on all closed evaluations. Even applying an arbitrary closed operation to the programs themselves need not separate any two fixed classes of a hypothetically finite set. Conversely finite count forces a uniform bound on transporting iterates through a rigid template, including costs in the reverse direction.

Use finite untyped λ-terms, pure β, allowing divergent terms throughout. An equation at a free argument is called open. We count all closed fixed classes. The statements are ordinary proofs. [TLCA 25](../research/problem.md) remains open.

## 1. A lifting test and its limitation

Say F retains its input if no positive power Fⁿ z has a reduct omitting the free variable z. This is necessary for two fixed classes. Consider the closed operator

    H g = λx.F(g(T x)).

Here T is any closed term. If F fails retention, H has just one periodic class, since a power acts constantly. If T fails retention, every complete backward history for H consists of constant abstractions and the histories are exactly the constant lifts of those for F. Indeed Hⁿ z = λx.Fⁿ(z(Tⁿ x)) for n positive. Its image then consists of constant functions and H(λx.a) = λx.F a.

If both retain their input, [Erasing arguments §1](erasing-arguments.md#1-the-test) already gives an injection into the fixed classes of H. Apply the test to the template λx.a. For the failure of omission, mark each z(Tⁿ x) as a whole in the power above. The free z prevents any application of a mark from contracting. Each mark retains x, and erasure of all marks would replay as erasure of the free input of Fⁿ.

### Stronger failure of transfer

Suppose F,T both retain their input. Let R be **any computably enumerable list of true β-inequalities** between closed terms. There is a closed expression g(a) in a parameter a with all these properties.

1. With x fresh, g(a) x = g(a) (T x) = F(g(a) x) openly. The terms g(a) are abstractions after their parameter is supplied. In particular they are fixed by H.
2. For any terms a,b, even open ones, g(a) = g(b) iff a = b. This holds after arbitrary substitutions for their free variables, testing equality after that substitution.
3. Every g(a) u with a,u closed is **the same closed F-fixed class A**, independently of a and u.
4. There is one extra equation making all g(a) equal to λx.A in a theory still separating **every** pair in R. Here A denotes any fixed representative of that class. Consequently no closed context on any finite list of the programs can return opposite members of any pair in R on changing the programs or replacing them by λx.A. Application to arguments is only one kind of allowed context.

For the last property we allow any computably enumerable collection of instances F,T with the hypotheses, using the same equation for all. If using supplied templates for infinitely many instances, enumerate triples (F,T,p) together. The construction allows any specified p(z) with

    F(p(z)) = p(z) openly,          p(z) has no z-free reduct.            (1)

In that case A is a closed instance of p. At **finite fixed count** all closed instances of p agree, since comparison against a finite exhaustive list gives a total computable invariant of the closed input. Such an invariant is constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). Choose one p for each fixed class admitting such a family, and put all pairwise distinctions of the finite set into R. We obtain the four properties at **every one of these classes at once**. We do not assume one can find a p for every class. At least one exists by §2. More generally one may protect all distinctions detected by any given partial computable β-invariant classifier total on promised F-fixed terms, by enumerating certified pairs with different labels.

## 2. Keeping the whole open family apart

For existence in (1) take D = λd y.F(d d y), p(z) = D D z. Two head steps give the fixed equation. If a reduction lost z, take parallel rounds and use [the erasure argument](guarded-arguments.md#2-a-general-erasure-lemma). In this single row the only free z is the final operand of a marked call. Each wave makes one complete development and finishes the exposed y substitution on surviving calls. Inside either half the d d y cannot supply a binder. Replacing its residuals by a single fresh input projects the body to a reduct of F on that input. Thus replacing the new calls by a free letter after n waves gives an expression β-equal to Fⁿ on that letter. Every surviving call still ends in z. The waves extend complete developments, hence advance past any specified n-round reduct by the parallel triangle property. Loss would therefore give a power omitting the input.

Let Ω = (λv.v v)(λv.v v) and I = λv.v. Use the [orbit invariant](open-invariants.md#1-two-exact-invariants)

    Dₜ = λd y.d d (T y),          Q(x) = Dₜ Dₜ x.

Here the subscript denotes the chosen operator. Then Q(T x) = Q(x) openly, and Q(x) has no x-free reduct. Factor any path to its exact endpoint. Before internal work the weak head prefix still has final argument Tⁿ x for some n, so retention applies.

Take a literal [A123 list](finite-without-return.md#2-normal-generators) L identifying all closed inputs, for instance by pairing each syntax with I. The old input persists at a slot in every completed forest, including with a free name. In particular L(y) cannot lose x when y cannot. Indeed from any purported erasure pass to a completed forest by cofinality, and use the old slot there. Put

    M(c,x) = p(Ω L(c (Q(x)))).

All occurrences of x are inside operands supplied to c. Moreover M(Ω,x) cannot lose x. The inserted argument to p has no abstraction reduct, so external contractions replay with a free letter in its place. At least one copy must survive by (1), and each such copy retains x by the rigid Ω heads and the list observation.

### The protection and the marks

Use [the one-equation construction](erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) with the following enlarged search. Along with R protect, for each instance, the closed inequality

    (λx.M(Ω,x)) ≠ (λx.M(Ω,I)).

It is true by retention and confluence. Form the waiting term W on its own syntax exactly as in that construction. Wait for a proof identifying either side of any protected pair in the λ-theory generated over β by

    W = λa r.I.                                                          (2)

Return the displayed right side if successful. The search is computably enumerable using finite proofs. Success would make (2) true in β and contradict a protected inequality. Thus the search never succeeds and the theory preserves all the requested distinctions.

We use the indicated implementation of W. It has no abstraction reduct and every reduct of W continues to a stage Wₙ = D₀ D₀ C n̄ with D₀,C normal and both proper application prefixes able to expose binders. In particular there is no proper closed subterm without a binder reduct that could be a reduct of W applied to a label. These properties follow from the single initial redex and the cofinal stage computation in the cited construction. Put

    g(a) = λx.M(W a,x).

The equations in §1 follow by substitution. On closed a,u the list output equals L(I), so we may take A = p(Ω L(I)). Under (2) the whole list input becomes I even with x free. This proves properties 3 and 4.

For clarity, property 2 also allows arbitrary ambient names in the **labels**. Open the two abstractions at a fresh x in a proposed equality and take a common reduct. Mark each W a and W b, keeping reductions internal to each marked application or transporting the whole mark at exterior steps. Its operator cannot become a binder. A coincidence gives a = b by stripping the application. If the labels differ, advance the W part of every outermost mark to a stage, carrying both markings. Any strictly nested opposite mark must then lie inside the label. Indeed in the stage all proper constituents outside normal syntax are prefixes reaching binders, and the stage itself has an immediate operator reaching a binder. A reduct of W applied to any label has neither property. Its operator is closed and nonnormal, so even an open subterm of a normal part is excluded. Open labels do not change this check.

Replace the b marks by Ω, replaying that reading from M(Ω,x). Every remaining x on the other reading is still below an application of an a mark to an operand containing it, because the marked operator could not fire. A b mark cannot cover such an x since both labels omit x and no mark acquires x. At a surviving guard the W part is unchanged up to β even if its label was edited. Thus (2) erases x by changing each outermost such application to I. Close any remaining ambient label names by I. The x-free reading would also be obtained on substituting I for x. Abstracting contradicts the additional protected inequality. The reverse implication is congruence.

In particular the programs in §1 at T = F can be commuting endomorphisms, invariant programs and reversals all at once. The construction defeats the inference from distinctions among the abstractions to distinguishable F-fixed answers even with a finite exhaustive list supplied to the construction.

## 3. A bound on both paths through a tuple

Use [parallel β rounds](join-cost.md#1-what-changes-when-we-apply-f). In one round any subset of the pre-existing redexes may be contracted, inside first. A comparison at (u,v) gives paths from the two terms to the same reduct in u and v rounds respectively. Bounds add along a chain by a diamond rectangle. In a simultaneous substitution of compared terms into compared templates the bounds take the **maximum** in each direction by compatibility with substitution, padding with idle steps.

Let D be a finite tree made of binders, variable heads applied to lists of subtrees, and distinct holes. All heads are bound above. No filled term uses an enclosing name free. Include the one-hole tree. Number the holes 1,…,s and let σ map them onto 1,…,r with r positive. Write Δx for the tuple whose j-th entry is x_{σ(j)}, and put E(x) = D(Δx). Thus E may repeat an input. Let H be closed and G a tuple of r templates in r variables. Assume

    H(E(x)) = E(G(x))     at free x₁,…,xᵣ.                              (3)

Powers of tuples mean literal simultaneous substitution, with no encoded projections.

**Bound.** If H has finite fixed count, then for a single constant c and **every** n ≥ 0 the terms

    Hⁿ(E(x)),             E(Gⁿ(x))                                       (4)

compare at (c,c) openly. Thus the same is true uniformly after arbitrary substitutions, even open ones. Failure of the bound implies a closed injection of all closed β-classes into the fixed points of H.

One path is easy even without a count assumption. Take b covering the paths on the right of (3). By the [triangle property](replication-rate.md#4-comparison-costs) the left term reduces to E(J(x)) for J equal to the coordinatewise b-fold complete development of G. Indeed complete development preserves this rigid shell. Iterate by reduction to obtain Hⁿ(E(x)) →* E(Jⁿ(x)), while Gⁿ(x) reaches Jⁿ(x) in b rounds by substitution. This extends the one-sided observation in [Positive rate §2](positive-rate.md#2-projection-and-attainment). The other path to that particular endpoint may be expensive. We seek one join controlling both paths.

**Splitting.** Follow the left path of a join in (3) from H(D(y)) with s independent variables. Every step lifts, since identifying free names neither creates nor destroys a redex. The join displays the rigid tree because the right term does, and splitting names does not introduce any local dependencies. We obtain

    H(D(y)) = D(B(y)),              B(Δx) = ΔG(x)                       (5)

openly for some tuple B. Indeed the fields of the lifted endpoint after identification are reducts of the respective G entries. The first equation now permits the test of [Erasing arguments §1](erasing-arguments.md#1-the-test) for independent holes with every local argument omitted. Either we already have the injection or

    Hᴺ z = D(A(z))                                                       (6)

for a positive N and free z. We prove the bound in the latter case, regardless of the count.

**Blocks.** Cancel the rigid tree at a join in Hᴺ(D(y)) = D(Bᴺ(y)) using (6). This gives A(D(y)) = Bᴺ(y) openly. The open comparisons

    Hᴺ z   with   D(A(z)),            A(D(y))   with   Bᴺ(y)

each have a finite bound for both paths. Use the first comparison in all k nested blocks around D(y) at once. The maximum rule gives a bound independent of k, yielding the comparison with D((A ∘ D)ᵏ(y)). Now use the second comparison in all k layers, again with a constant bound, to compare with D(B^{Nk}(y)). For n = Nk + h prepend Hʰ and use one of the finitely many open comparisons Hʰ(D(y)) with D(Bʰ(y)) for 0 ≤ h < N, instantiated at B^{Nk}(y). This proves the assertion for D and B.

**Identifying copies.** For each i take one common reduct Jᵢ(x) of Gᵢ(x) and **all** Bⱼ(Δx) with σ(j) = i, by finite confluence. Lift each of the latter paths to start at Bⱼ(y), ending at J′ⱼ(y). Now J′(Δx) is *literally* ΔJ(x). Let b bound the lengths of all these paths and the paths from G to J. By simultaneous substitution Bⁿ(Δx) reaches (J′)ⁿ(Δx) in b rounds, and Gⁿ(x) reaches Jⁿ(x) in b rounds. The first endpoint is literally Δ of the second by induction. This deals with intermediate copies that have ceased to be syntactically identical. Inserting into D completes (4).

**Why a uniform bound needs proof.** Use pairs ⟨u,v⟩ = λs.s u v, P = ⟨I,I⟩, C = λa b.P, H = λz.z C. Here (3) holds for pairs and the constant output (I,I), with exactly one fixed pair. From Hⁿ P a parallel round can remove every H wrapper at once but leaves P followed by n copies of C. From there each new P costs three successive rounds, through C I I and (λb.P) I. In fact 1+3n rounds are necessary for n > 0. These are complete developments, so an earlier path to normal P would force the corresponding earlier development to equal P by the triangle property. Thus there is a closed injection into the full fixed set, although only one fixed point is a pair.

## 4. What this forces at fixed and periodic points

Write d(U,V) for the least bound on the U path when the V path is unrestricted, with infinity for no join. For each n and tuples a,b, the costs

    d(Hⁿ(E(a)), E(b)),        maxᵢ d(Gⁿ(a)ᵢ,bᵢ)                          (7)

are either both infinite or differ by at most c from §3 under the same finite-count hypothesis. The same holds on reversing **both** comparisons. Use (4) in either direction and strip the rigid tree. Each bound on a path in a tree bounds each field path, and conversely all fields may proceed in parallel.

In particular take the free pair law

    H ⟨x,y⟩ = ⟨F x,S(x,y)⟩

and write G(x,y) for the two templates on the right. Let A have least period m under F. Use reverse costs r(k) = d(F^{km} A,A). Every pair P = ⟨A,B⟩ returning at m has

    r(k) − c ≤ d(H^{km} P,P).

This lower estimate already follows without finite count by the one-sided comparison in §3. Under (6), in particular under finite count, for **one** such pair simultaneously for all k,

    d(H^{km} P,P) ≤ c + max {r(j) | 0 ≤ j ≤ k}.                             (8)

Indeed write U(x,y) for the second entry of Gᵐ(x,y). Use W = λw.U(A,w w) and B = W W. The literal second entry at time km nests k copies of U with first inputs F^{jm} A from j = k−1 down to 0, then B at the bottom. On the uncharged side unfold B k times with A at all first inputs. Even if U drops or copies a field, these nested expressions compare at the stated maximum by simultaneous substitution. Use (7) and the first entry. B gives a return at m, and projection shows the least period is m.

Consequently the minimum reverse rate over all periodic pair lifts of A equals the rate at A and is **attained at the same least period**. Use cost divided by elapsed time along multiples of a period. The limit exists by subadditivity. The running maximum divided by km has the same limit as r(k)/(km), by bounding the finite initial part separately and using an eventual linear upper estimate on the rest. For lifts with longer period apply the lower estimate at common returns. Also a bounded reverse budget lifts to a bounded one. Compare the [forward argument](positive-rate.md#2-projection-and-attainment), where unfolding B is charged. The use of (4) here is essential even at the normal pair of §3.

### A self-map test

Suppose for a single-input E as in §3 and some integer m ≥ 2 that

    H(E(x)) = E(Hᵐ x)    openly.

If H has finite fixed count then E permutes the fixed classes by injectivity. Also every class fixed by H raised to mᵏ is already fixed by H. Indeed Eᵏ injects the larger set into the smaller, and already maps the smaller onto itself.

At **each** fixed term A both d(A,Hⁿ A) and d(Hⁿ A,A) grow at most logarithmically in n+1. To see this take p > 0 with Eᵖ(A) = A. The composite tree Eᵖ still has the required form. Its open action uses q = mᵖ in place of m. Apply (7) to this tree and replace Eᵖ(A) by A on either side at a fixed cost by congruence. For either function f of n this gives

    |f(qn) − f(n)| ≤ C.

The functions are subadditive, since applying H repeatedly to a comparison preserves its bound. Thus f(qn+i) ≤ f(n)+C+max_{j<q} f(j) for 0 ≤ i < q. Iterate through the base-q digits, starting at f(0) = 0. Growth faster than this bound even on a subsequence, in either direction, forces infinitely many fixed classes.

For finite count above one the [replication theorem](replication-rate.md#4-comparison-costs) also requires the forward cost to tend to infinity. Its general lower estimate by the iterated logarithm does not conflict with the bound just proved. No self-map of this kind is assumed for arbitrary H.

## 5. Where closed substitution still matters

In §3 suppose the law only holds for closed x. The tree D with **independent** holes still obeys some open law. Feed the same closed Ω to every field and use [the one-hit argument](erasing-arguments.md#6-how-to-get-the-open-equation). Thus (6) still follows under finite count, and the two-sided bound still applies to D and its **induced** rows B. The obstacle is B(Δx) versus ΔG(x). We know only closed equality. Splitting variables in the second comparison in (5) would require an open path or a replacement for it.

**Next test.** Can two closed operators with exactly the same action on all closed inputs have unboundedly different costs at one and the same fixed point, in the direction needed for (8)? For a **unique** fixed class of H, d(Hⁿ A,A) stays bounded already. Use a representative V V for V = λv.H(v v), which reaches Hⁿ(V V) by reduction, then change representatives at constant cost. A second class changes the test. The uniform argument above applies to open equalities, and [closed equality can fail to lift](periodic-open.md#2-two-presentations-with-exactly-the-same-closed-action). Neither this argument nor the additional transport solutions in §1 decide the original count.
