# When the input itself can contain another fixed point

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7822307493) · [Review](../reviews/nested-state.md) · [Reproduction](../experiments/nested-state/trace.py)

Use pure β on finite terms throughout. A term loses a free variable when it has a reduct omitting it. This is invariant under conversion by confluence.

* The two power tests in [Transient input](transient-input.md#1-two-tests-on-powers) allow a real collision of the proposed fixed points. This persists with the prescribed compiler. The example has infinitely many fixed classes by another argument.
* If the information used by a field evolves on its own, we can force infinitude even for updates generating arbitrary terms. The proof uses a separate copy of the input.
* A version for a variable applied to a fixed list of arguments tests whether **one open power** must factor through that application. It does not require finding an input at which information is lost.

These are ordinary arguments. The [original question](../research/problem.md) remains open.

## 1. Two normal tags giving one closed fixed point

Let K,E be the first and second projections and I the identity. Take the distinct normal tags t=I, u=K. The following expressions are defined in order, with B(d) a literal template.

    R = λr q v n.q K I n (r r q v (q E I n))
    B(d) = λs i.i d d s i
    D = λd s i.s (λn h.i R R B(d) t h)
                  (λn.i R R B(d) u (i d d E i (i d d E i n)))
    Q = B(D),            T = D D E I
    Xᵥ = R R Q v,        L = Xₜ,           F = λx n.L(x(T n)).

The halves R,D and the decoder Q are closed and normal. In particular Q K I n h reduces to L h and Q E I n to T n. Direct reduction gives

    Xᵥ n →* L(Xᵥ(T n)),          T n →* Xᵤ(T(T n)).                  (1)

Each Xᵥ reaches the abstraction over its displayed right side, giving fixedness on closed tags. But Xᵤ(T n) = L(Xᵤ(T(T n))) = L(T n) = Xₜ(T n). In fact Xₜ and Xᵤ have the same reduct

    λn.L(L(Xᵤ(T(T n)))).

No η-rule was used. This is a collision for the driver of [§2 there](transient-input.md#2-the-fixed-points-and-a-test-for-loss) with a normal decoder. We check the precise syntax of the proposed compiler below.

### Why neither power test detects the collision

At N(z)=z and fresh p,h, the two tests amount to

    (A)  (Fᵏ p) z never loses z,
    (B)  (Fᵏ (K h)) z loses z for arbitrarily large k.

The second term reduces to Lᵏ h for every k. The first reduces to Lᵏ(p(Tᵏ z)), a word in the applications of L,Xᵤ,T,p to z.

Every reduct of any such word can be continued to a word. In a word the only redexes are one R R or D D at each letter other than p. A parallel round contracts any subset. Finish the selected applications by (1) from the inside out. Each completion takes a word as operand and replaces the selected letter by another string of letters. Now induct on the number of parallel rounds in the given path. After the first round, project the remaining path across this completion by [the rectangle lemma](../formal/FrontierResearch/Directed/Budget.lean#L45). From the completed word the path to that join still has one fewer round, so induction finishes. This argument also allows an empty word or idle round. [Nested.cofinal](../experiments/nested-state/trace.py) checks the induction given the per-letter hypotheses.

No word omits z. This proves (A). In particular the state T z itself cannot have a reduct meeting (C) of the earlier test. One can also see this from the same completion. A nonempty word in T,L,Xᵤ completes to a nonempty such word. Each of these operators reaches an abstraction. The property required in (C) would persist to the completed word.

### Using the precise compiler

Here is an existence argument for literal guarded tuples. We separate it from the explicit program above. Let Zₑ be a closed normal term such that if program e prints the syntax of a closed normal term q, then Zₑ I reduces to q. One may run e, interpret the resulting syntax and guard every application in this program by the binder of Zₑ. On a successful output the interpreter gives conversion to q, enough by normality. See the [interpreter construction](../formal/FrontierResearch/Generator.lean#L68).

Replace both B(d) in D by i Zₑ I to obtain Dₑ, still normal. Take the exact tuple compiler of [Transient input](transient-input.md#2-the-fixed-points-and-a-test-for-loss) applied to

    C(n,h) = Dₑ Dₑ K I n h,            T = Dₑ Dₑ E I.

Call its result Qₑ. This is effective syntax from e without running e. By the program recursion theorem choose e printing that very Qₑ. Now each i Zₑ I after supplying I reduces to the literal Qₑ. With Q=Qₑ, the two decoded expressions reduce to L h and T n as before, and the paths in (1) still begin with their prescribed self-applications. The only redexes in a word at the start are unchanged in kind. The same proof gives the merger and both power tests. This construction depends on the fixed compiler and supplies no enumeration of the full fixed set.

## 2. A projection that suffices for the count

Return to F x = λn.C(n,x(T₁ n),…,x(Tᵣ n)) for finitely many arbitrary closed updates. Use **direct substitution** for the displayed left side under the binder. Assume for some N(z) with any extra fixed parameters that (Fᵏ p) N(z) never loses z at fresh p. Suppose there are closed U,Vᵢ and a body D satisfying, openly,

    U(Tᵢ n) = Vᵢ(U n),           C(n,h₁,…,hᵣ) = D(U n,h₁,…,hᵣ).

If U(N(z)) loses z then there is a closed injection of all closed β-classes into the fixed classes of F. There is no restriction on nesting inside Tᵢ n. This treats cases of both power tests since at a constant terminal each finite tree is a function of U n.

Write

    Pₜ(n) = λk.t(k n),             Mᵢ(w) = λk.w(λb.k(Tᵢ b)),
    Eₜ(X) = λn.X(U n)(Pₜ(n)),
    H X = λa w.D(a, X(V₁ a)(M₁(w)), …, X(Vᵣ a)(Mᵣ(w))).

Since Mᵢ(Pₜ(n)) = Pₜ(Tᵢ n), we have F(Eₜ(X)) = Eₜ(H X) at free X and t. Use

    A = λr g.g(r r g),             Z = A A H.

Then every Eₜ(Z) is fixed. At t=K I, its application to N loses z. At t=I the application **cannot** lose z. Indeed truncate the marked A A as in [the earlier argument](transient-input.md#2-the-fixed-points-and-a-test-for-loss), replacing sufficiently late generations by λg a w.w p. A loss would carry over to E_I(Hᵏ(λa w.w p)) N for some positive k. This equals

    (Fᵏ(λn.p n)) N = (Fᵏ p) N,

since the first application of F uses the argument only in calls. This contradicts the hypothesis.

The two different values in a closed family already force the count ℵ₀ by [finite range](../formal/FrontierResearch/Flexible.lean#L145). For the injection reduce U N to its z-free reduct with t free. All remaining z are inside an operand of t. The [guarding lemma](erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) gives a closed W for which substituting W v for t separates the abstractions over z and any extra parameters. This separates E_{W v}(Z) themselves by congruence.

In §1 use U constant and D(a,h)=L h. This gives the actual count ℵ₀ including for the precise compiler. The unary state-independent count was already covered by [Open transport](open-transport.md#1-a-lifting-test-and-its-limitation). In particular our collision disproves the specific injectivity claim without (C), leaving the possibility of a different injection under (A),(B) alone.

**A weakening.** It suffices that for independent fresh aᵢ there is an open equality

    C(n, a₁(U(T₁ n)), …, aᵣ(U(Tᵣ n))) = G(a₁,…,aᵣ)(U n).

Take H X = λb w.G(λa.X a (M₁(w)), …, λa.X a (Mᵣ(w))) b. The intertwining equation follows by substituting these abstractions at w=Pₜ(n). The rest of the proof needs no change. The single use of the projection hypothesis on N can also be deferred to all states at one finite depth if the prefix with free leaf variables loses z there. Expand Eₜ(Z) N to this depth by fixedness with t free. Replay the loss outside the leaves and then reduce the visible arguments at the surviving leaves. All remaining z are again under t.

## 3. A power test for an applied argument

Here we can do without a probe N. Let F be **any** closed operator. Choose a normal template u[n] with head n and no other free variable. Its operands may mention n again. Use direct capture-avoiding substitution for u[W]. Put

    J(a) = λn.a(u[n]).

Call a term long if it reaches an abstraction. Suppose for free a we have

    F(J(a)) = J(G(a)),                                                (2)

where the right side uses only a free. Take G(a) long by replacing the coefficient by λb.G(a) b if needed. This preserves (2) after the indicated application. The following test concerns raw inputs.

* If Fᵐ p = J(B(p)) at free p for some positive m, J identifies all complete backward histories of the adjusted long G with those of F. This preserves the entire fixed count and all periods.
* If no such m exists, a closed term injects the closed β-quotient into the fixed classes of F.

A complete history has index set the nonnegative integers and F Xᵢ₊₁=Xᵢ. In the first case every Xᵢ is in the image by the power equation. The representation by a long coefficient is unique. Indeed if u[n] has d operands put n=λx₁…x_d.b for fresh b to recover the application of the coefficient to b. Abstracting recovers the coefficient itself by longness. Now use (2) at each entry in both directions. Closed coefficients are obtained on closed histories. This also explains the choice of G.

For the second assertion we extend the [omission proof](erasing-arguments.md#3-simultaneous-equations-with-arguments). An applied argument such as n K is a single expression here. There is no requirement that F acts on independent children.

### Passing the original input through a separate argument

Define Eₜ(X)=λn.X(u[n])(Pₜ(n)). We construct an operation Hₜ satisfying

    F(Eₜ(X)) = Eₜ(Hₜ X)                                              (3)

openly in X and t. In F(J(a)) replace the subexpression a(u[b]) under J's binder b by a new constructor R(u[b],b). In general R(V,W) has two fields with left reading a V and right reading X V (Pₜ(W)), reading the fields recursively. All names are fresh as needed. Under substitution update **both** fields.

Follow a left path to a join in (2). Every step lifts. A redex within the visible part of a constructor is internal to its first field, since a is free. Steps elsewhere commute with both readings by substitution, keeping the second field even though the left path cannot inspect it. The first field still reads on the right as u applied by substitution to the right reading of the second, up to β. No literal synchronization is needed. The right reading thus advances from F(Eₜ(X)). At the endpoint there is an outer λn, since a constructor has left reading an application and cannot supply this binder. In the body all visible n sites are in disjoint literal copies of u[n], by the right side of (2). This follows because u[n] is normal with variable head. No constructor crosses such a copy. Its free head a cannot occur inside the copy, and a copy inside the left reading of a constructor must be entirely within the first field.

Abstract over b,w in place of the visible template and the additional argument. In ordinary syntax translate recursively, replacing these visible copies of u[n] by b. Translate R(V,W) to

    X V* (λk.w(λn.k W′)),

where V* is translated recursively but W′ is simply the ordinary **right reading** of W. The inner binder n captures precisely the dependence of W′ on the outer input, with all other scopes preserved. No visible replacement is needed in W′. The resulting abstraction over b,w defines Hₜ X. Supplying u[n] and Pₜ(n) makes the last argument reduce to Pₜ(W′), so the right reading proves (3).

Take Zₜ=A A Hₜ with A as in §2. This supplies closed fixed points Eₜ(Zₜ) for closed t. By [forcing a display](erasing-arguments.md#4-forcing-a-display), applied to just one binder, either the desired injection already exists or Fʲ p is long at free p for some positive j.

### Can the template already cover the generic answer?

Write M(t,n) = Zₜ (u[n]) (Pₜ(n)). Say an expression in n factors if it equals D(u[n]) for some D independent of n. This is equivalent to reaching a term where all n sites are in literal copies of u[n]. One implication follows from neutrality and normality at a join, the other by abstracting the disjoint copies.

Suppose M(I,n) factors. Truncate A A in a path to such a presentation as in §2, with terminal λg a w.w p at fresh p. No surviving marked self-application can meet one of the copies of u[n]. It is closed and has a redex. Hence the same presentation property holds for the truncated endpoint. Abstract n and apply (3) to see that

    Fᵏ(λn.p n) belongs to the image of J

openly for sufficiently large k. Substitute Fʲ q for p. Since Fʲ q is long, this gives the required raw power at k+j. The step would be invalid for arbitrary p without the visible binder.

### Separation when factorization fails

Suppose M(I,n) does not factor. For the count alone E_{K I}(Z_{K I}) factors and E_I(Z_I) does not, so the same finite range argument as in §2 suffices. We prove the stronger injection. Put Ω=(λl.l l)(λl.l l). Then M(Ω,n) does not factor either. In a purported reduction to a covered term, restore I for the original Ω marks, skipping their self-steps. They could neither supply a binder nor meet any final copy of u[n].

Use the [one-equation waiting construction](erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) with the following protected assertion. In the least λ-theory extending β by

    W = λv r.I,

M(Ω,n) still does not equal D(u[n]) for any closed D. Indeed search for any such finite proof and return λv r.I on success. Success would make the additional equation true in β, contradicting nonfactorization. The cited normal stage implementation gives W with no abstraction reduct and cofinal stages with no proper closed subterm lacking an abstraction reduct. The stage itself has an immediate operator reaching a binder.

Use t=W v and t=W w for inequivalent closed tags v,w. If the corresponding Eₜ(Zₜ) coincide, compare the bodies at free n and mark all W v and W w from the respective substitutions. These closed marks cannot act as abstractions. Coincidence would identify the tags by their last arguments. As in the cited proof, advance the W parts of all outermost marks to stages. A nested opposite mark must be inside the label. Indeed it cannot fit inside the W part by the stage properties, even as the entire stage since its own immediate operator has no abstraction reduct.

Replace the w marks by Ω, giving a reduct of M(Ω,n) by replay. In the v reading, each n was either inside a literal u[n] or in the operand of a v mark. These alternatives persist. The first copies cannot overlap w marks by normality and the presence of n. A guarding application cannot itself contract. It can be copied or erased with its operand. Wherever it survives around n, it cannot be contained in a closed w mark. Its operator still has the W part up to reduction, even if its label has changed. Thus in the auxiliary theory replace the outermost surviving guarded applications containing n by I. This retains the other copies of u[n] intact wherever they are still needed, since a guarding application contains a redex somewhere in its operator. The resulting expression has n only inside u[n]. This contradicts the protected assertion. It proves the closed injection and finishes the test.

## 4. What the test can and cannot remove

One fixed point J(M) with M a closed zero (no abstraction reduct) suffices for (2). More generally suppose F(J(M)) is in the image of J. Follow the join to a presentation where all the input sites are covered. Mark just the coefficient M on the left. It cannot supply an abstraction, its residuals have no closed normal form, and no residual can contain the local input free. Replace the surviving residuals by a fresh a, skipping internal steps in the replay. This keeps the outer binder and all copies of u[n]. Abstract those copies in the resulting body to get (2).

For example let u[n]=n K and

    F x = λn.(n K)(x (λs.s (n K) (n E))).

At x=J(a) this gives (2) with G(a)=λb.b(a b). On a free input p no positive power factors. Write m=λs.s (n K) (n E). Updating again gives m, since m K and m E reduce to n K and n E. The normal form after applying the k-th power to n is k nested applications of n K to p m. The occurrence at n E has no covering n K. Thus there is a closed injection into the actual fixed classes. In particular the test can fail even though the visible argument after the update agrees with the old one.

Normality matters to the proof. For u[n]=n Ω take H(t,n)=t(n t). Then H(I,n)=n I cannot factor, since each copy of n Ω in a presentation persists intact until erased as a whole. Yet H(Ω,n)=Ω(n Ω) factors. Replacing Ω can change part of the proposed template. This refutes the intermediate inference with that replacement, leaving the more general statement undecided.

**Resumption.** The merger in §1 rules out proving the stronger count by separating this particular pair of drivers with only (A),(B). Freeze that comparison. Section 3 needs an open preservation equation. The next question is how much dependence on the input can be removed from a fixed point whose coefficient can itself expose a binder or whose applied arguments diverge. In particular the self-referential list fields can record every part of a state, so the extra argument of §2 still needs a projection that loses something. No transfer from a finite calculation on a list of names to all closed solutions is assumed.
