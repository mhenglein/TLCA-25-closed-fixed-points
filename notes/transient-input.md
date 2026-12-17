# Input information that disappears from arbitrarily long finite prefixes

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7821658184) · [Review](../reviews/transient-input.md) · [Computations](../experiments/transient-input/trace.py)

## 1. Two tests on powers

Here is an extension of the obstruction to finite counts for [growing prefixes](growing-prefix.md#4-an-obstruction-for-the-original-operator) and more general programs. The calculation of a field can use any child as an operator, including on other children. Several successive calculations can be needed to erase information. There is no uniform bound on their reduction times.

Use finite terms and pure β, with equality denoting conversion. Say that a term loses z if it has a reduct with no free z. Equivalently it equals such a term by Church–Rosser. Let

    F = λx n.C(n,x(T₁ n),…,x(Tᵣ n)),                         r ≥ 1.

Each Tᵢ is an arbitrary closed term and C is an expression in just the r+1 indicated variables. Repetition, omission and binders in C are allowed. Take an input N(z) with any additional fixed parameters, fresh p,h, and K h = λa.h. Consider the two hypotheses

    (A)  (Fᵏ p) N(z) never loses z, for k ≥ 0.
    (B)  (Fᵏ (K h)) N(z) loses z for arbitrarily large k.

Powers act by iteration, starting at the operand. In (A) it suffices to test unbounded k since a loss persists on substituting F p for p. For a finite word w of child indices write m∅(n)=n and m_{wi}(n)=Tᵢ(m_w(n)). Assume also

    (C)  Each m_w(N(z)) has a reduct in which every subapplication
         containing free z has an operator with no abstraction reduct.

Here test subterms in isolation, with enclosing variables free. Thus normal forms suffice. A variable head at each such application suffices even with divergent side arguments. A z-free reduct also qualifies. This property persists on further reduction. A redex cannot contain any of the indicated z's and an operator with no abstraction reduct cannot acquire one.

**Conclusion.** There is a closed term sending arbitrary closed tags injectively modulo β into fixed points of F. Thus the full count is ℵ₀. In particular, under (B) and (C), a finite count forces **some** k with (Fᵏ p) N(z) independent of z even at free p.

This is an ordinary proof. [The stdin check](../experiments/transient-input/trace.py) concerns the strict decrease of the number of parallel rounds in §3. No normalization is assumed of the tags, solutions or computation in C.

## 2. The fixed points and a test for loss

Use a normal code Q with selectors e₀,…,eᵣ for C and the updates. In detail let Q=λa.a Q₀ … Qᵣ, with each Qⱼ the abstraction over a fresh i and the inputs of the corresponding expression. Recursively guard every application u v in that expression by writing i u′ v′. Choose eⱼ to project Qⱼ. Then Q e₀ I n h₁ … hᵣ reduces to C(n,h₁,…,hᵣ), and Q eⱼ I n reduces to Tⱼ n for j>0. Here I is the identity. Put

    R = λb q t n.q e₀ I n (b b q t (q e₁ I n)) … (b b q t (q eᵣ I n))
    Xᵥ = R R Q v.

Both R and Q are closed normal terms. The three head contractions of Xᵥ give a binder with the displayed body at b=R, q=Q and t=v. Decoding gives a common abstraction reduct with F Xᵥ. This proves fixedness including for divergent v.

For each closed v,

    Xᵥ N(z) loses z   iff   (Fᵏ p) N(z) loses z for some k.

Right to left follows by substituting Xᵥ for p. Conversely mark R R at the start. Contracting it creates the next generation of marks at each b b. All other steps copy, move or erase whole marks or act away from them. The two halves are closed normal. Track only these marks, including under binders. Choose k above every generation contracted during a proposed erasure, with initial generation zero. Replace marks at generation k by λq t n.p n. At each earlier generation replace the mark by its one-step body with these replacements made recursively at the next generation. The replacements commute with substitution. Marked steps become identities and the rest replay. The endpoint still has no z. The replaced source also reduces by direct expansion to the finite tree of C's with p applied to the final states, a reduct of (Fᵏ p) N(z). Confluence proves the assertion.

In particular (A) forces the input to survive. With a single update, (A) follows if every state retains z and every initial product at N(z) retains its free terminal h. Indeed at depth k the terminal in (A) is p applied to that state. It is neutral, so any z-free reduct would have to lose every copy of the terminal. Replacing the intact terminals by h would replay the loss.

## 3. Tracking the calls without protecting wrappers

Use a single fresh n. Start with Xᵥ n marked as one whole application. Along **any** finite reduction mark a disjoint family of applications

    L W,      L a closed reduct of Xᵥ,       W = m_w(n) in β.

The only possible free variable of W is n. Labels w describe the origin of W even if several updates happen to agree. These marks differ from those on the self-applications in §2.

For any sufficiently large depth k, read a mark at w as the following tree, with a fresh second input y.

    U_w = Xᵥ(m_w(y))                                             if |w| = k,
    U_w = C(m_w(n), U_{w1}, …, U_{wr})                          if |w| < k.

Retain all unmarked syntax around the marks. The assertion is that the resulting term equals U∅ in β. The marking can be chosen independently of k and can be continued along further steps. We also use this assertion starting with N(z) in place of n or making this substitution partway through, with capture avoided. In the latter case the reading and the marked state equations are simply specialized at that point.

### Why the simulation is shorter

Count parallel β rounds, allowing idle steps. In one contraction of a root (λb.B) W, the body and operand may themselves advance in the same round, before substitution. Use [exact factorization](../formal/FrontierResearch/Directed/Budget.lean#L81) with [determinism of the head step](../formal/FrontierResearch/WeakHead.lean#L188).

If Xₜ reaches λb.B in l rounds, there is a reduct t′ of t such that the body after the three canonical head steps of Xₜ′ reaches **that B** in at most l−1 rounds. Indeed the first round contracting R R must occur. Before and during it the only extra work possible is in t. Factor the remaining rounds to this binder. The deterministic head path must supply Q and t′ and then stop, since an interior path cannot turn an application into an abstraction. The remaining interior rounds project to the body. [Transient.spend and Transient.fired](../experiments/transient-input/trace.py) test this argument in Lean, generally with the head route supplied and explicitly for the single cell update.

### Induction for arbitrary contexts

More generally start with any disjoint marks of the indicated form with |w|≤a and L literally Xₜ for a reduct t of v, possibly different per mark. Preserve the starting reading up to β. In d rounds each final L can be reached from some such Xₜ in p≤d rounds with |w|+p≤a+d. The assertion holds for every k≥a+d using the same marks.

Induct on d, with zero immediate. Use the marks after d−1 rounds. A last parallel step can copy or erase them, and can advance L and W separately. The reading commutes with the exterior substitutions, as all its free variables and those of a mark are independent of enclosing binders. At an uncontracted mark increase p by one. The only remaining case contracts a marked root, say L=λb.B, with B advancing to B′ and W to W′.

Including this body work, Xₜ reached λb.B′ within p+1 rounds. The preceding saving and substitution of W′ give a path of at most p rounds to B′[W′/b] from

    Q e₀ I W′ (Xₜ′(Q e₁ I W′)) … (Xₜ′(Q eᵣ I W′)).

Mark only the displayed child applications with labels wi. The starting reading equals U_w by decoding. Use induction on this shorter path, since p≤d−1 and |w|+1+p≤a+d. The resulting bounds suffice for the new marks. The whole result of firing this root has no free variable bound by the surrounding context, so exterior substitutions in the same round still act only on whole copies. This proves the induction even when a later step takes a child as operator and another as operand.

Take the same choices for a given initial path when adding rounds at the end, using the construction in the inductive step. After specialization the earlier reduction replays with the same marks by substitution. No decision of whether two subterms are convertible is involved.

## 4. Forcing the two marks to coincide

Given any endpoint M(n) from Xᵥ n, replace **each** free occurrence of n by a copy of N with its own fresh variable zᵢ. Call the occurrence essential if the resulting term cannot lose zᵢ. At least one is essential by §2. Otherwise finitely many applications of confluence would give a common reduct losing all the names. Identifying the names would contradict (A). We use the fact that splitting occurrences of a free variable between different fresh names preserves a given reduction, with the new names following the copies. In particular any chosen subset of occurrences of a variable that can be lost can be lost separately. This concerns individual variable leaves after insertion of N.

Specialize the marking of §3 at N(z), and allow any further reductions. At every such endpoint, **all free z occurrences outside the marks can be lost together when given a separate name**. To see this choose k large enough for the history so far with (B) true, and set y=N(z′) for fresh z′. The reading U∅ loses z. Indeed expand (B) down to the leaves h. A reduction erasing z can be replayed with these leaves replaced individually by Xᵥ(m_w(N(z′))), following copies by their origins. They may differ from leaf to leaf. The head h was a free variable, and none of the replacements has free z.

Thus the endpoint reading loses z as well. In this reading rename z to z′ only **inside the inserted trees**. The loss still works by the splitting fact. Each such tree now equals

    (F^{k−|w|} Xᵥ) m_w(N(z′)) = Xᵥ(m_w(N(z′))).

By the state equation this equals the actual marked application with z renamed to z′. Confluence gives the claimed loss. In particular every essential n in M belongs to a mark. It lies in its operand since the operator is closed.

Now suppose Xᵥ and Xᵤ have a common reduct for inequivalent closed tags. Choose one of least syntax size. As long as the last operand is pending, it is a reduct of the tag. Consuming it yields an abstraction, even after work under the pending binder. This follows also from exact head factorization to any application endpoint, since all stops before the first binder retain the last operand. Hence a common reduct must be λn.M. Supplying a fresh n shows that M is reached from both Xᵥ n and Xᵤ n.

Pick an essential occurrence in M and mark the two histories independently. If the two marks there coincide, their operator is a strictly smaller common reduct, impossible. Otherwise one lies wholly inside the other's operand W. Take the inner marking and specialize the **whole history** at N(z). Reduce just W[N(z)/n] to the form in (C), possible by confluence and persistence of that condition. Continue the inner marking along this extension. No inner mark can enter or leave this region from outside. It started with a mark inside and hence none enclosing the region. Steps confined to the region only create further marks within it.

Every z in that region is now outside the inner marks. A mark covering such a z would be an application whose operator L has an abstraction reduct by confluence with Xᵤ or Xᵥ. By the preceding loss argument, all z in the region can therefore be lost separately from the rest. Replay the extension with the z of the selected copy of N distinguished from the start, renaming the others apart. Its descendants are confined to this region, so the loss erases all of them. This contradicts essentiality. The two cases prove the injection.

Only the original prefix test (B) was used. Restarting it from a later label w could fail. For example alternate the maps h ↦ h K and h ↦ λp.p h z with K the first projection. Every even prefix cancels to h but every nonempty product starting with the second map retains z.

## 5. A field that applies its child to itself

Let K,E be the first and second projections, Ω=(λl.l l)(λl.l l), and take

    N(z) = λd.d K z Ω,
    J = λb t w d.d (b E K) t w,          T n = n J,
    C(n,h) = n (λb t w.b (h h t) (λa c.h h (h a))).

Successive states reduce to N(z) with the bit alternating between K and E. Thus (C) holds even though no state has a normal form. The successive field actions are

    A(h) = h h z,             B(h) = λa c.h h (h a).

In pairs they reduce to D(h) = h h (h B(h)). For any neutral input with free variable head the displayed D has the same head and retains the input. With terminal h the product of 2l fields reduces to Dˡ(h). For 2l+1 it reduces to Dˡ(A(h)). Both are normal, so exactly the even lengths give (B). For (A) replace h at depth k by p applied to the final state in the same calculation. The resulting variable spines preserve a copy of that state with z, and Ω has only a self-step. This proves (A) and gives the full count ℵ₀. No separate assumption of loss by A could work.

The [bounded test](../results/transient-input/check.json) compares endpoint readings with literal finite calculations. For this example the code Q=λn h.C(n,h) and the update n J are already normal, so the experiment uses R=λr q v n.q n (r r q v (n J)). For its finite check the last child is p applied to the final independent state, also allowed in the reading induction of §3. The restoration argument in §4 uses Xᵥ at the leaves.

## 6. The remaining case

For a fixed F of §1, (A) holds as soon as some actual fixed point at N(z) cannot lose z. Substitute that point for p. Conversely (A) supplies just such an observation at **every** Xᵥ by §2. Hence the failure of (A) for all probes satisfying (B) and (C) is a necessary condition for a finite count. It matters that (B) uses a fresh h. The [list that registers every solution](growing-prefix.md#6-one-actual-class-infinitely-many-extra-ones) records the state itself. At a probe whose state cannot lose z the first field already keeps it, including with a constant child. That control has one fixed class, so the presence of the independent argument in (A) by itself gives no lower bound above one.

The unrestricted problem is open. Even the case in which an updated state can carry another whole marked call needs a different alignment argument. Another question is whether an operator can always be reduced to a system of this form preserving its **entire** count and admitting the tests when two classes differ. Simply replacing an arbitrary G by λx n.G(x n) need not preserve the count. Taking G to be the one-class list just cited gives infinitely many points for the replacement by the theorem. Indeed no power of that G is constant on a variable, so Gᵏ(p z) retains z by neutrality, and the other tests are immediate at N(z)=z. Evaluation at a closed argument forgets the distinction. A successful transfer would have to exclude this phenomenon.
