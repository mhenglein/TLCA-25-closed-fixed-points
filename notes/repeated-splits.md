# One repeated comparison can pay for arbitrarily late prints

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7792833581) · [Stream test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7793116090) · [Review and checks](../reviews/repeated-splits.md)

In [Serial projection](serial-projection.md) the repeated comparison advanced a single already decoded print indefinitely, with bounded saving in the directed comparison that mattered. Here there is one closed operator, one fixedness proof and one stored key B. Repeating the proof saves an **unbounded** amount on comparisons with actual first fields of fixed points. Work **after** the birth of fresh prints alone gives unbounded savings. Their second fields can be matched too.

We change the first list to carry a stream. Its k-th print starts by reading cell k+1, counting cells from zero. Reading early gives the literal k+1 successive identity contractions of the old guard. The unthreaded version in Serial projection has no such stream. The second list uses the same print on both sides at each level. This lets us prove that different addresses require different comparisons, even though **all** the targets have the same first field up to β. We give the full count in this control, countably infinite. It supplies neither separation nor a merger for [the two-list candidate](paired-readings.md#3-applying-the-test-to-the-two-lists), whose full count is one or two. [TLCA 25](../research/problem.md) remains open.

These are ordinary proofs on finite untyped terms modulo pure β. Write →* for forward reduction, equality for conversion unless literal terms are specified, and

    ⟨u,v⟩ = λp.p u v,       I = λx.x,       K = λx y.x,       E = λx y.y,
    L = λp.p E,             ω = λx.x x,     Ω = ω ω.

A parallel round costs one if any contracted redex has abstraction and operand that can be made simultaneously β-equal to I by a closing substitution for their free names, and costs zero otherwise. Use d(M,N) for least total cost from M to a common reduct with N, with no restriction on the N arm. The price is on these **spellings**. We use [projection and triangle](stored-keys.md#1-the-price-and-a-serial-test). In particular a projected round costs no more. Simultaneous specialization on a residual pulls back through substitution and reduction. Advancing M can only decrease d(M,N).

## 1. Two lists with literal programs

Let Nₖ be Church k+1. Use the following successor and the [stream of identity steps](serial-projection.md#3-a-register-with-forced-charges).

    s(t) = λh x.t (λu b.h (u K)) (λb.h x) K,
    T = λz.I,        σ(t) = λz.t z I,        Λ = λd t.⟨t,d d σ(t)⟩,
    d₀ = Λ Λ T,      dᵢ₊₁ = ⟨T,dᵢ⟩.

The successor is normal at a variable. At Nₖ it normalizes to Nₖ₊₁ for free. With M = λu b.h (u K) and Z = λb.h x the body gives M^(k+1) Z applied to K. The first numeral has two binders and the next operator λz.M^(k+1) z reduces to two binders even with h specialized. Every M has two binders and all the b steps can use operand K. This avoids a possible charge at the second step of the usual Church successor under a binder. One turn d₀ →* d₁ opens the pair, contracts T z inside σ(T), then contracts I I there. Only that last step costs one. Turning the remaining d₀ advances dᵢ to dᵢ₊₁.

All generator definitions use the two blocks of [A123](finite-without-return.md#2-normal-generators) with extra arguments. To make clear that the programs have finite closed syntax we give the templates. In each display, application of a vector means successive application of its entries. All binders are fresh. The letter a is passed explicitly and stays free during a field comparison. Payloads have the wrapper a x.

### First list G

Use a vector b = h,k,f,g,y of five variables. Think of h,k as the first list's own generators, f,g as the other list's generators and y as the fixed-point program. Define

    C = λu p.p y I y u h k Λ ω f g,
    V(t,w) = t L w K I C t K,                  O(t) = t (λe.ω) ω ω,
    H(t,w,a,m,v) = h b t w a m v,              Z(t,w,a) = k b t w a.

For the generator h₀ abstract b,t,w,a,m,v over the first right side below. For k₀ abstract b,t,w,a over the second. The left sides show where the right sides are installed.

    H(t,w,a,m,v) ↦ H(t,w,a,a V(t,w),
                        H(s(t),w,a,m,Z(s(t),w,a)) v)
    Z(t,w,a)     ↦ H(s(t),w,a,a O(t),Z(s(t),w,a)) Z(t,w,a).

Thus in a wrapper a V(t,w) the whole V expression is the sole operand. Both templates are normal when expanded. The first block takes ten head steps, the second eight. For this vector put

    G(b,w,x) = λa.H(N₀,w,a,a x,Z(N₀,w,a)).

Every back O(Nₖ) reduces to Ω. The bare parameter w is passed to every new generator and to each front program.

### Second list J

Now b′ = f,g,y. Set

    V′(t) = y y t h₀ k₀ Λ ω f g,
    H′(t,c,a,m,v) = f b′ t c a m v,             Z′(t,c,a) = g b′ t c a,
    J(b′,c,x) = λa.H′(N₀,c,a,a x,Z′(N₀,c,a)),
    D(t,c) = ⟨c,J(b′,c,V′(t))⟩.

Use the two preceding block definitions with primes on H and Z, b′ in place of b and c in place of w. **Both** V(t,w) and O(t) are replaced by D(t,c). This defines f₀,g₀ with eight and six head steps. D is expanded using H′,Z′ on variables. All its displayed arguments are normal when those variables are free, including the already closed h₀,k₀. At installation the inner J starts again at level zero.

### Simultaneous installation

Use one more normal abstraction. With b = h,k,f,g,y and b′ = f,g,y still variable put

    r = y y t h k l u f g,         c = G(b,l l T,u u),
    Y = λy t h k l u f g.⟨G(b,l l T,r), J(b′,c,r)⟩.

Here l and u stand for Λ and ω. The expanded term is normal. For all subsequent notation take b = h₀,k₀,f₀,g₀,Y and b′ = f₀,g₀,Y. Write G_w[x], J_c[x] for these installations and use D(t,c) with this b′. Set

    B = G_{d₀}[Ω],       F x = ⟨G_{d₀}[x],J_B[x]⟩,
    P(t) = Y Y t h₀ k₀ Λ ω f₀ g₀,             Pₖ = P(Nₖ),       Aₖ = G_{d₀}[Pₖ].

F denotes the abstraction with this literal body. Each P(t) opens in eight head steps to the literal pair for F at P(t). In a front at Nₖ, L iterates second projection k+1 times and K reads the first field of the resulting cell. On d₀ this gives T up to β. After T I and I C the term C Nₖ K reduces to Pₖ. Hence the first list links Pₖ to Ω, so Aₖ = B by the [link calculation](finite-without-return.md#2-normal-generators). The same parameter is used in both expansions in that calculation. In particular

    D(Nₖ,B) = Pₖ.

All occurrences of Pₖ on the right of a printed D before unfolding are literal. The syntax of no generator requires its own text as a proper part.

## 2. Distinctness when either list can change positions

For the second list the two prints agree at level k. The kernel calculation makes J_B injective. This alone would not prove Pᵢ ≠ Pⱼ. We instead read the indices along all second fields of a finite reduct.

A leaf is a literal Pₖ. A larger tree is a pair with arbitrary closed first field and a finished J forest under its second binder, with a smaller tree at each payload. The forest starts at zero, has normalized indices, and uses the literal normal program parameters f₀,g₀,Y with independent reducts of B as key parameters. The height is finite. In a forest at level k read its own payload first and sum over all children, **subtracting one copy of eₖ per child at this node**. Here eₖ is the k-th basis vector of the free abelian group on the naturals. Read a pair by that forest and read a leaf Pₖ by eₖ.

These trees are cofinal from Pₖ. At each old leaf full development contracts just Y Y. Finish the other seven steps to the pair with J_B[Pₖ]. At an old pair develop the first field and advance the old nodes of its second field one complete block each, developing the old key parameters as well. Normalize new indices. Each newly printed D already gives a pair with a single P leaf at the original position of its second field. Develop old payloads by this same rule. This wave extends full development since the only other old redexes in a finished forest are the first generator redexes. Use [parallel triangle](finite-without-return.md#cofinal-finite-forests).

**Reading lemma.** Whenever t = Nₖ modulo β and c is a closed reduct of B, every such tree reached by forward reduction from P(t) or D(t,c) reads eₖ.

Induct on the tree. A D cannot reach a leaf. In reaching a leaf from P(t) one must keep the initial eight arguments since any positive weak-head prefix has fewer and then reaches a binder. The restricted suffix preserves the spine. Compare the tag at its original place. For a pair target, exact weak-head factorization first takes all eight steps from P(t), or starts at the pair for D. The second field therefore reduces from the initial J on P(t), with parameter B or c.

In this comparison a finished forest is obtained by front and back expansions with reductions of the payloads. To recall the argument, allow source indices convertible to the designated numerals and independent reducts of the keys. A stage has an infinite head computation with eight down to one arguments per block. At a finished stage target the head prefix stops at a block boundary. The restricted suffix reduces its wrapper and tail separately. A tail application has a stage as operator with no abstraction reduct, so reduces separately and cannot reach a terminal generator stop whose immediate operator can reach a binder. From a terminal reaching such an application the first six steps must occur first by the same operator test. A terminal against a terminal contributes no children. Induct on the finished target as in [A123](finite-without-return.md#reading-a-finished-forest). The extra parameters persist in their argument positions, and only the key is reducible among the program and key arguments. A print from level j starts as D(t′,c′) with t′ = Nⱼ and c′ a reduct of B.

Consequently the original payload reads eₖ by induction and every print from level j reads eⱼ by induction. Each expansion at j adds exactly one such print and exactly one child there. This cancels even when old payloads move. The reading is eₖ as claimed. Continuing a join to a tree proves that all Pₖ are distinct.

In fact P injects **all** closed β-classes. Allow a leaf P(t) with any closed tag, give it the basis vector of the β-class of t, and subtract the basis vector of the class of Nⱼ per child at level j. In a leaf wave Δ also develops the tag. The new old input carries exactly that developed tag, which has the same class. In the reading lemma the old slot contributes the class of the original tag while every new contribution still cancels. At a leaf comparison the original tag reduces to the target tag. This proves injectivity even for divergent labels containing further calls. In particular the count is exactly countably infinite by countability of finite syntax, with no restriction to terminating solutions.

## 3. The exact price of changing the key

For all i,k ≥ 0 we claim

    d(G_{dᵢ}[Ω],Aₖ) = max(0,k+1−i).                                      (1)

In particular B is the case i = 0. The price stays the same if we start with **any** finite exterior expansion of this first field, using normalized indices, unchanged parameters and raw prints. For the upper bound with arbitrary expansion this follows by projection from the initial field.

**Upper bound.** Turn the stream until at least k+1 turns in total have been made. At the two initial copies do corresponding steps in parallel. This costs the right side of (1). The Aₖ arm can advance to the same parameter. Move the two old inputs down to level k by identical front expansions. Expand the front at k on the first side and the back there on the second side. This leaves the old Ω against the back which reduces to Ω, and the new front against Pₖ. All these exterior expansions cost zero. Until the last argument a stage or terminal operator has a reduct with at least two binders. At the last argument its body has no weak-head normal form under any closing substitution by the infinite stage computation. Hence that operator cannot be made I. Index normalization was checked in §1.

In the new front the numeral steps apply L repeatedly and use K at the cell. They are free. For the second numeral step the operator λz.L^(k+1) z reduces to a form with bound head z and positive arity. L and both projections differ from I, and when E has taken the first field its identity step takes a whole pair as operand. At the selected cell open the stream once if necessary. Its first field is T. The partial K with first field T ignores its argument. The steps at T I, I C and C Nₖ K through to Pₖ are free, since C and its one-argument result are normal and distinct from I and the intermediate K Y is a constant. No work inside Pₖ is needed.

**Lower bound.** The old input of Aₖ must meet a front, and it must be one at level k. Here are details to account for partial blocks and work in a register before its duplication.

Starting with a paid path out of the first field, project over enough exterior waves of that field, completing every old block per wave and normalizing indices but doing nothing inside parameters or payloads. After as many waves as individual contractions, the entire projected work is inside parameters and payloads. Indeed after j waves the first j residual groups are internal. In the next wave they are simply copied or transported, each inside an old closed parameter or payload, or inside a copy supplied to a new print. The next group is a development of old redexes. The exterior redexes in the finished source are exactly the ones developed by the wave, so their residuals disappear. The remaining internal redexes have the same transport property. This is the [exterior completion argument](serial-projection.md#2-counting-only-transmissions-of-both-marks) with a closed stream parameter like the key there. In particular normalization of indices in the wave is done **before** the projected steps. A step performed earlier in an unnormalized print need not itself have been on a normal index.

The opposite boundary continues the common reduct, so Aₖ reaches this finished forest. Its old Pₖ occupies a whole payload up to reduction, by the same factorization as in §2 with ten and eight steps. Neither the initial Ω nor a back can give it, and §2 forces the index of a matching front to be k. Restrict the projected path to that slot. Its price from the raw V(Nₖ,dᵢ) is at most the price paid. These terms are closed and no outside substitution is needed at this stage. This argument applies from any of the exterior expansions in the claim.

Put j = max(0,k+1−i). In that raw front take the read **first**, opening the stream without evaluating σ, reaching

    σ^j(T) I C Nₖ K →* I I … I C Nₖ K

with j identity operands after the initial I. For the second path peel under the binder first to λz.I I … I and supply I to that binder, leaving the identity spine untouched. This is also true at j = 0. The directed price can only decrease on making this advance. Now C is closed normal. Until the j steps at I I the sole redex is on this spine. No such stop is a reduct of Pₖ, since before the pair all head stops there have last argument g₀, normal and different from K. Thus j separate paid rounds are necessary.

The same result holds for the auxiliary itself when the stored field is any such W, an exterior expansion of G_{dᵢ}[Ω]. In the printed syntax this says

    d(D(Nₖ,W),Pₖ) = max(0,k+1−i).                                         (2)

For the lower bound compare first fields. The first pair exposed at Pₖ has exactly Aₖ as first field by weak-head factorization. For the upper bound the second field J_B[Pₖ] reaches J_W[Pₖ] for free on that unpriced arm, since B →* W. Use (1) on the first field. Thus this price refers to a real comparison with a fixed point, including both lists.

## 4. Realizing the advances by one comparison

In G use the installed vector b. Keep w,t free. Write

    Hₜ(M,U) = H(t,w,a,a M,U),           Zₜ = Z(t,w,a),
    R₀(t) = Hₜ(Ω,Zₜ),
    Rₙ₊₁(t) = Hₜ(V(t,w),Rₙ(s(t)) Zₜ),
    rₙ = λa w t.Rₙ(t),
    push(r) = λa w t.Hₜ(V(t,w),r a w s(t) Zₜ).

Here s(t) is one operand. Leave nested successors **unnormalized** in these macros. The next front block at the deepest old stage takes rₙ to rₙ₊₁. Applying the register at the three arguments inside push(rₙ) also gives rₙ₊₁ without reducing inside the body of that register.

Use the following closed controller, with q as an abbreviation and the square brackets denoting installed fields.

    q(r,d) = λa.r a d N₀,
    Z* = λy r d.⟨G_{d₀}[y y r d], J_{q(r,d)}[y y push(push(r)) ⟨T,d⟩]⟩,
    x = Z* Z* r₀ d₀,                U = Z* Z* r₂ d₁.

The two paths from x are

* α opens the pair, installs both copies of q(r₀,d₀) as literal B, and applies both pushes in the chosen J input, giving U. The two applications of the register macros here use three β steps each.
* β₀ takes two front blocks in r₀, then one turn of d₀, giving U directly.

Thus x is fixed by F, since the J input is convertible to x and the G input already is x. In the notation of [Key projection §1](key-projection.md#1-reductions-to-keep) take e₀ empty and

    eᵢ₊₁ = β₀ followed by (eᵢ/α) restricted to U.

The slash denotes residual projection, with no newly created redexes chosen. We claim eᵢ has endpoint Z* Z* r₂ᵢ dᵢ and that eᵢ/α takes each installed B to

    Wᵢ = λa.R₂ᵢ(N₀)   with w := dᵢ.                                       (3)

More precisely eᵢ consists of i repetitions of two deepest front blocks followed by one turn of the last stream. Projecting over α copies these steps by substitution. In the selected child the old register's blocks are under two added levels with index s(s(t)), after the three argument substitutions at each push. They are still exactly the deepest blocks. The datum is under one extra pair, and its steps are still precisely its turns there. Prepending β₀ proves the induction. In each installed q the same blocks now use the closed base N₀. Every turn is copied at **all** occurrences of the datum resulting from the preceding blocks. This is the ordinary substitution square, including the copies in the new prints. There is no substitution of an advanced key by hand.

To use (1) and (2) on (3), normalize the indices. These steps are free by §1. This gives exactly a normalized exterior expansion of G_{dᵢ}[Ω]. B itself reaches (3), and the step comparing the second fields in (2) therefore works also before normalization. Forward projection supplies the lower bound before normalization, and taking the free steps first supplies the upper bound. Consequently

    d(B,Aₖ) − d(Wᵢ,Aₖ) = d(D(Nₖ,B),Pₖ) − d(D(Nₖ,Wᵢ),Pₖ) = min(i,k+1).

Every auxiliary D(Nₖ,Wᵢ) is available by expanding the actual second field at a key reached in (3), moving to address k and printing there. The other J key copies need never be synchronized for that expansion.

**Inside a fresh print.** Take k = 2m. In (3) this front is born in the next two blocks after m turns, receiving dₘ. Before the next turn, reading its index early would give m+1 identity operands still to process, in the sense of §3 with j = m+1. From birth through turn 2m+1 the single copy in this very print goes to d₂ₘ₊₁. The reading now has j = 0. Opening the last d₀ to expose T is free, with no normalization of its successor. Thus m+1 units of necessary cost in the raw comparison to P₂ₘ were saved after birth alone.

One can also see those particular contractions by projection. Read the cell from dₘ by opening the needed tail pairs before contracting any old σ(T) steps. Project the first turn through these openings. The first two controller steps coincide with the opening, and the normalization of σ(T) travels to each copy of the new datum. At the selected cell it occurs in the innermost σ(T) of σ^(m+1)(T). Peeling the outer binders flattens this, putting its I I first. After that turn start with dₘ₊₁ instead. The next turn removes the next operand, and so on. Equivalently the calculation of the cost before and after birth uses only the two endpoints and needs no assumption about identity of traces.

## 5. Limit and resumption

A bound on the saving depending only on one finite comparison and uniform in the target would fail here. Even the closed second fields at the auxiliary do not restore it. Nor does it suffice to know that reading a fresh test first gives a literal serial spine with the correct lower bound. The work can take place in a register and be moved to the spine.

There are three restrictions on this counterexample.

* The **target varies** with k. For a single target the saving is bounded by its original price whenever that price is finite. The question for the two-list candidate is a sufficiently small computable allowance, paid by the trial's own address.
* The first list has an extra stream parameter. The guard in [Key projection §3](key-projection.md#3-replaying-a-comparison-at-a-free-base) uses just a normal numeral and a normal program. In the open-register example there, specializing the numeral base last keeps the whole test blocked, and the mere growth of the exterior has zero cost. Here the stream can advance even with the base free.
* J is diagonal. There is no assertion that a negative trial supplies a minimizing collision, or that the transported route of Pₖ from a join with x takes this auxiliary. The argument computes a price for precisely the **local** comparison used to exclude such a departure.

For the unthreaded case a possible finite obstruction to examine is to follow the origin of both the application and the abstraction of a contracted redex across α and β₀. Tracking just the abstraction loses which application can actually receive it. Long chains through successive levels of normal indices would require many adjacent application and binder origins to survive. Does the residual operation allow such a chain even when no mutable stream enters the generator? A proof ruling out the chain would still have to handle saving inside earlier decoded prints. The unrestricted count remains open.
