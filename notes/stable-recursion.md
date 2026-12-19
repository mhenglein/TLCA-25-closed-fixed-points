# A least fixed point combinator and a uniform test in stable models

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869842685) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869868859) · [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869898880) · [Arbitrary labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869969142) · [Review and Lean checks](../reviews/stable-recursion.md)

Let F be **any** closed untyped λ-term. Use pure β, including nonnormal solutions. In each stable model of §1 write f for the operation of F on the domain and d for its least fixed point. Two elements are compatible when they have an upper bound in common.

**The test.** There is an explicit closed program taking every closed term into the fixed points of F. Either it is injective on the whole closed β-quotient, or there is **one** n≥1, the same in all these models, such that

    fⁿ(x) = fⁿ(x ∧ d)             whenever x is compatible with d.       (1)

In particular, at finite count every x≥d is sent to d by fⁿ. Consequently every point on an infinite backward history equals d. This includes all semantic fixed and periodic elements, even those without names. In fact fⁿ sends the intersection of the images of all powers to {d}. For each x in this intersection, fʲ(⊥) ≤ x for every j, so d ≤ x by continuity. An n-step predecessor in that intersection is automatic on an infinite history.

The proof combines the [two axes](../research/claims/C012.md) with a new family of fixed point combinators. Every member gives the least fixed point on every semantic input simultaneously, even without any finite-count assumption. The arbitrary labels can be recovered up to β by specializing at I. Thus the family itself also exhibits the limitations of the semantics. Section 6 gives a closed β-injection, with an injection of all closed classes into its fixed points, which operates as a **constant** in every one of the models.

The results are ordinary proofs. The main order calculations are also checked in [Lean on stdin](../reviews/stable-recursion.md). The full [TLCA 25 count](../research/problem.md) remains **open**.

## 1. Model hypotheses

We spell out the order argument to avoid assuming a special trace representation. For the standard settings see Berline, Manzonetto and Salibra [Not. 4.9 on Berry's order](https://arxiv.org/pdf/0806.2264#page=10), and Bucciarelli [§2, Definitions 1 and 2](https://www.di.ens.fr/reports/1995/liens-95-16.A4.pdf#page=3).

* The domain D is a pointed dcpo with binary meets. Each element is a directed supremum of elements whose lower intervals have finite height. Height counts strict inequalities. In a dI-domain one may use the compact elements since each has only finitely many predecessors.
* Use a reflexive object for stable functions. Term operations, including application, are Scott continuous and preserve meets of compatible pairs in their input product. Write U·X or U X for application. The function of U is a(U), sending X to U·X. It belongs to a space of functions ordered by Berry's order

      h ≤ₛ g   iff   h(x) = h(y) ∧ g(x) whenever x ≤ y.

  There is an abstraction map Λ with a(Λ(h))=h. It is monotone from this order, and abstractions are interpreted by Λ on their body functions. In particular Λ(a(U))=U when U interprets an abstraction. No η-law on arbitrary U is required.
* For a function h in the space and c,z in D require the function x ↦ h(x∧c)∧z to be in the space. This holds in the usual stable and strongly stable settings. Meeting with a fixed element preserves meets and is Scott continuous on algebraic domains, as is seen by testing compact lower bounds. In the strongly stable case meeting each member of a coherent family with a fixed element preserves coherence by downward closure in the Egli–Milner preorder. It preserves the meet of a nonempty family as well. Compose these maps with h.

These are the assumptions used below, along with ordinary β semantics including substitution. In particular, the last condition matters if the space of functions is restricted. The usual continuous [graph models](graph-recursion.md#1-the-models) have different hypotheses.

## 2. Height through a call

Call U bounded here if U≤B with Λ(a(B))=B. Suppose U is bounded and c is arbitrary. For z≤U c put

    h_z(x) = U (x ∧ c) ∧ z,               L(z) = U ∧ Λ(h_z).

Then h_z≤ₛa(U). Indeed for x≤y the compatible inputs y∧c and x have meet x∧c. Apply stability at U and meet also with z. Also h_z≤ₛh_w if z≤w by monotonicity and the same calculation. As a(U)≤ₛa(B) by stability of application, Λ(h_z)≤B. Consequently

    L(z) x = U x ∧ h_z(x) = h_z(x),           L(z)c = z.                (2)

The first equality uses the common upper bound B on the operator side. L is monotone and takes strict increases to strict increases by its value at c. Thus the height at U c is at most that at U. If the heights are equal and finite, L(U c)=U since a proper smaller element loses at least one unit. This gives

    U x = U (x ∧ c)              for every x, even incompatible with c.    (3)

## 3. Uniform leastness

Put K(X)=λu.X with fresh u. Use I for identity, H=K²(I), δ=λz.z z, Ω=δ δ and Z=K²(λi h.i δ δ). For a label t and an operator G put

    k₀ = K(G)                         Q(y) = y (K²(y)) I
    Rₜ(y) = y t Z I H
    bₜ = λy k.k (Rₜ(y)) (y (Q(y)) k₀)
    Sₜ(G) = bₜ bₜ k₀                  Yₜ = λg.Sₜ(g).

In the last formula use g for G with all other variables fresh. The calculation at a single label uses b=bₜ. Then b I H →* I, so Rₜ(K²(b)) →* I. Thus Q(b) →* b, by the two unused arguments of K²(b). It follows that

    Sₜ(G) →* G (Sₜ(G)).

These reductions work on open terms. A second calculation, needed only later, is Rₜ(bᵤ) →* Z (Rᵤ(t)) (t (Q(t)) k₀) I H →* Ω, independently of both labels.

**Theorem.** Sₜ(G) is interpreted by the least fixed point of x ↦ G·x. Here and in the proof letters also denote arbitrary semantic assignments to G and t.

Let G·p≤p. If Sₜ(G) ≰ p, take A≤b of least finite height with b A k₀ ≰ p. Such a witness exists by finite-height approximation and continuity. We have

    Q(A) ≤ b (K²(A)) I = A I H A ≤ b I H A = A.
    b A k₀ = G (A (Q(A)) k₀).

So A (Q(A)) k₀ ≰ p and b (Q(A)) k₀ ≰ p. Minimality gives Q(A)=A. Both A and B=A (K²(A)) are bounded in the sense of §2. For B use b (K²(A)), an abstraction. The heights in

    A    ↦    B    ↦    B I = A

must therefore all be equal, giving (3) in both calls. Thus A A ≤ B by the restriction to K²(A), and B k₀ = B (k₀∧I). However the element k₀∧I sends **every** argument x to bottom. Its function is below a constant G in Berry's order and so is constant, and its value at bottom is below I·⊥. Bottom itself applied to anything is bottom by comparison with K(⊥). Hence

    A A k₀ ≤ B k₀ = B (k₀∧I) ≤ b (K²(A)) (k₀∧I) = ⊥.

This contradicts the miss at A (Q(A)) k₀. We have proved leastness, including against all prefixed elements. This uses no definability of p and no assumption that arbitrary diverging terms denote bottom. For instance a consequence is that Sₜ(I) always denotes bottom, to be used in §6.

## 4. Following the two halves through arbitrary reductions

Now let G be closed normal. The labels t,u may be **arbitrary closed terms**. We use syntax to keep separate histories at a common reduct of Sₜ(G) and Sᵤ(G). The complication compared with [C012](../research/claims/C012.md) is that the next recursive call is assembled in stages. Moreover a whole foreign call might occur inside a label.

Use two syntactic classes Aₜ and Pₜ, abbreviating them by A and P in the grammar. Each occurrence can be chosen independently. A star is arbitrary syntax in the local scope, including free variables. In a body under k use the same rules with k available as a free variable in its scope. At K take the binder fresh for everything it encloses.

    A ::= bᵥ    (v closed, v =β t)
        | A (K²(A)) I   | K²(A) ∗ ∗    | K(A) ∗
        | (λk.k P A) I  | I P A        | P A
    P ::= A I H   | (λk.k ∗ ∗) H   | H ∗ ∗   | K(I) ∗   | I.

All terms in A convert to bₜ and all in P to I, by structural induction. In the only case involving a supplied label, Rᵥ(K²(bₜ)) reduces to I. The same induction works with the closed-label restriction replaced by **any** label in scope. In this version a term in A reduces to some bᵥ, and one in P to I. In A (K²(A)) I the two halves can reduce to bᵥ and b_w independently, giving bᵥ (K²(b_w)) I →* b_w. The prescribed reductions preserve the ordinary closed-label condition up to β when in force. For binders with local names use capture-avoiding substitutions, so in the unrestricted version v may specialize.

**Closure.** A and P are closed under external substitution and reduction. For substitution use descent in the rules, renaming binders. For reduction it suffices to check contractions on the displayed spines. The only literal abstractions in A and P are bᵥ and I respectively. In bᵥ only v can reduce. When bᵥ acts on K²(A) the first step leads to the penultimate line of A with

    P = (K²(A) v Z) I H,          A′ = K²(A) (Q(K²(A))) k₀.

Indeed K²(A) v Z and A′ are A productions. When bᵥ acts on I in A I H, the result has the second P form. In a waiting binder application, supply the final argument using substitution closure. The remaining contractions are those at I, K and K² and give the indicated shorter forms. These checks cover steps under all binders as well.

**Mark a whole application c e with both c,e in Aₜ.** At the outset mark bₜ bₜ, of generation zero. Any interior work stays in the grammar. At a root step the mark becomes

    (λk.k (Rᵥ(e)) (e (Q(e)) k₀)),

where c is now bᵥ. Mark only e (Q(e)) one generation higher. These new halves are in Aₜ. At ordinary exterior steps keep marks by substitution, including all copies and erasures. No mark is itself an abstraction. The halves of an actual mark remain closed. In particular a newly created mark makes no reference to the waiting binder. No same-history marks overlap.

Suppose t ≠β u. Aₜ and Aᵤ have empty intersection, since bₜ =β bᵤ would give t =β u by confluence inside the two normal frames. Hence two opposite marks cannot coincide.

**Overlap.** Inside a marked application of one history every proper mark of the other history lies inside a label or a star of a half. To see this, inspect each application of the grammar outside those positions. Its operator, if itself a foreign half, must be convertible to bᵤ. The operators of the application prefixes are among the following.

* Aₜ itself is excluded. Aₜ applied to one argument reduces to a binder with the bound variable at the head of its body, whereas the body of bᵤ begins with its second binder. A waiting λk.k … … has the same exclusion.
* Pₜ, I and I Pₜ convert to I. The remaining K and K² prefixes start with a vacuous binder. None can give bᵤ, whose first variable persists as the head of an argument under k.
* In a bᵥ frame outside v the applications have variable heads, as do the applications in the fixed normal subterms. The variable k heads the bodies in the two waiting forms.

This covers also the prefixes in the P rules. A mark in a star may contain further marks. For simultaneous replacement we need only the outermost marks inside a given half.

After making **arbitrary** changes at these opposite marks, the host halves remain in the unrestricted grammar. In particular the host application reduces to b_w b_v for some labels w,v, possibly open. In every model of §1,

    b_w b_v →* λk.k Ω Sᵥ(G),                                          (4)

using R_w(b_v) →* Ω and Q(b_v) →* b_v. The interpretation is independent of either label by §3, including any variables introduced by a change. Thus the host has exactly its original denotation. This preservation uses only the model assumptions. No β equality between Sᵥ(G) at arbitrary v is being asserted.

### A purely syntactic subfamily

For labels Kʲ(I) with j≥3 and the chosen Z, none of the marks of the opposite history can even be nested. Indeed the marked applications have no normal form since they reduce to (4) with the closed Ω in a rigid position. Every actual half is strongly normalizing.

For the last assertion start with normal bₜ. Maintain that a half d is strongly normalizing with a weak head path to bₜ. The grammar gives the only possible terminal binder. We check strong normalization of Q(d). Use the head expansion rule that an application spine with a head redex is strongly normalizing if its head contractum with the remaining arguments and the operand supplied at that redex are strongly normalizing. In fact before firing, reductions in the body and remaining arguments lift to reductions of the contractum, and the supplied operand is separately strongly normalizing. After firing the result is a reduct of the contractum.

For y=K²(d), the terms Q(y) and y (Q(y)) k₀ are strongly normalizing by the two vacuous binders, normality of k₀ and the rule. So is Rₜ(I) since t discards Z,I,H, and so is I (Q(I)) k₀. The head calculation d I H →* bₜ I H →* I therefore has strongly normalizing supplied operands. For the path inside d they are subterms of reducts of d. The same conclusion holds for Rₜ(y) by first discarding t and Z. Now d y I →* bₜ y I →* I (Rₜ(y)) (y (Q(y)) k₀) →* d →* bₜ has the property too. Apply head expansion backwards. This proves the induction including all internal reducts. No assumption of strong normalization at any fixed point was needed.

The earlier choice of I in place of Z would not justify this disjointness argument. At G=K(I) and t=I the old bₜ bₜ has a normal form, as recorded in the [correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7869898880).

## 5. From a collision to (1)

Suppose Sₜ(G) =β Sᵤ(G) at different closed β-classes of labels. Take two reductions to a common reduct V. Keep the histories in §4 and take p strictly larger than every generation used on either path, including erased marks. For history t read a mark of generation j as

    λk.k (Rₜ(bₜ)) (G^(p−1−j) x),                                      (5)

with x fresh. Exponents here mean iteration. Ordinary steps preserve this reading by substitution. At a marked root step use e =β bₜ, v =β t and the next reading applied to k₀. Indeed k₀ ignores Rₜ(bₜ) and returns G, restoring the one missing iterate. Thus reading this group alone at V gives Gᵖ x modulo β. Reading it with x=Sₜ(G) restores every mark up to β, again by (4). The proof for the u group uses a second variable y.

Make **one** term M(x,y) from V by changing only the maximal marks in the union of the two groups, using (5) at their own labels. Let d_G be the common least interpretation of Sₜ(G) and Sᵤ(G). Then in every model of §1 and at arbitrary inputs,

    M(x,d_G) = Gᵖ(x),                M(d_G,y) = Gᵖ(y).                  (6)

For the first equation substitute Sᵤ(G) on the u side. This restores the maximal u marks. The difference from the t-only reading consists of t changes inside those u marks. By the overlap calculation and (4) they do not change the denotation, even at an arbitrary assignment to x. The same proof gives the other equation. For the disjoint subfamily the equations already hold up to β with the varying input **free** and Sᵤ(G), Sₜ(G) at the respective fixed arguments.

### Returning to F

Take the [normal rotation C003](../research/claims/C003.md) with normal decoder R and normal code T of F. Put

    P(x) = λa.a x,          L(z) = z R T,          G = λz a.a (z R T).

Then G(z)=P(L(z)) and L(P(x))=F x openly. These P,L are local notation. Our program at F is the abstraction over t of

    Xₜ = L(Sₜ(G)).

Every Xₜ is F-fixed. Equality of two gives equality of the two S terms by P. Also d=L(d_G) is the least fixed point of f. It is fixed and each other fixed x gives a G-fixed P(x)≥d_G. Apply L to that inequality. As P(d)=G(d_G)=d_G, a collision at inequivalent tags therefore gives

    N(x,d) = fⁿ(x) = N(d,x),         N(x,y) = L(M(P(x),P(y))),    n=p+1.

This is one term and one exponent for all the models. If x and d have a common upper bound then so do (x,d) and (d,x) in the input product. Take the meet and apply monotonicity.

    fⁿ(x) = N(x∧d,x∧d) ≤ N(x∧d,d) = fⁿ(x∧d) ≤ fⁿ(x).

This proves (1). Further, N(x,y)=fⁿ(x∧y) for x,y≤d by the same two-axis calculation and stability of fⁿ. Thus if there is no uniform n, our one program is a closed injection into the fixed classes. Finiteness always gives a collision already on the disjoint subfamily, so the stronger open β equations are necessary at finite count.

## 6. Even a constant semantic operation can have infinitely many fixed classes

### The identity test

Take G=I. For each t, abbreviate Aₜ by A. Consider

    W ::= A A k₀   | (λk.k ∗ W) k₀   | k₀ ∗ W   | I W.

This class contains Sₜ(I) and is reduction-closed. In the first rule a root step of the two halves gives the second form with W=e (Q(e)) k₀, and the waiting forms just supply and discard the extra argument. Use §4 inside the halves and allow arbitrary local names in stars as before. In particular no W is an abstraction. So Sₜ(I) is a zero, meaning it has no abstraction reduct.

Two W classes for inequivalent t,u are disjoint. The outer form is read unambiguously. In the first and third cases the immediate operator is an application, whose operator in turn is A or k₀. The only possible binder in A has a nonvacuous first binder, unlike k₀. In the other two cases the immediate operators are distinct abstractions. Matching first forms would give a common half. Matching any other form gives a smaller common W. Induction excludes a common term.

Confluence gives β-injectivity of t ↦ Sₜ(I), and hence also of t ↦ Yₜ by applying to I. All the Sₜ(I) denote bottom in every model under study. Similarly all Yₜ have the same interpretation by §3 and abstraction. This does not require extensionality of arbitrary elements.

### An operator that passes (1) everywhere

Fix O=Sᵢ(I) with label i=I. Take the [literal C021 classifier](../research/claims/C021.md) C with E=K(O), s=d=t₀=I. Every listed term converts to O. Write B[X] for its literal output abstraction with X inserted, so C X → B[X].

In [the stage notation](../formal/FrontierResearch/Stages.lean#L141) write Hⱼ(u,r) for the stage with payload a u and tail r under the free a, Tⱼ for its terminal, and Bⱼ(u)=Hⱼ(u,Tⱼ). Thus B[X]=λa.B₀(X). Let

    M(x,y) = λa.H₀(x,B₁(y) T₀).

One front expansion gives B[y] =β M(O,y), since the previous item moves into the first child. One expansion of T₀ gives B[x] =β M(x,O). Both laws hold openly by the [literal expansions](../formal/FrontierResearch/Stages.lean#L196), using E on the corresponding index. Since O denotes bottom, the pairs (x,⊥) and (⊥,x) are compatible for **every** x. Stability gives C·x=M(⊥,⊥) throughout the domain. In particular C and K(C O) have identical interpretations, by abstraction.

Nevertheless C is a β-injection since all links of its kernel are β-trivial. It has a closed injection of all β-classes into its fixed classes. Put

    V = λv t.B[v v t],           X(t) = V V t.

The two head steps give B[X(t)]. Suppose t ≠β u but X(t) and X(u) have a common reduct of least size among their common reducts. Before consuming the last argument the term is still an application ending in a reduct of the label. After consuming it, it is an abstraction reached from B[X(t)] or B[X(u)], respectively. This uses [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) to account for internal work under the waiting binders. The two early cases would identify the labels, and only the two abstraction cases can remain.

By the [strict size assertion of C021](../research/claims/C021.md#a-bound-for-individual-joins), the common reduct gives a path from X(t) to X(u) through literal ends with every nontrivial edge a list link or a strictly smaller join. No literal end is equal to X(t) since O is a zero while X(t) reaches an abstraction. The first change from X(t) must therefore be a smaller join to X(u), a contradiction. Hence X is the required injection, also at divergent labels. The other operator K(C O) has exactly one fixed class.

### Boundary

Even the inference from a constant action in **all** these models to a unique β solution fails. This also explains a limitation for the [tagged list](meeting-prefix.md#1-a-tag-with-a-known-origin). Whenever both prints at its first address denote the least fixed point, the same opposite expansions already give (1) at n=1, independently of the cost of preparing either one. Equality of the semantic fixed points under the known upper bound does not decide whether P and S merge in pure β.

A next question is whether one can use the actual syntax of the recursive returns to separate solutions when all the stable interpretations agree. In the constant-list control the smaller join must go straight to the other input. For a real list that step can instead use a different spelling of the same fixed class from a print. The semantic calculation alone imposes no bound on the size or position of that spelling.
