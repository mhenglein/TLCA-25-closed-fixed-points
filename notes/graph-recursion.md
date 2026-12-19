# A least term and a least fixed point combinator in all graph models

19 December 2026 · [#149 claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868217465) · [First arity test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868284236) · [Selector](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868305020) · [Independent tags](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868367493) · [Finite tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868563141) · [Least term](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868696779) · [Least combinator](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868709813) · [Kernel checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868836954) · [Review and replay](../reviews/graph-recursion.md)

Write Σ for the intersection of the interpretations of all closed terms in a graph model. **The same two closed terms work in every graph model.** The first, U, has interpretation Σ. The second, Y, satisfies Y f =β f (Y f) with f free. For any closed F,

    ⟦Y F⟧ = ⋃ₙ ⟦F⟧ⁿ(Σ) = ⋂ {⟦X⟧ | X closed, F X =β X}.

In particular the existence of a common least interpretation places no restriction on the fixed count. There is a stronger necessary condition at finite count. A family with arbitrarily long argument lists must give this same interpretation **for all sufficiently large arities and arbitrary closed arguments, in all graph models simultaneously**. A fresh cycle can test this condition, but can also change the operator under test.

For two [erasing examples](five-erasing-calls.md) with countably infinitely many closed fixed classes, every graph model identifies all the solutions in one example. In the other, graph models distinguish infinitely many of them. At the [one-list candidate](meeting-prefix.md#1-a-tag-with-a-known-origin) the result identifies the only possible direction of separation and forces an extra demand on its decoder.

These are ordinary proofs. The [review](../reviews/graph-recursion.md) specifies the parts checked in Lean and the finite experiments. We use no semantic completeness hypothesis. [TLCA 25](../research/problem.md) remains open.

## 1. The models

Let W be a web of tokens with an injection (A,u) ↦ [A]u into W for finite A ⊆ W and u ∈ W. Sets of tokens are ordered by inclusion. Use

    X · Y = {u | some finite A ⊆ Y has [A]u ∈ X}.

Variables read their assigned sets and application uses this operation. The tokens of an abstraction λx.M are exactly [A]u for u in the interpretation of M with x assigned A. Arrows associate to the right. A coded token has a unique domain A and result u. An atom is a token outside the coding image. In particular ⟦I⟧ consists of [A]u with u ∈ A, for I = λx.x.

Membership has a finite derivation by these rules. Its dependence on any variable assignment uses a finite subset and is monotone, by induction and finite unions. Thus applying an abstraction to any set gives exactly the interpretation of its body at that set. Together with the usual substitution induction this proves β-soundness. Write f(Z) = ⟦F⟧ · Z. The intersection L of the sets Z with Σ ⊆ Z and f(Z) ⊆ Z is the least fixed point of Z ↦ Σ ∪ f(Z) by monotonicity. If a closed fixed point has interpretation inside L then its interpretation is exactly L, and in that case f(L) = L too.

A **core** is a finite partial web, with an injective partial coding into its tokens. Its free completion adds a fresh distinct token for every missing pair on the available tokens in each round. An uncoded core token stays an atom. Along a step to the result or to a domain member, rank by round of introduction strictly decreases outside the core and never increases. Thus all dependency cycles are in the core. A **result cycle** uses only steps to the result. At most one cyclic token has a given result, since iterating the result from there must run round its unique cycle.

We will use two finite support facts. See also Berline, Manzonetto and Salibra, [§7, especially Proposition 7.20](https://arxiv.org/pdf/0806.2264#page=16).

1. Keep all the tokens and coding equations of a finite positive derivation in a graph model as a core. Include the tokens in the finite domains too. The same derivation works in its free completion.
2. The identity on these old tokens extends to a map π to the original model by sending a new [A]u to [πA]πu. It preserves positive judgments in the forward direction, by induction when each variable's interpretation maps inside the target assignment. No injectivity of π is needed. Thus π sends the new Σ into the old Σ. If Z contains the old Σ and f(Z) ⊆ Z, its inverse image contains the new Σ and is prefixed for the new f.

## 2. The common part of all closed terms

Write d(r) and o(r) for the domain and result of a coded token r. For any token set Z let κ(Z) be the set of all arrows with result in Z. This interprets K(t) = λu.t with fresh u. In particular κ(Z) · X = Z for all X. Use J = λx.x (x x).

**Finite observation.** If a finite set A satisfies A ⊆ A · B, each token of A must be used, since each provides at most one result. Thus A = A · B, the result permutes A, and all its domains are contained in B. With two arguments in place of one, two successive result steps give the permutation and each step has its prescribed domain bound.

Call a finite set H **closed under the tests** when all its tokens are coded, the result permutes H and, for every r ∈ H,

    r ∈ d(r) ⊆ H,        d(o(r)) = d(r),        z ∈ d(r) implies d(z) ⊆ d(r).    (1)

**Characterization.** A token s belongs to Σ if and only if it lies in such a set. In that case one can take H = d(s).

For sufficiency prove that a term has r ∈ H in its interpretation whenever each free variable is assigned a set containing d(r). A variable uses r ∈ d(r). At an abstraction the body needs o(r), whose domain agrees, including for the new variable assigned d(r). For an application use the predecessor p in H, so d(p) = d(r). The operator has p by induction. The operand has every z ∈ d(p) by induction since d(z) ⊆ d(r). This proves the sufficiency assertion for arbitrary terms.

For necessity take

    r ∈ ⟦J⟧,       r is cyclic,       B = d(r) containing only cyclic tokens.

We have o(r) ∈ B · (B · B). Its unique cyclic predecessor is r, so r ∈ B and B ⊆ B · B. By the finite permutation argument above the result permutes B and d(z) ⊆ B for every z ∈ B. If also B ⊆ ⟦J⟧, repeat the calculation at every z ∈ B. Each d(z) contains z and is permuted by the result, with d(v) ⊆ d(z) for v ∈ d(z). In particular d(o(z)) ⊆ d(z). Going round the finite cycle gives equality. Thus H = B satisfies (1).

### An explicit least term

Use

    a = λy.y (y K²(y)) J,         U = a a,         K²(y) = λu v.y.

Thus a · A = A · (A · κ²(A)) · J. For every A ⊆ ⟦a⟧,

    A · κ²(A) ⊆ a · κ²(A) = A.

Take s ∈ ⟦U⟧. Choose a minimal finite A ⊆ ⟦a⟧ with s ∈ a · A. Set X = A · (A · κ²(A)). Then

    X ⊆ a · A = X · J.

In particular X is finite since A is. The result permutes X, all domains there are contained in ⟦J⟧ and s ∈ X. Thus p = [B]s belongs to A for some B ⊆ A · κ²(A) ⊆ A. As p ∈ ⟦a⟧, minimality forces B = A. Hence A = A · κ²(A), so the result permutes A as well. The unique cyclic predecessor of s is p. Consequently p ∈ X, giving A = d(p) ⊆ ⟦J⟧. The calculation for J at p shows H = A satisfies (1). This set contains s.

Thus ⟦U⟧ ⊆ Σ and the reverse inclusion holds by closure of U. This proves necessity in the characterization too. For any r in a set H satisfying (1), d(r) itself satisfies the same tests, since d(r) is closed under taking domains and results. Hence d(s) suffices.

Membership in Σ requires just the coding at s and its finite domain, given access to decoding. Also Σ · Z ⊆ Σ for every Z, by closure under results. When Z ⊇ Σ, both Σ · Z = Σ and Σ ⊆ Z · Σ follow by taking predecessors inside (1). These statements allow Σ nonempty. A token r = [{r}]r is in Σ.

In fact **any closed term denoting Σ in every graph model has no abstraction reduct**. Freely complete a core with r = [{r}]r and an atom e. At x assigned {r,e}, every body with at most x free contains r in its interpretation, by the sufficiency proof for {r}. Thus every closed abstraction has the token [{r,e}]r. This new token is not cyclic and cannot belong to Σ. By soundness U is therefore a zero. So U t retains its last argument under every reduction and t ↦ U t is a closed injection of all β-classes into the terms denoting Σ simultaneously in every graph model.

## 3. A single fixed point combinator

Set H = K²(I) and define

    R(y) = y U U I H
    b = λy k.k (R(y)) (y (y K²(y) I) k)
    Y = λf.b b K(f).

We have R(K²(b)) →* b I H →* I, so b K²(b) I →* b. Hence Y f →* f (b b K(f)) and the open fixed point law follows by conversion.

**Theorem.** In every graph model and for every token set F, including sets that do not interpret a closed term,

    Y · F = ⋃ₙ fⁿ(Σ · F),        f(Z) = F · Z.                               (2)

Indeed Σ · F ⊆ Y · F by closure of Y, and f(Y · F) = Y · F by the open law. For the reverse direction let Z contain Σ · F with f(Z) ⊆ Z. We use the following bounds for A ⊆ ⟦b⟧.

    R(A) ⊆ b · U · U · I · H ⊆ Σ,
    R(κ²(A)) = A · I · H ⊆ b · I · H = ⟦I⟧,
    A · κ²(A) · I ⊆ b · κ²(A) · I ⊆ A.

The first uses a leftmost U after unfolding b. In the last bound the body gives R(κ²(A)) applied to κ²(A) receiving two arguments, hence applied to A.

Suppose Y · F ⊈ Z. Choose a minimal finite A ⊆ ⟦b⟧ with b · A · κ(F) ⊈ Z. This expression equals

    f(A · (A · κ²(A) · I) · κ(F)).

So for some s ∉ Z we have p = [A′][C]s ∈ A with A′ ⊆ A · κ²(A) · I ⊆ A and C ⊆ κ(F). Since p ∈ ⟦b⟧ we must have A′ = A. Thus A = A · κ²(A) · I, forcing two result steps to permute A and C ⊆ ⟦I⟧. It follows that

    s ∈ b · A · C = C · R(A) · (A · (A · κ²(A) · I) · C) ⊆ Σ.

In particular s is on a result cycle satisfying (1). As p is cyclic, it is the unique cyclic predecessor two steps before s. Therefore A = C = d(s) and o permutes C. Since C ⊆ κ(F), this gives C ⊆ F. The predecessor [C]s lies in Σ, hence s ∈ Σ · F, a contradiction.

Finally Σ · F ⊆ f(Σ · F). For s ∈ Σ · F its predecessor inside Σ has domain d(s) ⊆ F. This whole domain lies in Σ · F as well by (1), since the domain is permuted and all its members have domains contained in d(s). Its predecessor of s belongs to F. This proves the inclusion. Thus the union in (2) is increasing and prefixed by finite dependence. We may take it as Z, proving (2).

**Consequences.** For closed F the starting set is Σ. Every closed β-fixed point interprets a fixed set containing Σ. Since Y F is itself such a point, the intersection formula at the start follows. The least fixed point starting at the empty set can be smaller, as for F = I and r = [{r}]r. Even the base in (2) matters on nonclosed assignments. Take two distinct core tokens p = [{p}]p and q = [{q}]q and freely complete. Then Σ = {p,q}. For F consisting of [{p,q}]p and [{p,q}]q we have F · Σ = Σ whereas Σ · F and F · ∅ are empty.

Y also realizes the intersection of the interpretations of all closed fixed point combinators satisfying the open law. For any such C, C · F contains Σ · F and is f-fixed for every semantic input F. Thus Y · F ⊆ C · F. Both combinators have abstraction reducts. For C, join C x to x (C x) at a fresh x. The outer application on the left must fire, since an untouched closed operator cannot give the head x. Interpret an abstraction at each finite argument set to obtain ⟦Y⟧ ⊆ ⟦C⟧ token by token. This last step uses saturation at abstractions, with no appeal to η-conversion.

## 4. A stronger condition at finite count

For any closed F there is a computable sequence of fixed terms whose classes recurring at unbounded indices all give the interpretation of Y F simultaneously in every graph model. We need the additional freedom to change arguments at finite count.

With arbitrary closed tags t₁,…,tₘ put

    D = λd.F(d t₁ … tₘ I d),      M = λu₁ … uₘ k.k D,
    Wₘ(F;t₁,…,tₘ) = D M.

All uᵢ are unused. The argument M t₁ … tₘ I M reduces to D M. Consequently Wₘ is fixed under F for every choice of tags. The empty list is allowed. Write a term for its interpretation in semantic products below.

**Witness.** Suppose f(Z) ⊆ Z and ⟦Wₘ⟧ ⊈ Z. There are a finite A ⊆ ⟦M⟧, a token s ∉ Z and

    w = [B₁] … [Bₘ][C][A]s ∈ A,       Bᵢ ⊆ ⟦tᵢ⟧,    C ⊆ ⟦I⟧.        (3)

Choose A inclusion-minimal among the finite subsets of ⟦M⟧ with D · A ⊈ Z. Such a set exists by application. Now

    D · A = f(A · t₁ · … · tₘ · I · A).

So the argument to f has some s outside Z. Unpack its membership to get (3) initially with a last domain A′ ⊆ A. Membership w ∈ ⟦M⟧ gives [A′]s ∈ C · D ⊆ ⟦D⟧. Therefore D · A′ contains s, forcing A′ = A. For F = I we may start with any specified s in ⟦Wₘ⟧ by taking Z = W ∖ {s}.

In a free completion the chain from w to [A]s returns to w through that last domain, so the whole chain and s lie in the core. With core size at most m, [C][A]s already occurs among the first m tokens of the chain. Indeed in the first m+1 positions some token repeats, and from that repetition onwards the results run on a cycle. This also puts s on the cycle. The stronger [Lean calculation](../reviews/graph-recursion.md) finds an occurrence of the final value in **any** preceding block as long as the core size.

For instance, take all tags λu v.T, where ⟦T⟧ ⊆ Z. The preceding occurrence gives C ⊆ ⟦λu v.T⟧, so

    s ∈ C · D · A ⊆ ⟦λu v.T⟧ · D · A = ⟦T⟧ ⊆ Z,

a contradiction.

Use m ≥ 1, t = K²(U) and set Yₘ = Wₘ(F;t,…,t). On any free completion with core size ≤ m we have ⟦Yₘ⟧ = L, by the last test with T = U and Z = L, and the converse inclusion for closed fixed points.

Let X be one fixed representative of a β-class attained at unbounded m. Suppose s ∈ ⟦X⟧ ∖ L in some graph model. Keep a finite positive derivation at this **same X** and take the free completion of its core. By §1 the new L lies in the inverse image of the old L. We still have s ∈ ⟦X⟧ and s outside the new L. Choose any occurrence X =β Yₘ with m at least the size of this core, contradicting β-soundness. This proves the statement even when the total count is infinite.

With finitely many classes, only finitely many indices can be occupied by classes that occur finitely often. Moreover, for each m, varying one tag at a time gives a closed program whose entire closed range lies in the finite fixed set. Such a program is constant modulo β by the [finite range argument](finite-index.md#3-what-a-reduction-must-avoid). In brief, a finite exhaustive list makes its output class decidable on closed inputs by dovetailing proofs. With two distinct outputs, a total computable choice of an input producing a different output would induce a fixed-point-free map on closed syntax respecting the quotient, contradicting precompleteness. This applies to every coordinate separately. Thus for every large enough m **all** tag choices work simultaneously in **all** graph models.

This does not assert that two recurrent classes with the same interpretation must agree, or that a computable threshold is available.

## 5. Installing a cycle

Let S be a nonempty finite set of old tokens with S ⊆ f(S). We may start with a finite core completion and enlarge its core to include any needed old tokens and finite positive derivations. For m ≥ 1 add

    A = {w_s | s ∈ S},       p_s = [A]s,       q_s = [{p_s}]p_s,
    w_s = [∅]ᵐ[{q_s}]p_s,                                                    (4)

where [∅]ᵐ means m successive empty domains. Take all displayed new codes and their intermediates as fresh tokens. Each pair uses a fresh domain member or a fresh result, and all pairs are distinct. Complete freely. Old positive judgments persist by the forward map from the old completion.

Then S ⊆ ⟦Wₘ(F;tags)⟧ for **every** choice of tags in this extension. Indeed q_s ∈ ⟦I⟧, so S ⊆ A · t₁ · … · tₘ · I · A. It follows from S ⊆ f(S) that p_s ∈ ⟦D⟧. Hence w_s ∈ ⟦M⟧ since [A]s ∈ {q_s} · D. Thus A ⊆ ⟦M⟧ and the claim follows.

If such extensions keep any member of S outside the new L for arbitrarily large m, F has infinitely many fixed classes by §4. No uniformity in the extensions is required. At finite count, **every** installation (4) for sufficiently large m has to put S inside the new L.

### A path that keeps the test exact

Suppose a finite path in the Böhm tree of F z at a fresh input z ends at **unapplied** z, allowing preceding binders. More precisely, expose successive head forms at free local variables. At an internal node i the head is a bound variable and we choose one argument to continue. The last node is λy₁…yₖ.z. We can force a token s with

    s ∈ f(Z)   iff   s ∈ Z                                                    (5)

for every Z, also after any extension retaining these core equations and atoms. In particular **all the Wₘ at distinct positive arities are pairwise β-inequivalent**, independently of their tags.

For a nonempty path take different atoms bᵢ for the outputs of the internal heads. Give each binder on the path a finite domain containing a private inert atom. For each internal use of that binder at i with l arguments include in the domain one arrow ending at bᵢ after l arguments. All its domains are empty except the chosen one, a singleton demanding the token for the next node. The token at i is the chain through its local binder domains ending at bᵢ. Write s for the root token. At the last node take k empty domains ending at s, with no further binder tests needed there. These finitely many simultaneous equations are legitimate. Binder domains have private atoms, the test domains do not, the bᵢ distinguish uses, and identical suffixes are shared. At the target bᵢ only that use can supply the answer. All unchosen arguments are ignored. Induction up the path proves (5). If the root itself is λy₁…yₖ.z, use s = [∅]s for k positive and an atom for k zero.

In each case s ∉ Σ. At an internal root the fixed number of binder arguments followed by one more abstraction omits the required atom. The empty-domain cycle fails I, as does an atom. Install (4) with S = {s} at the desired m. To see why Wₗ with positive l ≠ m misses s, use (3) with Z the complement of s, prefixed by (5). Its last code [A′]s has nonempty domain containing the first token. This dependency cycle is in the core. The only such code is p_s, because the original construction points to s as a result only through empty domains. Hence the first token is w_s and its unique result chain reaches p_s after exactly m+1 steps, with no return to p_s afterwards. Thus l = m. The example λz a.a z already illustrates (5), with one arrow in the domain testing z.

### A six-token failure at every arity

An old nonleast postfixed set need not stay outside the least set after installation. Use an atom v,

    α = [B]v,          B = { [{α}][∅]v, [∅][{v}]v }.

Include the two suffixes. The core has six tokens, no arrow with result α and no result chain of length three. At B the two operands give v exactly when the first contains α or the second contains v.

Generate Tₙ = Wₙ(I;I,…,I) on Church numerals n ≥ 1. This uses an ordinary closed term T. Explicitly let j = λh.h I, k = λh u.h and put

    D₀ = λn d.n j d I d,      T = λn.D₀ n (n k (λl.l (D₀ n))).

At each numeral this reduces to the desired expression after suppressing the outer identity in D. Let succ be Church successor, one the first numeral, and put

    e = λr n a.a (T n) (r r (succ n) a),       R = e e,
    F = λx a.a x (R one a).

In the original completion no Tₙ has α. Otherwise (3) with F = I would give a core arrow ending at α. Nor can R · n · B have v at any positive numeral n. If it did, take minimal finite A ⊆ ⟦e⟧ supporting this for any such n, so v ∈ e · A · n · B. The first operand cannot supply α. Therefore the second would have to supply v.

This requires [A′][N][B′]v ∈ A with A′ ⊆ A, N inside the interpretation of the next numeral and B′ ⊆ B. Since the token is in ⟦e⟧, use the full next numeral and B to see A′ = A by minimality. The resulting dependency cycle would have to be in the core despite its three result steps. This is impossible. Thus (5) holds at α for this original graph, and α ∉ Σ since α ∉ ⟦I⟧.

Install (4) with S = {α}. The very same installation works for the identity operator, so Tₘ now has α. At B the stream gives v at m by the first argument and hence down to one by the second. In particular α ∈ f(∅) for the extended model. This happens for **every** m ≥ 1. The false implication here was from old postfixedness and old nonleastness to separation by this installation. It says nothing against other extensions.

## 6. Two infinite examples with different behaviour

Use the [five erasing calls](five-erasing-calls.md#1-rotation). For each row study the rotation G(t) = b b with b = B(t). Fixed classes correspond by T ↦ B(T) and X ↦ X X, and these maps preserve semantic equality. Write g(Z) for the semantic action of G and b for the interpretation of B with input Z.

### Row 3 hides all the differences

For B(t) = λy z.y (y K(y) t),

    b · A = κ(A · (A · κ(A) · Z)),        b · κ(b) · Z = b,
    g(Z) = b · b = κ(g(Z)).

For every A ⊆ b we have A · κ(A) · Z ⊆ A. Indeed b · κ(A) · Z is contained in A by the first formula. We show that for every Z,

    g(g(Z)) ⊆ {s | finitely many result steps from s lead to Σ}.               (6)

Every closed fixed solution of G contains Σ in its interpretation. Since g always gives a set invariant under κ, every such solution has exactly the interpretation on the right, even though [the β count is infinite](five-erasing-calls.md#3-all-powers-and-arbitrary-reductions).

**First extraction.** For s ∈ g(Z) all forward results stay in g(Z). Choose a minimal finite A ⊆ b with u ∈ b · A for **some** forward iterate u of s, including s itself. Thus o(u) ∈ A · (A · κ(A) · Z), with a witness p = [C]o(u) ∈ A and C ⊆ A · κ(A) · Z ⊆ A. Membership of p in b makes C eligible at the next iterate. So C = A and A = A · κ(A) · Z. Two result steps permute A, and every v ∈ A has

    d(v) ⊆ κ(A),           d(o(v)) ⊆ Z.

Since d(p) = A this gives o(A) ⊆ A. Thus one result step permutes A and A ⊆ Z. On the cycle of p every domain equals A. Indeed if v ∈ A has D = d(v) ⊆ A then v ∈ b gives

    o²(v) ∈ D · (D · κ(D) · Z).

Since D consists of cyclic tokens, the witness must be o(v), and d(o(v)) ⊆ D · κ(D) · Z ⊆ D. Start at p and go round its cycle. In particular s reaches a cycle with common domain A. If s was already cyclic, this is its own cycle.

**Second extraction.** For s ∈ g(g(Z)) the first set A is inside g(Z). Apply the same extraction at every v ∈ A with input Z. Each such v is cyclic, so its domain Aᵥ is permuted by the result, contains v and agrees with the domain at o(v). Since Aᵥ ⊆ κ(A), this gives Aᵥ ⊆ A. For each w ∈ Aᵥ, the extraction at v also gave d(w) ⊆ κ(Aᵥ). The extraction at w already shows its domain is permuted, so d(w) ⊆ Aᵥ. Thus A satisfies (1), proving (6). For Z containing Σ the inclusion in (6) is equality by monotonicity and κ-invariance.

The two applications in (6) can be necessary. Take a three-token core

    p = [A]p,     A = {p,s},      s = [E]s,     E = {s,e},       e = [{s}]s.

All three tokens are in ⟦I⟧. With Z = ⟦I⟧ we have E · κ(E) · Z = {s} and E · {s} = {s}, hence s ∈ b. Also A · κ(A) · Z = A and A · A = {p}, hence p ∈ b. Therefore p ∈ b · b. But e is noncyclic and cannot lie in Σ. By domain closure neither s nor p lies in Σ. The only result reached from p is p.

### Row 4 admits a separation

Here B(t) = λy z.y K(y) (y t), so b · A = κ(A · κ(A) · (A · Z)). Use the five-token core

    v = [∅]v,     q = [A]v,     p = [E]v,     A = {p,q},
    E = {e,h},    e = [∅]q,     h = [{v}]p.

We have q ∈ b for every Z. Indeed p ∈ A, E ⊆ κ(A), and the resulting v can take an empty domain next. Also p ∈ b exactly if v ∈ Z. The set E · κ(E) is {q} because v ∉ κ(E), and E · Z contains A exactly when it supplies p. Thus if v ∈ Z then A ⊆ b and v ∈ g(Z) by q.

Conversely if v ∈ g(Z), take a minimal finite A′ ⊆ b supporting v ∈ b · A′. There is [D][B]v ∈ A′ with D ⊆ κ(A′). Membership in b gives

    v ∈ D · κ(D) · (D · Z) ⊆ A′ · (D · Z),       D · Z ⊆ A′.

Consequently [A″]v ∈ A′ for A″ ⊆ A′ and minimality forces A″ = A′. Only q in this core has the form [A′]v ∈ A′. No new such cycle is created in the free completion. Hence A′ = A, forcing p ∈ b and v ∈ Z.

This equivalence persists after (4) for S = {v}. Its new arrow to v does not belong to its own domain. Since v ∉ Σ, it stays outside the least answer while entering the chosen Wₘ. In fact the Wₗ for positive l ≠ m still miss v. In (3) the other old arrows to v have domains ∅, A or E. No member of any of those domains reaches the corresponding arrow in two or more result steps. In particular h reaches p in just one step and then stays at v. Thus the new chain is forced and its length gives l = m. This separates infinitely many actual fixed classes by graph models alone.

## 7. The tagged list

[Test on #150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7868641022). Apply this to the unmodified [Meeting prefix §§1–2](meeting-prefix.md#1-a-tag-with-a-known-origin), using its symbols locally. This section uses the actual negative trials and the link between printed inputs there. Recall

    D = λr q.q J I I I (q J C K₁ I r (r r q)),
    P = D D Q,         B = B_D,          F = λx.B[x].

Here J = λu v.u v as in that note. The only tag in question is the displayed r. The other possible fixed class is S.

**The least answer is S.** For X = Wₘ(F;tags) write D′ for its first half, T = M t₁ … tₘ I M. Use

    X → F T → B[T] →* B[X]

as the path to the comparison, with identity on B[X] and on the old X in that term. Repeat this same path for the squares. In the early cuts, the first root test sees X, the next sees T, and all later ones again see T. Indeed T reduces to X by the prescribed head steps, and the next old payload can always be left at T. Before the first binder the two-operand stops of T have operator λk.k D′ or I, neither reducible to D. The steps from X have only one operand. Thus the finite negative trial works at any required length and the printed-input argument gives X =β S. By §4 this gives ⟦S⟧ = L in every graph model, without assuming separation.

**Changing the source of the tag.** We also need

    H = λr q.q J I I I (q J C K₁ I D (r r q)),           X = H H Q.

Then X =β S. We spell out why, since the early operands need not be literal copies of X. We have X →² R[X] for R[z] reducing to B[z] with z free, by the two traversals of Q. The displayed H is normal and differs from D. Also X has no normal form. For instance a normal form would have to be obtainable from B[X], where the divergent list persists under the outer head.

Here is a lifting fact. Suppose T[z] →* z or T[z] →* B[z], with a designated fresh z and X as just defined. A path T[X] →* P requires a path X →* P of no greater length. Initially mark the inserted X occurrences, using disjoint masks as in [the cut argument](return-components.md#2-exact-depth-at-the-starting-expression). Lift the path to T[z], dropping all work inside a mask. Whenever a contraction uses a mask as operator, include the whole application in the mask, retaining its argument on the lifted side. The lifted mask is then headed by z with at least one operand. Exterior steps still copy, erase and substitute into masks as whole subterms. A surviving mask with no operand represents a reduct of the original closed X using at most the given number of steps, since it has never absorbed an application.

At least one final mask must have no operand. Otherwise every z in the lifted endpoint is covered by an application headed by z with at least one operand. This property survives reduction, including for z's buried inside operands of a mask. But a common reduct on the other side retains either bare z or the single z as the operand of the old wrapper, never covered by such a head. A mask with no operand cannot occupy a normal subterm of P since X has no normal form. It cannot occupy D D either, since that makes the lifted endpoint z applied to an argument, incompatible with both z and B[z]. Only the whole P remains. This proves the fact.

In a shortest X →* P the first H H step is forced. The next application to Q must eventually fire, since its operator otherwise stays an abstraction. Move it first without increasing length. Q is normal and the intervening reductions in the body replay under substitution. The lifting fact applied to R[X] now contradicts shortest length. The two forced steps and open decoding to B[z] give the same identity comparison as before. Taking the early stops in that open path leaves an old payload T[z] →* z. At such a payload the head steps to z can be taken before touching X, and one repeats the same open decoding for the next cut. The lifting fact excludes every root hit. Thus the required negative trials exist and yield X =β S.

**Necessary domain.** Suppose ⟦P⟧ differs from L in some graph model. Take a minimal finite A ⊆ ⟦D⟧ with D · A · Q ⊈ L. Put E = A · A · Q. This is finite. The decoding of Q gives

    E ⊆ D · A · Q = ⟦Bₑ[x]⟧(e := A, x := E) ⊆ f(E).

Therefore E is postfixed and E ⊈ L. Every s ∈ E ∖ L has a witness [A′][C′]s ∈ A with A′ ⊆ A, C′ ⊆ ⟦Q⟧. Necessarily A′ = A, by minimality at D. On the other hand

    D · V · W ⊆ H · V · W       whenever V ⊆ ⟦D⟧, for every W.

Indeed enlarge just the tag occurrence of the first argument. So each of those witnesses belongs to ⟦H⟧. But A cannot be contained in ⟦H⟧ since then E ⊆ H · H · Q = L. There must be **another** token [V][W]u ∈ A ∖ ⟦H⟧ with V ⊈ ⟦D⟧. This uses saturation at the two abstractions of H. The token has to test D outside the domain of its actual recursive argument.

Finally every sufficiently long installation (4) for this E must put the whole finite E inside the new S. In fact each Wₘ is S by the explicit trial, so every positive length works. This does not pull the added memberships back to the old graph. Section 5 showed the danger of that step.

**Remaining question.** Can the additional demand on D be forced by a finite domain while keeping a token of E outside the interpretation of S? A positive answer for this schedule would prove P ≠β S by soundness and finish its two-class count. An equality in all graph models would still leave the β question open, as §6 illustrates.
