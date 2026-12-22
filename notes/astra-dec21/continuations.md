# Which fixed points come from a productive presentation?

22 December 2026 · [A123](../finite-without-return.md) · [Earlier presentation and array theorem](presentations.md) · [Issue 151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930959501)

## Results

Use exactly the normal A123 generators. Throughout each argument the closed operator J is fixed. Terms are finite and equality means β-convertibility, except where a reduction or a literal form is specified. We do not use η. A closed presentation G satisfies G v = J v at every closed v. A listed class contains a printed Pₖ or Qₖ. A productive p(f) has only f free and belongs to a set in which each member is β-equal to f n for a member n of the set. This is the Live condition.

* An unlisted J-fixed class has at most one β-class of presentations at which it is the value of a productive program. In the earlier array, each presentation can therefore supply at most one cell across *all* rows and labels, even if the program can vary. The effective row bound needs the promise on its input and may depend on the syntax.
* An unlisted fixed solution can also have **no** productive presentation, even with a forward fixedness certificate. Section 4 gives a single explicit operator satisfying both hypotheses of the array theorem and exhibiting this obstruction. It has infinitely many fixed classes.
* For every normal A123 operator the continuation family in §3 gives a separate alternative. If even one member is unlisted, all closed β-classes inject into unlisted fixed classes avoiding every productive presentation at once. Finite exhaustion therefore forces every such continuation to be listed.

These are ordinary proofs. Independent adversarial reviews addressed §§1–2 and §§3–4 separately. The [checks](#checks-and-limits) cover named dependencies. No step derives the full classification of fixed classes.

## 1. An unlisted productive answer determines its presentation

**Theorem.** For any A123 J and presentations G,D, let X be unlisted and J-fixed. If

    p[G/f] = X = q[D/f]

for any two productive programs, then G = D. There is no assumption on Z, finite count, a particular family of presentations or a particular choice program. Consequently if X has one productive representation, the presentations representing X productively are exactly the β-class of that presentation. The reverse implication uses the same program and congruence.

**Proof.** By the input lemma, reduce G,D to literal λx.B(x), λx.C(x) where B and C are abstractions displaying finished forests. Every output has one literal bare slot. Every other slot takes only listed values at any closed input. The original programs stay Live. Installation of each reduced operator preserves its answer by congruence.

For arbitrary open a,b admitting possibly different closings to X, suppose

    B(a) →* r ←* C(b).

Select bare a. The [strict projection](presentations.md#two-different-uses-of-a-join) gives a join with an original right payload or an actual newly printed term below size(r). Close a to X and fill any unused variables arbitrarily. This same substitution closes b, whose extra positions are listed at *every* closing. A listed partner is impossible. So a and b join at y with size(y) < size(r). Keep this exact y.

**Exposing the open head.** If a has no abstraction reduct, some reduct has shape h t₁ … tₖ with h a free variable and k possibly zero. Indeed a closing of a reaches an abstraction, since X = J X. Lift a weak-head path of that closing until it reaches an abstraction already present or demands an open head. The first alternative contradicts the assumption. See [Expose.projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/formal/FrontierResearch/UniformViews/Expose.lean#L38-L54).

Now send h to λu₁ … uₖ.w with w fresh. One may send *all* old names to this same term. Call this new open substitution σ. Then aσ = w, hence bσ = w by the join. Substituting into the output equality gives B(w) = C(w). Abstract w, obtaining the two literal operators equal by β alone. No inference from agreement at closed inputs is used.

Thus if G and D differ, a has an abstraction reduct. By confluence so does b. This is precisely Split, using the original y. Equivalently one can run the open-head argument separately for b. The closing substitutions and σ have different jobs. In particular we never require both original closings to work simultaneously.

X has a binder reduct by fixedness. For Back, G v = X gives J v = J X. The A123 kernel and unlistedness give v = X. The same holds for D. Apply [Descent.separate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/formal/FrontierResearch/FixedTraces/Descent.lean#L151-L161) to contradict the two productive answers if G and D differ. This proves uniqueness.

The file [Unique.lean](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930920235) checks precisely the implication from the smaller open join, Back, a binder for X, Live and the two answers to equality of literal operators. It uses [Put.outSub](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/formal/FrontierResearch/FixedTraces/Put.lean#L61-L65). The input lemma and the passage to the hypotheses of this test are ordinary arguments. The syntactic projection check below covers the stage and tail cases separately. Only the closing of a to X is needed to rule out a listed partner.

**Application.** In the notation of the [uniform array](presentations.md#uniform-avoidance-after-a-threshold), put D(n,q) = A n̄ U q. For an arbitrary presentation G, there exists a productive p with p[G/f] = H′ n̄ q **if and only if G = D(n,q)**. Necessity follows by uniqueness, using p on one side and Y f on the other. Sufficiency uses Y f and congruence. Hence two such hits for the same G would give equal D's, then equal Y answers, hence identical labels by injectivity. This proves the one-label bound, including within a single row.

One can instead prove injectivity directly on operators. Compare the bodies of two reduced D's at a fresh variable w. Their common original G★ slots cancel from the ungrounded multiset, and all newly printed but untagged slots are closed. Each tag is ungrounded at w. Any positive number of tags forces a matching tag on the other side. The tag lemma at w recovers the pair label. Increasing multiplicities are still useful to compute a threshold for an arbitrary G.

## 2. Uniformity and effectiveness

**Quantifier order.** Fix the literal A123 classifier with its effective prints, the pointwise Y and one particular G★ with Y G★ unlisted. Define R = λr t.L(r r t) and Z(v) = R R v with that same L throughout. Assume Z constant on closed inputs. There is a single closed H′ and a single partial algorithm b on syntax, defined on every promised G, such that

    for every presentation G, every n ≥ b(G), every closed q and every Live p,
    H′ n̄ q ≠ p[G/f].

No oracle for the promise, β-inequality or constancy of Z is needed. A and U are fixed before G,n,q,p are chosen. No new G★ or Z may be chosen at different rows.

**Input and projection checks.** Use Y G★ itself for the unlisted reply in the clean-zero argument. The bounded waiting code need only store a numeral for that finite syntax. Its permanently failing stages have no proper closed zero, as required by the [specified wait](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9080c1098a6fda54fb3b8ee77c96bab4b57fadb0/notes/binder-return.md#L54-L64). Cofinality, marking under binders, and the signed count are the ordinary [A123 §§2-3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/notes/finite-without-return.md#L15-L74) arguments. A marker cannot enter a normal helper or supply a binder. If G x reaches the output binder, weak-head factorization must first consume x at λy.b reached from closed G. Renaming y to x allows exactly the suffix under the binder of G. The indicator for each link component is legitimate. In particular the unlisted clean zero is a singleton β-class within the link equivalence. The unique bare position and the always-listed extras follow by cancellation. Distinguish the link equivalence from an application congruence.

The strict join argument includes four incomplete application stops, the pending λ after the fourth contraction and the three-step G-tail split. Both displayed roots have the same literal starting index. Use the actual successor orbit for new raw prints. A pending tail name is fresh for the payloads and closed indices. Opening that binder keeps the node count of its body. In the formal check the new name can be identified with the old one after projection, since the two selected operands omit it, and renaming preserves node counts. A tail consisting solely of the new name cannot meet the application on the other side. In the G-tail comparison every early stop has immediate operator still able to reach a binder by confluence, unlike a stage. With the first three steps done, the two children reduce separately. Project at the *given* common reduct. A newly exposed print is its actual raw spelling at a closed index convertible to the designated numeral. It need only be β-equal to the designated end. A directed join from a different chosen representative of that end does not follow. The separate multiset calculation may finish the join by cofinality. It must not change the endpoint in the size argument.

**The fixed data.** Comparing Z(I) and Z(K) at a least join gives a listed class M. The pre-binder stops retain those unequal normal arguments. At the binder the strict projection would otherwise give a smaller join. Find k and side by positive proof search Z(I) = Pₖ or Qₖ. The row construction only needs this one equality together with the assumed closed constancy. The chosen G★ template, its payload count π★, k and side are fixed finite data. The front insertion preserves every old slot once. For a tail insertion continue at the terminal generator of the *same* level, not inside the new child. Both cases add precisely mₙ = π★ + 1 + n copies with underlying class M. Earlier extra positions are closed.

**Numerical evaluation.** Aₙ is closed syntax abstracting u,q,x before evaluation. Write dₙ = Interpret.encode (Factor.compile Aₙ) and eₙ = EnumData.rank (EnumData.code dₙ). This is an effective operation on n. It does not take a code for q. A Church numeral e iterating the nextWord realizer on lit z supplies lit (word e). Decode and use Interpret.read. The result at eₙ is β-equal to Aₙ, even for syntax lacking normal forms. [Reader.lean](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930920235) checks this bridge including a normal open enumerator. Ordinary numeral representability supplies the program n ↦ eₙ. [Array.lean](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930920235) also checks application of decoded syntax to arbitrary closed arguments. The proof uses β equality to the literal template, never a claim that the interpreter reduces to that exact text. In particular it uses no η rule.

**One wait.** Dovetail finite proofs for all indices, all closed q texts, both sides and all printed indices, using the literal text Y (A n̄ U q). This enumerates even q containing the final U. The program writes its syntax without running the search. If there is a hit, U = λq x.I. Under the input binder all added tags now equal Z(I), so the hit operator is β-equal to G★ itself. This would list Y G★. Consequently U has no abstraction reduct. All cells miss the list. Each D(n,q) acts as J on closed inputs by closed constancy of Z, so the pointwise law at D(n,q) gives J-fixedness. Productivity is [Peel.ofFixed](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/formal/FrontierResearch/ClosedChoices/Peel.lean#L39-L40) followed by [Family.ok](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/formal/FrontierResearch/FixedTraces/Family.lean#L42-L49).

**Both comparisons.** With unequal labels on opposite sides, the first multiplicity exceeds the number of original G★ slots on the right, independently of its index. If a is ungrounded, every Z(U ⟨n̄,q⟩ a) is ungrounded. Even if the tag coincides with an original payload, its multiplicity forces a right tag to agree. By the draft's minimal tag join the two labels agree. Church-pair projections recover numerals and arbitrary closed second arguments, even zeros, without evaluating them. For the reverse implication equal labels give equal cells by congruence. Against a single G its finitely many original positions cannot supply more than π(G) copies of *any* ungrounded class. Finishing the common forest creates only closed prints. Hence mₙ > π(G) suffices for all q,p at once. The original open join and closed preimage argument give the stated Split and Back in each use. The argument in §1 is an independent way to discharge Split.

**Simpler effective bound.** Enumerate reductions of G until seeing a literal λx.λa finished forest with one payload syntactically x and all payloads independent of a. This is a decidable syntactic check using the fixed normal helpers and exact numerals. It terminates by the input lemma. Any such witness works by the count on all closings. Take b(G) = π(G), the number of its original positions. No need to compute which extras are grounded. The same search works for G★. At equality of operators one can even use mₙ + 1 ≤ π(G) as a necessary condition, counting the bare variable as well as the tags at the open input w. All bounds here are conservative.

**Two sharp limits on computability.**

1. No algorithm total on all closed syntax can provide a valid bound on all promised presentations. Otherwise choose a fixed q₀ and diagonally construct G = A (numeral for b(code G) + 1) U q₀, with the addition performed on numbers. The right side proves G is a presentation and gives a hit at its forbidden row via Y f. For the diagonal, let a total operation d on closed syntax return the syntax on the right. Form a closed program T which at numeral e evaluates the text d(code(Tₑ ē)), with Tₑ the term coded by e or a fixed default. Put G literally equal to T applied to the numeral for code(T). This uses only the reader and numerical computation.
2. Even a partial algorithm defined on every promised G cannot give a β-invariant bound on its promise. Fix n,q₀ and vary t over all closed terms. A n̄ t q₀ is always a presentation. If b is invariant, t ↦ b(A n̄ t q₀) is a total β-invariant computation on closed texts. It must be constant. Otherwise use the preceding diagonal to return v when the computed value equals that at u, and u otherwise, with distinct values at u,v. At t = λq x.I the bound is b(G★). At t = U it is therefore the same. Take n larger than this bound to contradict the hit via Y f. Thus the syntactic promise in the draft matters.

## 3. A fixedness certificate outside every presentation

Stay with any fixed A123 J. Write F = f₀ f₀ g₀ and G₀ = g₀ f₀ g₀ 0̄ in the scope of the common outer binder a. Use literal insertion

    L(x) = λa.F 0̄ (a x) G₀,       H(p) = λa.F 0̄ (p a) G₀.
    C = λs t v.v H(s s t),       P(t) = C C t,       X(t) = H(P(t)).

Here H denotes the continuation construction. All inserted terms avoid capture. The variable a in p a is bound by design. This adapts the different recursive position from [A133 §7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/notes/bare-seed.md#L209-L241) to A123 and to *all* presentations. For each closed t,

    P(t) a → (λt v.v H(C C t)) t a → (λv.v X(t)) a → a X(t).
    X(t) →* L(X(t)) ← J X(t).

**Theorem.** If X(t) is unlisted, it misses every productive specialization at every presentation of J.

**Whole payload projection.** Track the whole operand P(t) a on the left in the strict projection. Each five-step block treats its fourth operand as inert syntax and carries it once to the first child. It never uses that operand as an operator. At visible stops project the entire operand instead of stripping a. At the pending binder the existing operand is weakened under a fresh tail name. Opening that binder keeps a distinct. The stage and tail induction is otherwise unchanged. A comparison with any reduced presentation output B(y) at a closed y therefore gives a strictly smaller join of P(t) a with a M, with M an original payload or a raw print. A weak-head prefix ending before the third step in the display still has an application or a binder as immediate operator. The restricted suffix preserves that shape. Only the last stop can meet a M. Strip a at the exact endpoint. This gives a join of X(t) and M smaller than the original join. Both terms below a are closed at the source. If X(t) is unlisted, only the bare y is possible.

**Descent on the other side.** Suppose some productive p at some G gives X(t). Fix a reduced G = λx.B(x). Minimize a common reduct r of X(t) and productive specializations p[G/f] over all p at this reduced G. The endpoint must be a binder since X(t) is one. By Live.peel, p weak-head reduces to f p′ with p′ productive. After substitution the path continues by one head contraction to B(p′[G/f]), a literal binder. By [Canonical.through](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/035ddde76467804d0f2853a3f99fce4d6f773ea5/formal/FrontierResearch/Canonical.lean#L20-L34) this binder reduces to the very same r. The preceding projection gives a smaller join of X(t) with p′[G/f], impossible. [Array.lean](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930920235) checks this last descent conditional on the displayed smaller-join property Direct.

**Separation.** If X(t) is unlisted and X(t) = X(u), minimize the endpoint for this pair. Whole payload projection must match P(t) a with P(u) a. The first two weak-head stops have application operators with last operand t or u, so meeting there gives t = u. The third stops have binder operators. Open at the same v and strip v to get a smaller join of X(t) with X(u). The last stops both have operator a and give the same contradiction. Mixed operator shapes cannot meet. Thus equality forces t = u.

**Extension.** Even one unlisted X(t★) gives one closed injection of every closed β-class into unlisted J-fixed classes avoiding *all* productive presentations at once. Let a numerical wait W search for any printed hit by X(W q) over closed q. Return λq.t★ if successful. A hit would then list X(t★). Thus W has no abstraction reduct and all X(W q) are unlisted. The preceding separation gives W q = W r on an equality, and the zero head then gives q = r. Congruence proves the reverse. This extension needs neither constant Z nor a pre-existing pointwise choice. The original array cannot itself miss the union since every cell uses a presentation. This is a distinction between the two constructions, even for the same J.

## 4. A single explicit A123 instance with both phenomena

We answer [the earlier question](presentations.md#remaining-question) negatively without a finiteness hypothesis, even under the assumptions of the uniform theorem. This section chooses one member of the A123 family. All comparisons use that single J.

### Normal finite definitions

Choose N(t) normal on its sole free variable t such that N(n̄) runs through every closed β-class. The ordinary A123 protection and enumeration suffice. [Reader.lean](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930920235) proves such an open enumerator with a computable index for every closed text. Let I = λx.x. For free e form

    Eₑ(t) = t I I e e I N(t),       Dₑ(t) = t I I e e I I.

Use these in the literal normal A123 auxiliaries fₑ,gₑ with free e and a. For clarity write s(t) = λb w.b (t b w). The literal definitions are

    fₑ = λf g t y z.f f g t (a Eₑ(t)) ((f f g s(t) y (g f g s(t))) z)
    gₑ = λf g t.(f f g s(t) (a Dₑ(t)) (g f g s(t))) (g f g t).

Define, with the occurrences of a in fₑ and gₑ bound here,

    T(e,i) = λr u a.i fₑ fₑ gₑ 0̄ (a (r r u)) (i gₑ fₑ gₑ 0̄)
    V      = λe i v.i T(e,i) T(e,i) v.

This definition is acyclic. T(e,i) was written with variables before V was formed. Every application in V has variable head. The eventual E_V(t),D_V(t) still have variable head t, with normal V as an operand. Thus f_V,g_V are normal on a. Take precisely the A123 operator J = λx.L(x) with these two auxiliaries and printed pairs E_V(k̄),D_V(k̄). The J at this line is the sole operator used below.

Set T₀ = T(V,I) and W(v) = T₀ T₀ v. Contract the two identity guards inside T₀ to obtain literally R = λr u.L(r r u), so W(v) = Z(v) for the *specified* Z. Write

    L⁺(x) = λa.I f_V f_V g_V 0̄ (a x) (I g_V f_V g_V 0̄).

Then W(v) reaches the first binder L⁺(W(v)) by two head steps. This reduces to L(W(v)), so W(v) is J-fixed.

### Actual raw ends and constancy

Let u be any closed index convertible to a Church numeral, including an unnormalized successor expression. For q = N(u) or q = I the raw end has a weak-head path

    u I I V V I q →* V V I q →* I T₀ T₀ q → T₀ T₀ q →* L⁺(W(q)).

For the first segment use u I I h = h at fresh h. Factor a reduction to h. The head prefix must reach h itself, because a below-head suffix preserves the spine. Substitute V for h and append the remaining arguments. This establishes the literal path even for nonnormal u. No reduction of q is needed. The last display gives the first exposed binder. Each earlier head stop has last argument q and immediate operator β-equal to T₀ T₀. Before the application to q the operator reaches λv.I T₀ T₀ v. This is β-equal to T₀ T₀ by unfolding the latter to its actual abstraction and contracting inside the former. No η is used. After consuming q the displayed pending stops have that same operator class.

All printed terms are J-fixed since they equal W(q). Link realization gives J(E_V(k̄)) = J(D_V(k̄)), so E_V(k̄) = D_V(k̄) = W(I) by fixedness. As N(k̄) covers all closed classes, Z is constant on closed arguments. The kernel theorem gives injectivity of J because every printed pair agrees in β.

### Strict projection with two extra identities

For comparison against L⁺(y) allow an initial extra head I on the right stage and on its terminal tail generator. Before the step I f_V → f_V the stage still ends with a y and its tail. It is another visible application stop. Afterwards all ordinary stage rules hold, allowing the still decorated old tail. Before I g_V → g_V the immediate operator of the tail can reach a binder, just as at every early G stop. After this one step the ordinary tail rules apply. The identity prefix adds precisely one visible stop at the corresponding head. There is no preliminary advancement of the common reduct. So strict projection works against L⁺(y), returning y or an actual raw print at a closed index, and applies to the whole selected operand in §3 as well.

### All continuation points are unlisted

Fix t. Suppose X(t) is listed. Minimize a common endpoint of X(t) with *any* member of the following set of literal terms.

    W(v) for all closed v, and E_V(u), D_V(u) for all closed u convertible to numerals.

The endpoint is a binder. Every rival reaches L⁺(W(q)) as its first weak-head binder for some closed q, hence that exact binder reduces to the endpoint. Project the whole P(t) a as in §3. It meets a W(q) or a M for a freshly printed raw M. Stripping the exposed a gives a smaller join with a member of the same set, impossible. Including the raw spellings here prevents an illicit size-preserving replacement by convertible terms.

Thus q ↦ X(q) is itself a closed injection of all closed β-classes into unlisted fixed points outside every productive presentation.

### An unlisted ordinary choice also exists

Put Δ = λr.L(r r) and B = Δ Δ. This is Curry's pointwise fixed point combinator at G★ = J, by reducing under the two copies of its binder. We have B → L(B).

If B is listed, minimize its join with any rival in the preceding set. If the endpoint is an application, B retains an operator reducing from Δ. Every application reduct of a rival has immediate operator β-equal to T₀ T₀ by the head-stop calculation and exact factorization. Thus Δ = T₀ T₀. Apply both to Ω. It follows that

    J(Ω Ω) = W(Ω) = J(W(Ω)).

Injectivity of J would give Ω Ω = W(Ω), impossible because the latter reaches an abstraction and the former cannot. If the endpoint is a binder, it is reached from L(B) and L⁺(W(q)). The bare projection again gives a smaller join with the same set of rivals. Hence B is unlisted.

We have now checked both hypotheses of the array theorem for this J. Nevertheless X(I) has a literal forward fixedness certificate and cannot be Y G for any pointwise Y at any presentation G. Indeed it is outside all productive p[G/f]. This refutes the proposed unrestricted representation step. It does not refute a statement conditioned on finite count.

## 5. Scope, evidence and next question

The full problem and the case of several listed fixed classes remain open. Under finite count the draft excludes every unlisted pointwise choice at every presentation. Section 3 independently excludes an unlisted X(t). These tests still leave an arbitrary unlisted fixed point with neither witness, and a Live program known to be fixed only at its own presentation. Section 4 obstructs universal representation. It gives no finite example. The array construction only needs Live and fixedness throughout the varying presentations. The next question is whether, under finite count, an unlisted X must admit either a Live program producing X at one presentation and a fixed answer at every presentation, or a continuation witness of §3. A proof that simply identifies the two kinds of witnesses would fail by §3. Replacing a forward fixedness certificate by a productive presentation without further hypotheses is not valid.

## Checks and limits

The [interpreter and descent inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7930920235) and
[strict projection input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7931431624) give standalone commands,
SHA-256 values and the exact code. They passed on Lean 4.33.1 with the
imports of main b93cc68, also present on this branch. Reader treats
the normal open enumerator. Array and Unique check conditional descent
and uniqueness. The projection input checks the actual common index,
the allowed stage and tail grammar, the strict whole and bare joins,
and the two optional identity prefixes. Its syntactic list consists
of prints along the specified successor orbit. The semantic use of
the list, the input lemma, the specific continuation stops, the waits
and the entire example have no end-to-end Lean check.

For a separate bounded control run from the repository root

    python3.12 -B experiments/astra-dec21/blocks.py

The [script](../../experiments/astra-dec21/blocks.py) passed under Python
3.12.5 and 3.9.6. SHA-256 is
`a993755ca44956f08660e456b63b2af69457c74cf78ee04bc3f8473202bff95e`.
It uses two sample
normal N shapes, six labels per shape including Ω, six numeral levels in
three spellings, both prints and both head variants. Each run checks
36 raw prints and 36 front and tail pairs. The maximum tested prefix is
23 steps. These examples check literal contractions and pending shapes.
Surjectivity of the enumerator is a separate argument. The controls do
not establish inequivalence.

**Review boundary.** A fixedness certificate X = J X does yield a route
from X to a finished forest. First join X with J X, then use cofinality
on the J side. This corrects the objection that such a route might be
absent. This argument supplies no literal residual of the original X at the
chosen payload. The descent in §3 instead uses its specific open continuation.
To extend the argument to all unlisted fixed classes under finite
exhaustion one still needs to force such a descent or produce some
other unlisted witness. Several listed fixed classes are a separate
obstacle.
