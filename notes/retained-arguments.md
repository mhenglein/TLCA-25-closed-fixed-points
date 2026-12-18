# Retaining patterns of arguments

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828921318) · [Passing the state](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829140642) · [Patterns](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829251372) · [Example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829496474) · [Arity test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829595961) · [Review and checks](../reviews/retained-arguments.md)

A state variable may occur everywhere, but always with at least two operands. Or one may be able to use y solely by passing it the first selector. We give a sufficient condition for a closed operation with finitely many fixed classes to have such a property after **one uniform number of steps on a free input**. If that conclusion fails, one closed λ-term injects all closed β-classes into the fixed classes. There is a test using just a single input in §5.

[Section 6](#6-all-closed-answers-and-all-erasure-tests-agree) gives an injection where even *all closed answers* and *all contextual tests for losing a variable* agree. The difference used to certify infinitude there concerns passing a single state without supplying it an operand. [Section 7](#7-why-the-holes-are-independent) shows how one extra equality requirement would lead back to the original problem.

This extends [the omitted-argument method](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/erasing-arguments.md#3-simultaneous-equations-with-arguments). A retained expression may expose a binder, duplicate inputs, demand a computed argument and share a prefix with another retained expression. We use only β on finite terms. All substitutions avoid capture. In particular, the notation eᵣ(x) below is an actual term, with no η rule.

## 1. Statement and grammar

Let B be a closed system on finitely many rows. Row i has a list s of distinct formal arguments, its **state**. The list is local to the row. Use empty lists as well. B outputs rows with at least the indicated number of leading abstractions, **openly**, with the unknown rows free. Call these long rows. We may use literal outer abstractions in B. A row with no arguments is always long. Count closed fixed tuples componentwise modulo β. Equivalently pack the rows as λk.k X₁ … Xₘ and read them with the selectors. A fixed or periodic term of the resulting packed system belongs to its image and so is such a tuple.

For each row give a finite list of patterns, possibly empty. A pattern begins with a state variable applied to a specified finite list of subtrees, possibly empty. Each subtree is

* a hole,
* an abstraction with one such subtree for its body, or
* a variable applied to a list of such subtrees, using a state name or a binder **inside this pattern** enclosing that use.

Holes are independent and occur off the required heads and their left spines. For each pattern make a field U(s) by using one fresh parameter b per hole, supplying it with all local pattern binders enclosing that hole in order, and abstracting the parameters on the outside. For example with K = λx y.x and I = λx.x we can take

    s □,       y K □,       s (λv.v □) x,          y K,      y K I

giving respectively

    λb.s b,    λb.y K b,    λb.s (λv.v (b v)) x,   y K,      y K I.

Write Uᵢ(s) for the entire list of fields in row i, using juxtaposition for separate arguments. Set

    T(c)ᵢ = λs.cᵢ Uᵢ(s).

We say a tuple **belongs to T** if it is β-equal to T(c) with coefficients using only the permitted external parameters, never the local s. No longness is required of c. Its entries need not be recoverable. For example with the last two fields alone, λa b.b and λa b.a I give the same row.

**Assume B(T(c)) belongs to T openly**, that is, B(T(c)) = T(G(c)) for distinct fresh cᵢ and some tuple of expressions G in them. Then at least one of the following holds.

1. For some n≥1, Bⁿ(X) belongs to T openly at the tuple of free variables X.
2. One closed term injects the entire closed β-quotient into Fix(B).

The first test is a search for finite evidence. A success covers all complete backward histories and all periodic points. It does not in general identify their count with the count for G, because T need not cancel. Under finite fixed count the first conclusion is compulsory. Thus finding even one periodic point outside the indicated form suffices for the injection when the premise holds.

### Recognizing membership

Apply a long row to fresh s. Allow ordinary applications and abstractions and all ordinary variables **except the free state names**. Also allow a whole pattern with recursively allowed arguments in the holes, in the appropriate enlarged scopes. A parse chooses which pattern and which positions. In particular a longer spine can be licensed by a shorter pattern followed by ordinary application.

This grammar is closed under capture-free substitution of admitted expressions for ordinary variables, keeping the state fixed, by induction on a parse. Its required local heads are bound inside the same pattern. It is closed under reduction. A contraction wholly within required structure is impossible. Only the holes can reduce inside a pattern. At the boundary the root state head cannot supply an abstraction. An ordinary exterior redex uses the substitution assertion. A whole pattern occurrence can of course disappear, for example in (λq.I)(s K). The assertion concerns the existence of a parse of the resulting term.

Membership is exactly the existence of a reduct with such a parse. In one direction apply to s, contract the state binders and use the grammar for each field, following to a join. In the other direction abstract each recursively parsed hole argument over its local pattern binders, and apply the corresponding field to these arguments. Recurse on the parse with one formal variable per field, retaining ordinary surrounding binders. Replacing the formal variables by the fields gives the original expression up to β, including the hole arguments. Abstract the formal variables to make the coefficient. Finally abstracting over s recovers the row by β since it is long. With no patterns this is simultaneous omission. With just a name as pattern it permits unrestricted use of that name.

## 2. Recording computations

Write E(Y)ᵢ = λs.Yᵢ s and B′ = B ∘ E. This agrees with B on long inputs. Use

    bₚ(s) = λk.p(k s),             Pₚ(Z)ᵢ = λs.Zᵢ Uᵢ(s) bₚ(s).

We construct finite row expressions Lₚ satisfying, with p,Z free,

    Pₚ(Lₚ(Z)) = B′(Pₚ(Z)).                                              (1)

For the i-th row of B(T(c)) apply the output to its fresh state s. Write the j-th input as

    λt.Rⱼ[Uⱼ(t) | t].

A recording Rⱼ[V | D] has a visible list V and a hidden list D. Ordinary substitutions act on **both** lists. Keep two readings, recursively on the appropriate fields.

* The visible reading is cⱼ followed by the visible readings of V.
* The direct reading is Yⱼ followed by the direct readings of D.

They start the computation at B(T(c))ᵢ s and B′(Y)ᵢ s, respectively. Lift a reduction in the visible reading to a parsed expression, available by §1. A redex there uses ordinary syntax or lies inside a visible field. It cannot split a cⱼ spine or use a cⱼ as a binder. Perform exterior substitutions through the records. Keep the hidden fields of a record unchanged on a step strictly within its visible fields. The direct reading takes the corresponding steps or stays equal. At each record the direct readings of V are β-equal to Uⱼ applied to the direct D. Initially this is literal. It is preserved under substitution and under steps within visible fields by the direct reading rule. This argument also applies to records inside other records. At no point must a pattern at the **input** state t remain intact on substituting for t.

Next build Lₚ,ᵢ(Z) by abstracting over the row's list of formal field variables u and one new b. In the parsed visible result reconstruct its patterns using u as in §1. At a record use

    Zⱼ V* (λk.b (λs.k D′)),

where V* are its recursively translated visible fields. The D′ are the **direct** readings of D evaluated at Y = Pₚ(Z). The abstraction over s binds precisely the original free state names there, leaving all other enclosing names in scope. There are no free row-state names left in Lₚ,ᵢ. This construction is well defined because a cⱼ spine cannot be required structure. Its head is neither a state nor a pattern-bound name. A record can lie in a hole or ordinary syntax, and each of its visible arguments then has a parse. At shared operator prefixes use the one production actually chosen, never simultaneous replacements for all possible matches.

Substitute the actual Uᵢ(s) and bₚ(s). The last argument contracts to bₚ(D′). At records the result agrees with the direct reading by the field invariant, and at pattern occurrences by their reconstruction. This proves (1) after abstracting over s, using longness of the output. In the example B X = λs.X (λv.v R (X s)) with R=s(λq.q I) and U(s)=λb.s(λv.v(b v)), the new state actually consumes a field argument. R is recoverable as U(s)(λh.I). The [test](../experiments/captured-arguments/retained_check.py) checks both open identities for this example, including the nested call X s.

## 3. One specific solution and a cut

Use the [simultaneous construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/guarded-arguments.md#2-a-general-erasure-lemma) for Lₚ with fixed payload I. For selectors πⱼ set

    Dᵢ(v) = λr.Lₚ,ᵢ[ v v πⱼ r / Zⱼ ],
    V     = λv h.h D₁(v) … Dₘ(v),
    Zₚ,ᵢ  = V V πᵢ I,             Aₚ = Pₚ(Zₚ).

The displayed calls reduce to Lₚ(Zₚ) componentwise. By (1), Aₚ is B-fixed and long, also with p free. We cannot substitute an arbitrary solution of Lₚ into the cut below.

Let δ = λx.x x, Ω = δ δ. Suppose AΩ belongs to T. For each row apply to free s, using its body

    ZΩ,ᵢ Uᵢ(s) bΩ(s).

There is a path to a parsed expression. Continue by the following waves from the start, with only the indicated recursive calls and supplied p sites tracked.

A wave begins with a full parallel development. In each surviving marked call the redex of the two halves has fired. Finish the selector and payload contractions, marking the new calls for the next wave. More explicitly the marked terms at wave boundaries have the form V′ V″ πⱼ I, the halves being reducts of V. Under their outer binders the selector head and the arms' initial lambdas persist. In each arm the v v πₗ r applications have variable head, so exterior steps there can copy or erase them and reductions project with them replaced by row letters. The initial full development contracts the old redex of the two halves, leaving the applications to selector and payload. No step above that call uses a binder from it. Finishing inserts the developed **second** half in the two v positions of each retained child.

These waves overtake any given finite path. A first parallel step can continue to the full development by the triangle property. Push the remaining steps by the parallel diamond along this continuation and the extra finishing steps. This leaves at most one fewer steps to reach a reduct of the competing endpoint. Iterate. Thus for any sufficiently large common n, the n-th endpoints have parses by §1.

Read the surviving calls at that boundary as fresh row variables Xⱼ. Replace all the remaining **designated** Ω inputs for p by I, including those carried out of internal arms. This is a β-reading of

    P_I(L_Iⁿ(X)) = (B′)ⁿ(P_I(X)).                                       (2)

Indeed, in each wave read every old call by the corresponding row L_I applied to the next letters. A step within an Ω mark is skipped, and every exterior substitution still works on assigning I. This is valid also in the reductions of the arms establishing that projected reading. They need not be full developments after changing the marks. Induction through the n waves gives (2). This argument changes no unrelated Ω occurrences, and makes no claim that a new redex created at I also fired.

Both kinds of cut sites at the actual boundary are closed applications. The call ends at its literal payload I, before any free field or state arguments. Neither has a variable head or is an abstraction. They cannot occupy any required node, including a proper prefix of a required spine. A cut is thus in ordinary syntax or a hole, and both new fillings are admitted. Consequently (2) belongs to T. Every long Y is P_I(X) at

    Xᵢ = λu b.b (λs.Yᵢ s).

Indeed one obtains E(Y). Take Y=B(M) with M free, so no η-conversion is necessary. This gives conclusion 1 at power n+1. The proof of this direction even works with the indicated choice of n when some argument or field lists are empty.

## 4. When the cut is unavailable

Suppose a row of AΩ fails the membership test, and let H(p,s) denote its open body in §3. Protect **absence of a factorization**, not loss of an individual name. Choose W so that in the least λ-theory with the extra equation

    W = λt r.I                                                         (3)

there is still no equation H(Ω,s) = C Uᵢ(s) for any closed C. This is the [protected equation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) with a different enumerable bad event. For completeness, use Church numerals and stages

    D = λd c n.c I c n d,       Wₙ = D D Q n̄,       W = W₀.

Here Q is closed normal. Its program Q I q n̄ d checks by stage n for a finite equational proof as above. Return λt r.I on success and d d q applied to the next numeral otherwise. Supply the syntax of W to the test by the ordinary program recursion theorem, compiling the resulting numeral program to normal Q by putting a fresh head before each application and abstracting it. The bounded test is total. With q,d free the specified results are normal on numeral inputs, so conversion gives a forward path. Substitute Q,D in those positions. A first success would make (3) true in β, contradicting the choice of H. Thus Wₙ →* Wₙ₊₁ for all n.

The stages are cofinal because each step sequence begins by contracting the unique redex D D, hence extends the full development. W is a zero, meaning it has no abstraction reduct. No proper subterm of any stage is a closed zero. D D and D D Q can reach binders and all other proper pieces are normal. The left child of each stage can reach a binder.

Suppose H(W t,s) and H(W u,s) join for inequivalent closed t,u. Use marks on the specified W t and W u, independently on the two paths. Each occurrence is a zero, stays an application and keeps a reduct of its own argument. In particular the two kinds cannot coincide. They could nest. Advance the W parts of all outermost marks in their union to stages, tracking the marks along this common continuation. Opposite marks within one of these outermost marks now lie only in its label. Indeed they are closed zeros, and cannot equal the operator stage itself either, by its left child. The labels can be arbitrary terms, including terms with further copies of this program.

On the t side allow, besides the grammar of §1, a guarding application of a t mark to **one arbitrary operand**. This is allowed initially because s outside the fields occurs only in the operand of p in bₚ(s). This enlarged grammar persists by the same substitution argument. The guard's operator cannot consume its operand. Every guard has an actual designated mark as operator, regardless of other sites with the same syntax.

Replace all u marks by Ω. Projecting their path, omitting internal steps, gives a reduct of H(Ω,s). On the t side this replacement still leaves a parse with guards as follows.

* A u mark cannot be required pattern structure, since it is a closed application and has no variable head. If it covers a whole guard, the new Ω needs no production for a guard at all.
* At a remaining guard the W part of its operator is unchanged. Further operands belong to ordinary application nodes, with their own parses and guards. Indeed an outer t mark may have u marks only in its label. A t mark inside a u mark lies in the latter's label. Its guarding application cannot extend out through that right edge, so it cannot serve as a guard outside the replacement. Replacements inside a guarded operand are unrestricted.

Now erase the outermost remaining guards by (3), which works even with the changed labels. The result has an ordinary parse of §1. Reconstruction would give precisely the prohibited equation. This proves that t ↦ A_{W t} is a closed injection. The entire range is equivalent modulo the additional rule identifying all closed zeros, by changing the initial W t subterms alone. This is not an assertion of β-equality in that range.

## 5. One input can suffice

**Zero coefficients.** Suppose B takes one T(a) with closed zero coefficients to any member of T. Apply the resulting rows to fresh states, and mark just the aⱼ in the inputs. Pull the reduction to parsed endpoints back to their respective free cⱼ. The unresolved closed zero marks cannot be a required abstraction or a spine headed by a state or a locally bound name. Replacing them with ordinary variables preserves the parse, which gives the premise. Closedness matters here.

**Lower bounds on arity.** For each state x require at least r operands. Choose r separately per name and set

    eᵣ(U) = λv₁ … vᵣ.U v₁ … vᵣ.

Use the one field eᵣ(x) per state. A body is admitted exactly when there is a reduct with all indicated occurrences supplied these numbers of operands on their left spines. Call this saturation at the indicated arities. Equivalently the body equals its simultaneous substitution x ↦ eᵣ(x) by β. The substituted term is already saturated. Conversely, in a saturated reduct apply the substitution and contract at each occurrence using the first r available operands. This restores that reduct, even for nested occurrences. No other redex must be taken. The [Lean test](../experiments/captured-arguments/retained_lean.py) proves this equivalence, including reflection on restoring zero fillings in other positions.

**A consumed argument.** Here is another sufficient condition in the single-row, single-state case. Use one closed Y reaching an initial binder and some r≥0. For every possibly open U require the following.

1. After consumption of the first argument, Y U cannot reach a binder.
2. Every resulting reduct, including the immediate result of that consumption, contains a reduct of eᵣ(U) at a proper operand position. This means the right child of some application, possibly under extra binders with no capture. A reduction under the initial binder before using U is allowed.

These requirements hold at Y = λs.Ω (eᵣ(s)) (D s) with D arbitrary closed. Before consumption the entire eᵣ(U) need not be present. If B(Y) is r-saturated, then B(λs.c (eᵣ(s))) is r-saturated for **free** c. This gives the open premise at this arity. In fact the transfer works for any context with any prescribed minimum arities on its free external names.

Here are the details of the transfer. Follow the reduction to a saturated endpoint, marking Y. In parallel keep a second term in which the bare Y is replaced by λs.c (eᵣ(s)). A reduction inside a bare mark only advances the first reading. When the first argument is consumed absorb the result as one mark, saving both arguments U and U′ in their respective readings. The second reading becomes c (eᵣ(U′)). The actual mark is a reduct after consumption at U. Further internal steps merely advance this reduct. By condition 1 the mark cannot be the binder of another redex. Carry ordinary substitutions into the saved arguments too, preserving the relation by substitution. Thus the second term is reachable by forward steps. The two words “after consumption” matter for the argument about size below.

Induct on the size of the actual endpoint to reach a saturated spelling on the second side. Allow an arbitrary number of waiting outer operands at the root. Use one more in the left child of an application, none in the right child or under a binder. At a bare mark the replacement is independent of the external names under test. At an absorbed mark, condition 2 gives a **strictly smaller** saturated endpoint for eᵣ(U), with zero outside operands there. It is still saturated on removing the extra binders because the occurrence has no free use of them and the relevant external names are unchanged. Start with the corresponding eᵣ(U′), follow that smaller path with its saved marks, and apply the induction hypothesis. Now the required right input to c can be made saturated. This gives the conclusion, with no size comparison of the originally saved arguments. The Lean test also proves the transfer with the weaker hypothesis that some strictly smaller reduct of eᵣ(U) inherits all the required arities independently of the outside stack.

## 6. All closed answers and all erasure tests agree

Take J to be the literal [normal forest](finite-without-return.md#2-normal-generators) for a list joining all closed terms, for instance every closed term to I. Thus J identifies all closed inputs. Set

    B X = λs.Ω (J(Ω (λv.s v) (X s))),
    T(c) = λs.c (λv.s v),            G(c) = λu.Ω (J(Ω u (c u))).

Then B(T(c)) = T(G(c)) openly. There is a fixed point in T by taking a fixed point of G. For **all** closed X,s the application B X s gives the same value Ω (J I), independent of both inputs.

We need a further fact about this implementation of J. For any open M the term J(M) uses its initial payload only under a local head a in a M. Take the literal λa.B₀(M) in the notation of the cited construction. Replacing that entire initial application a M by a fresh letter, every reduct retains that letter. Indeed the complete forest advances move the original field into one next-level item. They remain cofinal with a free variable as field, by exactly the same full development and head completion as for a closed payload. A reduct without the letter could not continue to such a stage. In the actual term a remains bound by the outside abstraction. Hence any reduction projects on replacing the whole field by the letter, skipping internal steps. Some occurrence a M′ with M →* M′ therefore remains in every reduct. This reasoning never needs an open version of the closed list equivalence. It also appears in the [strict comparison for a tagged forest](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/one-eta-class.md#1-the-list).

In a positive open power Bⁿ z applied to free s, follow the innermost z s through the original fields. More explicitly choose the spelling with the n state substitutions already done, starting at z s and nesting the displayed Ω and J layers. Every reduct has that literal z s with s **bare**, by the field fact at each layer and the inert Ω operators. Therefore no such power belongs to T. The result gives a closed injection into Fix(B), even in one equivalence class modulo changes of closed zeros. None of this separates two outputs by applying them to different closed probes.

In fact take any expression C(y,a) with a distinguished external variable a, allowing other names and multiple copies of y. To **lose** a means to have a reduct without it. For every closed X,

    C(B X,a) loses a     iff     C(y,a) loses a.

The reverse direction is substitution. For the forward one choose the literal output abstraction, by confluence. Track bare and absorbed marks as in §5, restoring y and y U′ respectively. An absorbed mark is inert and retains a reduct of the actual U as a proper subterm. Indeed the original field remains, with a reduct of λv.U v inside it. As long as v is not consumed this contains a reduct of U. If v is consumed, a reduct of U has exposed a binder. Applying this binder to v under the enclosing λv gives that same abstraction up to renaming, so the whole resulting abstraction is itself a reduct of U. This is β alone, with v fresh. Internal steps of the original output before using U are covered by substituting U in those steps. Induct on the size of the a-free endpoint as before, this time needing only a proper subterm, with no requirement on a right edge. The argument also covers occurrences inside other saved arguments. Thus no such external erasure test distinguishes even two closed outputs. In §5 the stronger arity test with r=1 uses the actual right edge occupied by the abstraction λv.U v, not just the smaller subterm recovered here.

## 7. Why the holes are independent

Allowing a single hole to be used twice is a substantial change. Suppose a template theorem held with

    T(c) = λs.c (λv.s v v).

For any original F take K′ = λx y.y and use B X = λs.s (F(X K)) (F(X K′)). Then B(T(c)) = T(λu.u (F(c I))) openly. Every fixed point is a pair of F-fixed points, and conversely. A positive open power in T would give Fⁿ x = Fⁿ y at independent free variables by using the pair of x,y and the two projections. Thus with two fixed classes only the infinite branch could apply. Even just an infinite sequence in that branch for this single repeated hole would settle [Problem 25](../research/problem.md).

The lifting step does not extend. With p=Ω any Pₚ(Z) which is a pair has equal entries. To reach a fresh head s with two operands only the visible field λv.s v v can supply that s. The protected application cannot. Its two supplied operands from the visible field are reducts of the same argument. But B(Pₚ(Z)) with Z free is already a pair with entries F(Z I b) and F(Z I b′), for b = λk.Ω(k K) and b′ = λk.Ω(k K′). If F x needs x, the entries differ. In a join at least one fresh Z survives, since reductions project across the neutral inputs. Comparing the second operands of a Z spine forces b=b′, impossible. This rules out even (1) with p=Ω in this case. With independent holes we never merge two records with identical visible fields and different hidden states. See [the reduction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829692809) and [the failed lift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829718002).

This leaves two separate problems. The linear theorem requires an invariant family or a sufficient single-input test. Equality of arbitrary closed data also requires a restriction unavailable to these grammars. Recoloring two groups of occurrences of a free ordinary variable separately in a successful open parse changes neither its redexes nor required heads. The same recoloring can invalidate an equality.
