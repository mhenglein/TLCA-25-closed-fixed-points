# Which hidden changes to a fixedness proof can be interpolated?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843214728) · [First example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843286191) · [Finite record](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843325956) · [Hidden example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843395633) · [Extra wrapper and endpoint test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843625178) · [Review and checks](../reviews/encoded-arguments.md)

Consider an application and the binder it calls in a β-proof of fixedness. Suppose that we can change the call and binder together while preserving the proof. Even if **both sites also survive** at the common endpoint, precisely two β-distinct fixed points can result, counting **all simultaneous changes of this kind to all components** of the proof. The operator in the example is injective. Its outputs all reduce forever at the root, without even a permanently pending argument to inspect. Its full fixed set, in contrast, admits an injection of all closed β-classes.

The number two can be any positive finite number. More generally a finite record of open head requests gives the exact division between changes that can be connected by a parameter obeying the call law, and changes that cannot. Each record has a computable normal representative. Even on records with the **same decoder arity**, any computably enumerable equivalence of records is possible as equality of the resulting fixed classes. On the other hand two β-distinct answers **within one record** give a computable infinite sequence of distinct closed fixed classes, whatever the operator.

This answers a question left by [proof components](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8564dbc28ead9e2fd843c99afc90bceb4b24d95c/notes/proof-components.md#6-two-controls) about changing hidden sites. It rules out an inference of infinitude **within one proof family** from two different answers alone. It leaves open whether two such answers, without any restriction on the record, always imply global infinitude. The results are ordinary proofs. The [Lean test](../experiments/captured-arguments/encoded_lean.py) covers the injection and root activity in the example. [TLCA 25](../research/problem.md) remains open.

## 1. The changes being counted

Use finite λ-terms, pure β, up to renaming of binders. Use = for β-equality unless literal syntax is specified. For a closed operator F take a proof

    X →* R ←* F X

with closed X. Use a vertex for each application and binder in X, putting the same vertices on the X on the right. Use vertex 0 for F and its application. In both reductions retain the vertices under copying. Unite the vertices of each contracted application and binder. At the common endpoint unite corresponding vertices. Use no vertices for variables. The resulting connected components give the following reconstructions, from [the component argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8564dbc28ead9e2fd843c99afc90bceb4b24d95c/notes/proof-components.md#1-what-can-be-changed).

Keep the operations in component 0, called ground. In each other component choose arbitrary closed D,E satisfying

    D (E f) a = f a       openly at fresh f,a.                         (1)

Translate its application M N to D M′ N′ and its binder λx.M to E (λx.M′). Translate all components simultaneously, using original variables and avoiding capture. The prime denotes translation. It commutes with substitution by induction. Hence (1) replays each contracted redex up to β, including when nested in another translated operation. The two translated endpoints are identical. Every translated X is therefore fixed by the same F. Arbitrary closed terms, duplication, erasure and divergence elsewhere in the proof cause no restriction.

There is one harmless redundancy. Put

    d = λp q.D p q,      e = λf.E (λx.f x).                             (2)

For a legal choice the pair d,e is again legal. Replacing D,E by d,e in any translation changes nothing up to β. Both applications supply two arguments, and E always receives an actual abstraction. Thus the η-shaped extra binder in (2) contracts away **by β** on the arguments used there. Applying (2) twice gives the same pair modulo β. Call (2) the effective pair. Our records are taken on effective pairs. We will also use the raw version of the record on a pair before this operation.

## 2. A finite record and its exact meaning

Here is the raw test on legal d,e. Read the computation d (e f) a to the normal form f a. Read f with one operand, then that operand to a with no operands. Keep the open head requests to d and e in order, including repeats, as follows.

* An address starts at d or e. Its further letters go into the body at a binder, or to the j-th argument of an open variable head. Locally number the binders by de Bruijn indices. Each address has a canonical open scope, regardless of the number of times it is consulted.
* To read a closure at such an address, first run weak head reduction **before** substituting for its free local names. The answer is either a binder or a variable with its index and number of operands. Record the address and just this answer. Do not count the internal β-steps. At a binder consume a frame and enter its body with an extended environment. At a variable add the operand closures to the front of the argument list in written order, then look up the variable. These closures are at the indicated child addresses with the environment from the request. Entering the initial argument e f first pushes f and starts at e. The two free names f,a are the only possible exterior displays.
* Neither a binder with no frame nor an unexpected display is a success. All visits to a given address have the same reply. A variable of positive arity is read as one reply including the entire spine. No free name is inspected as data.

**Justification.** By confluence, normality of f a and (1) there is a reduction to f a. Weak-head factorization gives a finite head computation to f with one argument, which itself has a finite head computation to a. In the ordinary machine with unshared closures, a request runs an initial piece of this computation, holding the local names rigid and putting the pending frames aside. It stops just before using the first input binding or consuming an exterior frame. Until then the open computation is unchanged by the bindings or lower stack. This also follows by substituting the environment into each weak head contraction. Divergence in one such open request would give divergence before the required head. Frozen local binders may be stored and passed as data. A transition to a variable's binding need not itself consume a β-step. Between successive contractions an application descent uses finite syntax, and a jump between already allocated environments goes to an older one. There cannot be an infinite sequence of such jumps without a new allocation. Equivalently, exposing a finite open spine in a request only groups the corresponding pushes and lookup. Thus both head computations and the record are finite.

For β-equal open subterms, confluence and persistence of the displayed binder or variable spine give identical replies where either is defined. Their corresponding children are β-equal in the open scope. Induction along requests shows the entire record is β-invariant on legal pairs. This claim concerns the **open** code of the two terms. It does not assert preservation of an operand's written origin through a conversion of the running program.

### Interpolation

A parameter family here consists of two closed terms of one argument satisfying (1) together at **every closed parameter**. Several components may vary with that same parameter. Interpolation asks whether the endpoints occur at two parameter values, up to componentwise β. Use effective endpoints when asking about effective choices.

**Raw test.** Two legal pairs interpolate if and only if their raw records agree. Even finite chains of such interpolations have exactly these same classes.

For sufficiency, a record specifies a finite tree for each input. First expose its requested root by open reduction. Recursively expose the required children, reducing under binders when needed. A repeated request only reads the one address. Every prefix is requested before using a child. This gives a simultaneous finite reduct, with a hole at each maximal unrequested subtree, retaining the local scope. The two records give identical trees outside the holes. If the two remaining subterms in one hole are U,V, insert p U V there with the parameter p fresh. Do so even under local binders. At K=λv w.v and K′=λv w.w this gives the two reducts by β. With p free, or any other fillings in the same scopes, every request still succeeds with the same answer. All operands discarded on the successful computation may be arbitrary. The equation holds even openly in p.

For necessity, take Ω=(λv.v v)(λv.v v). At Ω the family gives a legal pair. In each finite open head exposure of its record, treat copies of the supplied Ω as marked. None can be entered as the operator to be evaluated, even with no further operands. Doing so would loop. All head steps therefore replay with the parameter free and at every other value. The still unevaluated children carry the marks into subsequent requests. Induction gives exactly the same record at every parameter. This uses the particular self-loop and a finite success test. It makes no inference from observational equivalence to β-equality.

Consequently the test **after (2)** is exact for interpolating effective choices. For sufficiency use the raw construction on the two effective pairs, then apply (2) again if desired. Necessity follows by taking (2) throughout the family. For tuples the test is componentwise. A single selector p suffices for all components. Nothing here asserts interpolation of the original unwrapped pairs at exactly the same raw syntax.

### Consequences at finite count

If two reconstructions with the same tuple of records give β-inequivalent fixed points, the interpolating codes give a closed term Y taking only fixed values and with Y K ≠ Y K′. This gives a **computable sequence** of pairwise inequivalent closed fixed points. Recall the [simultaneous search](repeated-arguments.md#6-simultaneous-escaping-inputs). By effective self-reference make one waiting program W search all i<j for a β-proof that Y(W ī)=Y(W j̄), using distinct normal Church numerals. On the first success return a closed numeral test separating that very pair by K and K′. The search can enumerate finite proofs using its own syntax by the recursion theorem and the λ-calculus interpreter. A success contradicts its own proof, so the displayed sequence works. This argument does not require deciding any negative β-test.

Hence if there are finitely many fixed classes, all answers of each tuple agree. The same implication holds whenever a partial computable β-invariant classifier distinguishes all fixed classes and halts there. Its composite with any such Y is total on closed terms, hence constant by the same waiting argument with a test switching between the two distinct outputs.

Moreover the set of attainable effective records is **decidable**, with normal representatives. Check finite addresses, scopes, replies and consistency, and fill every hole with I=λv.v in the two trees. This gives two closed normal forms. For an attainable record these satisfy (1) by replay. Their effective record is the required one. In detail, in the exposed trees put p U I at each omitted subtree U. The sufficiency argument, or induction through the original record, shows directly that this family satisfies (1) at every p. This gives a legal family before any appeal to necessity. Apply (2) to it. By necessity the resulting record is constant, and by idempotence its first end has the given record. To test an arbitrary proposal, form these two normal terms, apply (2) and run just the proposed record, rejecting any disagreement including too many or too few requests, or failure to finish at f a. This is a bounded test on the candidate. Normalize the two wrappers in (2) **separately** on the candidate normal inputs. Each terminates. The first term only supplies fresh variables. The second replaces a bound name by λx.f x, so any newly created redex there has a variable as the resulting head. The request interpreter subsequently reads normal subtrees. Only the fixed outside instructions between requests remain. In particular we do **not** try to normalize the composite d (e f) a before reading it. Even normal inputs may give a divergent composite. Stop on requesting one more address than prescribed, including repeated addresses. Between requests the only exterior instructions are starting e f, reaching f once with one pending argument and reaching a. A repeated exterior f instead of the final a rejects immediately. Also test the raw normal inputs for legality, by replay of the proposed record on them. An attainable record passes both tests. Conversely success supplies the representative. Thus in a finite fixed set the exact answer for a given reconstruction is already obtained using just these normal codes. This conclusion alone puts no bound on the number of records required.

## 3. A single proof with any prescribed equivalence of records

Let A be any computably enumerable equivalence on attainable effective records. The records may for instance be numbered in increasing order of finite code. There is a closed β-injection F and a single fixedness proof such that the classes of **all** §1 reconstructions are in exact correspondence with the A-classes. Only one component affects the answer. The full count of fixed points of F is infinite.

### Many records at arity one

For each k≥0 use

    Dₖ = λz a.z (λh u.h a I … I (U h u)),
    Eₖ = λf v.v (λa b₁ … bₖ c.f a) (V f v).

There are k copies of I. Take arbitrary closed U,V, including Ω. The argument u is discarded, as is the final argument to h, and (1) holds. Equations (2) here give the same terms by β. At open z,a the arity of the head z is one for every k. But the call of h is read with k+2 arguments, and the supplied function has k+2 binders before f a. These give distinct records. The two arbitrary pieces, even though they use local variables, are never read. Thus there is a computable infinite list of different records at the same arity.

One can use any desired c.e. equivalence just on this sequence by extending to all records. For example, recognize this list by checking k up to the size of the record including its binder visits. Send the other records to the index 0 and pull back the equivalence. Thus any positive finite count m is attained already at arity one, using index modulo m. It is also possible to enumerate all attainable records in order and use any c.e. equivalence on those indices.

### The list inside one field

Use the Church tuple ⟨x₁,…,xⱼ⟩=λs.s x₁ … xⱼ. In particular P(x)=λs.s x. There is a closed unary term C with

    C ⟨d,e⟩ = C ⟨d′,e′⟩   iff   record(d,e) A record(d′,e′)             (3)

on effective legal pairs, using the raw test on the displayed effective representatives.

Here is the exact use of [C021](../research/claims/C021.md). Dovetail enumeration of all legal closed choices by positive β-proofs of (1), effective pairing by (2), computation of their records, and enumeration of A. Print as links all pairs of the indicated tuples whose records are A-related, including pairs in a single record. Supply the list classifier with this total computable list. For example at stage k use a bounded dovetail with a selected output index, filling unused entries by the self-link at ⟨J,J⟩, J=λp q.p q. Use Church numeral zero, successor for the index, and two disjoint effective inputs for the sides, for instance tₖ=⟨k̄,K⟩ and d₀(tₖ)=⟨k̄,K′⟩. A closed interpreter on the resulting syntax codes produces the printed closed terms up to β, even for divergent terms. One implementation uses bracket abstraction to finite SKI trees, then folds a Church encoding of the tree with the actual S,K,I and application. This uses only representability of total computable functions on numerals, with a finite constructor encoding of the result.

By C021 the kernel is exactly connectivity using the links and β. A β-equality of tuples implies componentwise β-equality by selectors, preserving records. Hence such paths cannot cross A-classes. Conversely each desired pair has its own link. No test **in the λ-calculus on a received argument** for syntax, legality or non-equality has been used. Even when A has just two classes, (3) is about equality of terms. It need not produce a Boolean.

### The operator, seed and actual join

Write applications to the left. Define

    I = λv.v,         J = λp q.p q,           G = λg u.g g u,
    B(c) = G G c,     L = λl t i g r.g g ⟨l,t,i,g,l l t i g r⟩,
    T = λw b.P(C ⟨λp q.w p q, λf.b f⟩),
    S_T(v) = L L T I G (P(v)),
    F_T = λx.B(⟨L,T,I,G,x⟩),
    X = (λt i w b.L L (w (b i) t) i G (t w b)) T I J J.

Symbols on the right denote literal syntax with closed constants expanded. Keep the indicated application to C intact. Here T carries one extra P compared with the first [hidden sketch](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843395633). This makes the endpoint cases particularly direct.

Use this proof for X and F_T X. In **both copies** take four setup contractions. Next reduce w (b i) t, now J (J I) T, using two contractions of the first J, two of the second J and one of I. In the last argument reduce T J J by two contractions. Under the displayed binders of its pair reduce the first J on p,q by two steps and the second J on f by one. Each copy has now reached S_T(C ⟨J,J⟩). On the left unfold L by five head steps. On the right contract F_T once. Both ends are literally

    G G ⟨L,T,I,G,S_T(C ⟨J,J⟩)⟩.                                      (4)

There are 19 steps on the left and 15 on the right. None inspect C. In particular no list link and no supposition of a common history inferred from the final recipient is part of this proof.

### The components

The four outer setup applications and their binders give four disjoint two-site components. Each fires on both sides, and none of these eight vertices survives. Inspect the other vertices as follows.

* The four fields L,T,I,G of (4) on the left match ground syntax on the right. This grounds the entire **second** written L in the setup body and all of T,I,G, including C. Their copies reached by any route retain those colors. In the fifth field the recursive application spine made by the first L matches the spine of the right X after setup. Its leftmost l is filled by the second L and matches the right first L. Thus the whole first L and that spine are ground too.
* The two applications in λp q.w p q are in T. They ground the two binders of the first J. The application in λf.b f grounds the first binder of the second J. The application inside the second J calls I in the calculation returning T. It is therefore ground. The three setup-body applications w (b i), its application to t, and b i are now ground by their calls. The two applications in t w b call ground binders of T.
* The remaining application inside the first J calls the remaining second binder of the second J during the calculation returning T. Neither is connected to any other vertex. In the last argument each survives once and matches itself at (4). This gives exactly one more component, with both an actual call and surviving syntax.

For arbitrary simultaneous choices the four setup pairs cancel by (1). In the last component with choice D,E the two J's become

    w₀ = λp q.D p q,          b₀ = λf.E (λq.f q).

Thus w₀ (b₀ I) T = I T = T by (1). In the last argument T w₀ b₀ yields P(C ⟨d,e⟩), for exactly (2). All possible reconstructed answers are therefore

    S_T(C ⟨d,e⟩).                                                      (5)

Conversely every effective legal pair occurs by choosing its original D,E there. No extra choices arise from the internal syntax of the enumerator, or from any other applications or binders.

## 4. All joins of the hidden terms

We give the endpoint proof for any closed T, including terms unrelated to the list. A term is root-active here if **every reduct can reach a root redex**. The weak head orbit of B(c) alternates between G G c and (λu.G G u) c. By exact weak-head factorization, every finite reduct is an application, its operand a reduct of c and its left part reducible to an abstraction. For the latter assertion, either the weak head operator is already an abstraction or it is G G with an abstraction reduct. Use confluence with the reductions inside that operator. The application therefore reaches a root redex. In particular the bottom argument is consumed repeatedly and no argument stays permanently pending. Contracting F_T x takes one head step to this form, and a reduct retaining its initial root redex also suffices. This proves root activity for F_T x. By confluence it passes to every β-equal S_T(v) when x=S_T(v), using

    S_T(v) →⁵ B(⟨L,T,I,G,S_T(v)⟩) ← F_T (S_T(v)).                     (6)

In a common reduct of B(⟨L,T,I,G,x⟩) and B(⟨L,U,I,G,y⟩), the last fields give a strictly smaller common reduct of x,y. Indeed the tuple head and number of arguments persist, and a reduction under its binder on the weakened closed last field is the weakening of a reduction on that field. Weakening preserves node count and reflects equality. This proves F_T x = F_U y ⇒ x = y.

For a reduct of S_T(v) factor into a weak head prefix and reductions in the exposed body or spine arguments. If the fifth step has not fired, the final operand is still a reduct of P(v), hence P(v′) for v →* v′. If it has fired, the final operand is a reduct of the five-field tuple in (6). These cases are disjoint for literal endpoints, since one and five arguments to a bound variable cannot agree. Thus in a common reduct of S_T(v) and S_U(w) the two pending readings give a common reduct of v,w. Two exposed readings give a strictly smaller common reduct of the original two S terms. Induction on the common reduct's size proves v=w. The converse for T=U follows by congruence.

The hidden terms are therefore distinct for β-inequivalent payloads while even their root-active observations agree. By (3) and (5) this proves the claimed exact count, with no normality restriction on T or either payload. Formula (6) at **arbitrary** v is at the same time a closed injection λv.S_T(v) of the entire closed β-quotient into the fixed classes, including classes not prescribed by the reconstruction count when that count is finite.

## 5. A boundary for using the result

Two distant records can encode any c.e. partition even if there is no visible site to test and the decoder always uses the same arity on the records in question. For example take an infinite c.e. equivalence without a computable infinite transversal, as constructed in [Finite tables §8](repeated-arguments.md). There cannot even be a computable sequence of pairwise inequivalent **outputs in the reconstruction range**. Otherwise use positive search for a β-proof matching each output with the effective normal representative of some record. This gives a computable forbidden transversal. The injections for the full operator are unaffected.

A different proof of fixedness can change the conclusion completely. In the example take the representative S_T(v) itself and proof (6). Its payload is copied once, matched to itself and never called. In fact the formula still holds with a free variable for v. Thus interpolation over the entire fixed set is easy even if it is impossible through legal codes of the first proof. This shows exactly where a further argument must enter. With finitely many fixed classes, variation across records is the only possible kind of variation of (1) at each proof. Can distinct answers across records always be separated in a proof that allows variation **within** a record, possibly after changing the representative? The follow-up [isolation test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843884795) asks in particular if such variation must pass through one of the given answers. Even a proof of global infinitude from variation across records would require another argument to produce any variation from two arbitrary fixed classes.
