# Closed operations on a monoid with two idempotents

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836342288) · [Comparison order](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836698913) · [Finite tables](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836789439) · [Unrestricted test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836842376) · [Stream](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836943341) · [Checks](../reviews/delayed-names.md)

Can the delayed names of [Counting fixed points of products](finite-joins.md#5-exactly-two-idempotents-on-computable-names) give two fixed classes? We can realize the following set B of actual closed β-classes.

* B has a precomplete numbering. A closed multiplication on B is associative and commutative with identity 1, absorbing 0 ≠ 1 and **exactly two idempotents**. Every closed k-ary operation taking Bᵏ into B, with k positive, is a monomial there, including the constants. This holds on **all names**, even those for computations with unknown outcomes.
* Squaring fixes exactly 0,1 in B. **Any closed F fixing even one member of B and any second class has a closed injection of the entire closed β-quotient into fixed classes outside B.** This needs no preservation of B. In particular changing the behavior off B cannot repair the count.
* There is no closed retraction onto B. Even a finite test at any two distinct members and Ω fails. We also construct histories simultaneously protecting all the distinctions on B and extending all monoid congruences.

The embedding is computable on names. There is no closed injection of all closed β-classes into this B. It differs in that respect from the earlier implementation with an auxiliary pairing. The unrestricted exclusion uses the actual spelling of the labels. A different representation of the monoid on a retract and the [original spectrum](../research/problem.md) remain **open**.

All terms are finite. Equality means pure β and allows every divergent input. Keeping a local name free in a comparison requires open equality. A theory is an equivalence on closed terms containing β and compatible with application in both arguments. This suffices for all closed contexts by abstraction. These are ordinary arguments with separate focused checks.

## 1. A fixed point outside all classes missing a payload

Here is a test for arbitrary operators, before choosing B. Say W **misses M cofinally** if every reduct of W can reduce further to a term having no subterm that is a reduct of the closed M, even under binders. This is a class property in W by confluence. Allow any closed M, chosen separately for each W. Write A for the set of classes missing some M cofinally. For example every class with cofinally Ω-free representatives is in A, where Ω = (λx.x x)(λx.x x).

For closed F use D₁ = ⋂ₙ im Fⁿ and D₂ = ⋂ₙ Fⁿ(D₁) on closed classes. Every periodic point belongs to D₂. There is **one closed program S depending only on F** with the following properties.

1. F(S t) = S t at every closed t.
2. If H(S t) belongs to A for closed H,t, some H(Fᵏ z) with z free equals this answer openly.
3. If S fails to be injective modulo β, the conclusion in 2 holds at **every X in D₂ in place of S t**, in fact throughout Fᵖ(D₁) for one p from the collision. The eventual exponent may depend on the observation.

Hence if F fixes two distinct classes, **all** the S values lie outside A. If moreover F fixes any member of A, S is injective. Take H to be the identity in both statements. A fixed class is an observation even if no closed term can recognize membership in it. This upgrades the [A137 payload test](finite-sections.md#1-what-would-a-closed-representative-require) to an injection avoiding A. The following variant of the [seven-binder calculation](depth-observations.md#1-one-open-test) treats the nesting of arbitrary labels explicitly.

### A stream surviving changes inside its old entries

Use Scott zero o = λa b.a, the expanded constructor s(n) = λa b.b n and I = λu.u. Let E(n) be normal at free n and release each closed term **literally** at some arbitrarily large numeral. Enumerate syntax codes with repetition and use the [forward compiler](../formal/FrontierResearch/Generator.lean). One can guard each application U V recursively by n I (λw.I) U′ V′. The prefix returns I at every numeral. Removing all guards first and decoding the computed number realizes the specified forward reduction, even for nonnormal outputs.

    G = λg n.Ω E(n) (g g s(n))
    L₀ = G G o                         T(t) = Ω L₀ t.

Use the following finite grammar indexed by b, where b is an iterated constructor on o or a variable. U is arbitrary, including open terms. Bind fresh i.

    L(b) ::= G G b  |  Ω U L(s(b))  |  (λi.Ω U L(s(i))) b.

The grammar is preserved by reduction. In G only Ω stutters, the indices are normal, and contracting the pending binder substitutes b for i in the continuation. For b = o every stream so obtained can still produce any specified M permanently up to reduction. Consume pending binders down the right, reach G G at an actual numeral and expand to a sufficiently late print. Ω cannot erase the field or use it as a function. No condition on the old U's is needed.

### The call

Use closed normal R,Q decoding F, with R x Q = F x at free x, as in [Open stacks §1](open-stacks.md#1-the-terms). Write D for five unused binders and ā for the five operands a,I,I,I,I. Put

    V(a) = λv D h.h (v v ā R Q)           N(a,b) = V(a) V(b)
    P(x) = λD h.h x                        U(a) = N(a,a) ā R Q
    S(t) = U(T(t)).

A seed N(a,b) contracts to P(N(b,b) ā R Q). This equals P(U(b)) since the next unfolding discards all five operands. Thus U(a) = F(U(a)). Use only tags of form Ω L(o) t with t arbitrary. They include all reducts of T(t). The operand t is recoverable up to β by the rigid Ω head.

In these tags replacing a whole N by anything, including under pending binders, stays within the allowed form. In a stream the only possibilities are inside old U fields. Outside them the only redex operators have one or two initial binders, whereas V has seven. The same replacement in t is harmless. This point is important. Simply using a label containing M would allow a nested edit to damage M before the cut.

### Cutting a finite computation

Let W miss M cofinally. In a context equal to W with one or more indicated N(a,b), first advance both streams at every indicated site to secure M. The sites can be taken disjoint. In open applications take their tags free of local names. Join to W and continue to an endpoint missing every reduct of M.

Follow whole seeds. The halves reduce internally only in the tags. At a root step follow the successor N(b,b) with generation raised by one. Exterior steps transport the marks by substitution, copying or erasing as appropriate. A surviving seed would still have M up to reduction, so all are gone. Read a mark of generation j as P(F^{k−j} z) for k above all generations used and fresh z. At the root step the successor reading applied to ā R Q gives F^{k−j} z. Every other step preserves the reading up to β by congruence and substitution. Thus the same context equals W openly with each indicated seed replaced by P(Fᵏ z), for **all sufficiently large k**. This proves 2 by using the initial seed of S(t).

In particular in any such context the test of equality to W is unchanged on replacing a mixed seed by P(S(I)). Cut and fill z by S(I) for one implication. Conversely write P(S(I)) as N(T(I),T(I)) up to β, cut it and fill by U(b), which is fixed. The reasoning allows external free names in b.

### From a collision to arbitrary observations

Suppose S(t) = S(u) = Y with t ≠ u. In a common reduct follow each original seed separately. Opposite marks cannot coincide by recovery of t,u. Any proper overlap lies inside a tag, since the rest of a half contains no redex. For p greater than every generation read just the outermost marks in their union as P(F^{p−1−j} x) on the first side and P(F^{p−1−j} y) on the second. Call the result B(x,y) temporarily.

For equality to W in **every** context, B(x,Y) has the same test result as Fᵖ x. Indeed restore the outermost second marks by β. In comparison with the full first reading, only tags inside those restored seeds have changed. Both versions pass the mixed seed test just proved, including with x free. The stream grammar permits all the edits. External names are chosen fresh. The other axis B(Y,y) works identically.

Write X = Fᵖ q with q in D₁. If H X = W, both H B(q,Y) and H B(Y,q) equal W. Cut their Y inputs to Fᵏ z with k the same and large enough. Write q = Fᵏ v. The open expression H B(Fᵏ x,Fᵏ y) equals W when x alone or y alone is filled by v. By [perpendicularity for exact answers](depth-observations.md#2-which-predicates-work) it equals W openly. In detail, lift each reduction to a closed answer, leaving spines headed by the replaced name. At a common open reduct every y must be within an x spine and every x within a y spine. An outermost occurrence precludes this. Fill y by Y and use the first axis to obtain H(F^{p+k} x) = W openly. This proves 3.

The first cut also gives a simultaneous version of 2. If H(Fᵏ z) never becomes openly constant, start anywhere in the class of H(S t) and join back to the marked computation. There is at least one surviving seed, since otherwise the same reading would give open constancy. In **every** surviving seed advance the second tag to supply any prescribed finite menu of closed terms in separate stream cells. On every further path at least one mark must still survive. Its second tag contains that entire menu up to reduction. There is no fixed choice of which copy must survive.

## 2. Labels with literal numeral fields

Use a nonempty numbered set with computably enumerable (c.e.) equality on names and one c.e. binary operation, possibly partial, single valued modulo that equality. Take a total numbering, repeating an element if necessary. For natural numbers a,b,c use links of the following two kinds.

    A(ā)                  — A(b̄)       for equal names a,b
    C(d(a),d(b))          — A(c̄)       for a product row a · b = c
    A(x) = ⟨0,x⟩       C(x,y) = ⟨1,⟨x,y⟩⟩
    d(a) = J(A(ā))     V(x,y) = J(C(x,y)).

Here bars now denote Church numerals. Use literal Church pairs λu.u x y with fresh u. Use the [six and four binder generators](moving-stop.md#1-the-observations) to implement the list J, with normal guards. Where the packet constructor A is used, the set A from §1 will be identified explicitly. More explicitly write o for Church zero, s(t) = λu v.u (t u v) and use free p,q in

    G(t) = q p q a t
    H(t,x,v) = p p q a t (a x) v
    f = λp q a t y v.p p q a t (a E) ((p p q a (s(t)) y (G(s(t)))) v)
    g = λp q a t.H(s(t),D,G(s(t))) G(t)
    J(x) = λa.H(o,x,G(o))                after installing p=f, q=g.

The E,D in these generators are the two raw print programs with parameters p,q,t. Use a total computable schedule of links, with A(0) on both sides for filler. At free t a numerical selector applied to two branch arguments chooses either

    λw.A(n(t)),       λw.C(J(A(l(t))),J(A(r(t)))),

and takes one final ignored argument ⟨t,δ⟩ with distinct normal side tags δ. In these branches J uses **free p,q** and a fresh local a. In selector and numeral decoders guard applications by t I I as in [A123 §2](finite-without-return.md#2-normal-generators). At a free t the selector has variable head. No guard is needed on the literal constructors, including the occurrence of J. Thus both generators are normal. Substituting f,g and the unnormalized iterated s at an address gives the required literal d's with numeral programs in their A's. Use a selector computing the indicated projection on two fresh variables. Its head path selects that variable with no operands, since a spine at a free head cannot disappear. Until the selected branch uses w, the last argument survives. The branch then gives the actual pair abstraction directly.

For completeness here are the comparisons needed from the list construction.

* A front block of six head steps moves the old wrapper into a new first child and inserts E at the root. A back block of four steps appends a child containing D. Opposite choices give equality under J of the two ends of the link at that address. Common front steps reach any address.
* A join of J(x),J(y) gives a path from x to y through the raw programs, using links and comparisons whose common terms are **strict subterms** of the given endpoint. This is the [joint projection](ordered-links.md#2-actual-joins-including-unfinished-reductions) in the [six-step version](moving-stop.md#1-the-observations). To recall the path argument, match the two expansions including the one-operand stops by opening the pending tail binder and grafting the compared tails. Each level adds one print for each child on either side. In the common shape, pair corresponding payloads by the projected joins. Match the added prints in the two expansions by level, using a link or the same end. The two remaining old tokens are the ends of one path. Local variables can be kept free throughout.
* An application reduct of a raw program retains the last argument up to reduction by [exact weak head factorization](../research/claims/C019.md). Thus two pending programs meeting have the same address and side. A pair reduct is a reduct of the literal branch result. In particular its nested J's come with the actual numeral programs, before any work on them. This is the same distinction as in [A115](represented-actions.md#2-checking-all-comparisons).

For **any** list of these ground links define E to be the least equivalence on numbers containing the submitted equalities and identifying answers to any two submitted product rows with E-equivalent arguments. Then

    d(a) = d(b)    iff    a E b.                                         (1)

For necessity allow arbitrary written numeral programs convertible to the indicated numerals. Induct on the size of a common reduct. Give A its name modulo E and give each program the answer of its instruction modulo E. Along the path all assignments agree. A pending program can meet only one with its own assignment. At two exposed A's read the numeral. The tags distinguish A and C. At two exposed C's read both comparisons of nested d's in the smaller terms and use induction and the product rule for E. This proves necessity. Sufficiency follows from the actual links and congruence of V. Only the submitted rows are used, including when there are just finitely many.

Write B for the image of d. For an exhaustive schedule the original equality is recovered exactly, and V implements the given operation. In a comparison of V(X,Y) with a label the old C must reach a product program, giving X and Y both in B. Indeed a direct meeting with an A is impossible. Thus over a total product V(X,Y) ∈ B iff X,Y ∈ B.

### Why no other F works either

Every label belongs to A of §1. From a literal label make cofinal waves as in [A123](finite-without-return.md#cofinal-finite-forests). In each old field advance all its stages and terminals by whole blocks, normalize indices and reduce newly printed packets to the literal indicated tags, with every numeral program normalized. Newly created d's can be left unopened. In each old packet advance its previously present d fields the same way. These are finite trees of fields. Such a wave extends full development, since the old generators are normal, the only old exterior redexes are f f and g f, and previously present nested fields are developed too. Hence by the parallel triangle any reduct can be continued to a result of finitely many waves.

There is **no closed zero** in these results. A zero here has no abstraction reduct. Outside payloads the stage and tail spines contain the local a, except for initial prefixes such as f f, f f g, g f and g f g, all of which can reach a binder. The internal normal syntax contains no closed zero. Inspect pairs, numerals and then nested fields by induction. This proves the assertion, in particular for the literal Ω. By §1 any F with one fixed label and a different fixed class has the stated injection outside B. For this special case the unmodified [seven-binder test](depth-observations.md#2-which-predicates-work) would also apply by the arities of the redexes.

Even H Z ∈ B for any closed zero Z forces H z openly constant. Follow Z marks in a reduction to a cofinal result. All are gone and the exterior steps replay with a free name. This already forbids a retraction when B has two members, even by a map only required to fix those two and land in B at Ω. An injection of all closed classes into B by a closed program would likewise be impossible.

## 3. Freezing a finite presentation

A different protection will control **partial tables** in the next section. It also has a consequence for points well outside B. Arrange that all congruences on the numbered algebra extend to theories on closed terms, even with the following extra assignments.

There is a computable array of closed Yᵢⱼ with Yᵢⱼ f = f (Yᵢ,ⱼ₊₁ f) at a free f. At each i choose one closed Fᵢ and an arbitrary periodic history wᵢ for Fᵢ, so Fᵢ wᵢ,ⱼ₊₁ = wᵢⱼ and the sequence repeats from the start. Include all equations

    Yᵢⱼ Fᵢ = wᵢⱼ.                                                         (2)

Choose any equivalence on the numbered algebra compatible with the specified rows. Include the label equations it prescribes. In the generated theory the restriction to B is **exactly this equivalence**. In particular for identity operators the probes Yᵢ₀ I can simultaneously be equated to arbitrary terms, even terms mentioning the probes. Compare [A109](choice-orbits.md#1-one-array-for-different-operators), which protects detectable inequalities. Here no detection of inequality in the final algebra is needed.

Use a staged enumeration of the links, allowing extra stages and at least one filler per stage. Each finite stage has only finitely many names mentioned. After each batch, test a finite list of candidate proofs, eventually testing every candidate, of

    d(a) = d(b)                                                         (3)

from β, arbitrary additional finitely many ground label equations and finitely many equations (2). Require one literal Fᵢ and one coherent finite periodic list with checked β proofs of the whole cycle for each row i used by the script. Test only at stages h at least the largest position j used. Compute E of (1) for the **current finite links plus the additional ground label equations**. Include a,b when computing the finite closure and treat every unused number as a singleton.

On a first report of a proof with a,b different in E, append the additional label links and thereafter only filler. Stop admitting ordinary instructions. For the array use [the simultaneous waiting construction](equivariant-numberings.md#1-setting). A cell i,j tests through stage j. On no report it returns λf.f (Yᵢ,ⱼ₊₁ f). On seeing the first report at h it returns the constant function with value wᵢₕ, with an arbitrary default for rows unused in the report. The equations actually used are now true in β. Unfold each earlier cell to depth h and apply the cycle equalities. The extra label equations hold by the added links. Thus (3) holds in β, contradicting (1) for the stopped printer.

The self-reference uses one ordinary program index. From a proposed index compile the literal generators and array cells that query its stage computation. The program can construct those finite syntax codes before any proof checks. Use the recursion theorem for that program. Stage checks examine finite scripts on these codes, without evaluating the objects they mention. Computing an address requires only a finite simulation through enough stages to fill it. The enumeration can admit instructions by the finite stages of §4.

Consequently there is never a report. The open equations hold everywhere. Every extra restriction on B would have a finite proof with finite premises. At the testing stage the finite E lies inside the proposed congruence, giving the contradiction. Conversely each prescribed equation was imposed. This proves the extension assertion.

At an earlier stage we considered charging every later link more than the cost of a contradiction. Freezing avoids any assumption about how fast a β proof will appear. The stopped branch only has to realize **the finitely many given equations**. In particular it need not preserve precompleteness or product totality.

## 4. The monoid and a family of tests

Use the [delayed monoid](finite-joins.md#5-exactly-two-idempotents-on-computable-names) with extra letters. Names are finite commutative words, or a separate absorbing 0. The empty word is 1. A letter has at most one instruction equating it to a name. Draw edges from each instructed letter to the letters of that name. Equate every letter on a directed cycle to 0. Take the least monoid congruence with these equations. Ordinary letters run program i on i for their instruction, decoding outputs in the enlarged alphabet. Hence this numbering is precomplete. For each partial computation on names use an ordinary letter whose program ignores its input and runs that computation at the specified argument.

Each finite partial table gives exactly the free commutative monoid on its unspecified letters, with zero adjoined. Evaluate to 0 at every letter reaching a cycle or an explicit 0, then substitute the remaining definitions in the acyclic graph. These values satisfy the finite rules and are provably equal to their names under the rules. A finite proof in the full quotient only needs a finite partial table, including instruction witnesses for the cycles it uses. Thus 0 ≠ 1, the only unit is 1, the only idempotents are 0,1, and multiplication by a nonzero element cancels. Indeed for any proposed equality take one finite table witnessing it. An element nonzero in the limit has nonzero value there. Apply cancellation, length or freeness in this table. No product of nonzero elements can be zero. Permanently unspecified letters generate a free commutative submonoid.

### Making some of the letters independent

For each positive k take separate tuples gₙ of k distinct new letters, n ≥ 1, disjoint for different (k,n). For each name with syntax number j ≥ 0, once per k, watch for a finite path from one of its letters to any coordinate of a gₙ with n ≥ (j+1)², allowing length zero. Use a fixed fair order. At the first such event give all letters of that tuple the instruction 0 if still unspecified. Count the event even if they are already zero. The other instructions are unaffected. Equivalently run this test by enumeration of finite path witnesses interleaved with ordinary instructions. This is a computable schedule. A proof that a program halts is obtained by bounded simulation, even for programs computing facts about the schedule.

For each k at most ⌊√N⌋ tuples among the first N receive instructions. The remaining tuples are called surviving. A **nonzero** name of number j cannot have a path to any test letter with n ≥ (j+1)². A first event would have made that name zero, possibly via a different tuple. A zero name can be replaced by the separate symbol 0. Consequently for any fixed finite list of elements there are spellings whose values in **every finite partial table** omit the surviving letters of every sufficiently late tuple of this arity.

A simpler version with one permanent alphabet and no search would leave a gap. One name can lead to a sequence of definitions that uses every letter in a computable permanent list. Here the tests are computable, and the surviving sublist need not be.

## 5. Every closed operation on the labels

Apply §§2–3 to this monoid. Fix a closed k-ary term U. Consider its partial action on B, keeping exactly those tuples in Bᵏ at which its result is in B. Use names of the inputs and outputs and suppress d. If the domain includes **infinitely many distinct test tuples gₙ as elements of Bᵏ**, then on its entire domain

    U(x₁,…,xₖ) = c · x₁^a₁ ··· xₖ^aₖ                                   (4)

for some element c and nonnegative integers aᵢ. A zero exponent contributes 1, including at 0. This is a statement about one formula at all the hits. It does not assert membership in B elsewhere.

Only respect for all monoid congruences on the partial domain is needed. This follows for U by §3 and application congruence. In particular no algebraic form for the written program is assumed.

### One formula on any finite list of rows

Write the rows as (bⱼ,yⱼ), with bⱼ a k-tuple. All killed tuples give the same all-zero tuple. Choose a surviving test g in the domain late enough for the independence property of §4 for every bⱼ and yⱼ. Use their indicated spellings. Take an arbitrary name w for U(g). In the monoid congruence generated by equating the coordinates of g with bⱼ, we have w equivalent to yⱼ. This is a separate assertion for each j.

Take **one** finite partial table sufficient for all these proofs, including the witnesses for every underlying equality, while keeping the additional equations separate by row. In the free monoid with zero of this table, w evaluates to

    c · g₁^a₁ ··· gₖ^aₖ

with c using none of these k letters, allowing c = 0. Here subscripts denote coordinates of the chosen test. The bⱼ and yⱼ also use none of these letters after evaluation. For each proof substitute the evaluated bⱼ for g in the free monoid, fixing all other generators. Every premise of that proof becomes true. This gives (4) on the whole finite list with the same c and exponents after passing to the full quotient. We have not substituted into infinitely many instructions or presumed that g can be assigned arbitrarily in the limiting graph.

### One formula everywhere

Choose two distinct surviving tests g,h at which U takes values in B. A zero value forces the coefficient of any interpolant through it to be zero by absence of zero divisors. Hence all hits then have value zero. Otherwise for two formulas c x^a and d x^b through the tests, multiply the opposite equalities and cancel cd to get

    g^a h^b = g^b h^a.

The 2k letters are free, so a = b, and cancellation gives c = d. Interpolating these same two rows together with any other row proves (4).

In particular every total closed operation on the labels is of this form. Conversely all such formulas are closed operations there by V and the constants d(c). On the totality promise one can even find a formula effectively. Read the coefficient by searching for a label at the all-unit tuple. For an independent permanent letter p, for instance the ordinary letter for an explicitly divergent program, search for exponents passing the tests with p in one coordinate and 1 elsewhere. When the coefficient is nonzero the powers of p and cancellation give uniqueness. In the zero case the search can return any vector. No test for being nonzero is required.

### A two-point exception without the test hypothesis

One can simultaneously give each pair of members a closed program swapping just those two, with **no other inputs landing in B**. This is an optional extension of the presentation. In particular the swap of 0 and 1 is a partial action with no monomial interpolating even its two hits.

Add a third tag C′(m,X) = ⟨2,⟨m,X⟩⟩ and use one further literal branch at each end, identical in format to the binary one except for its tag and a numeral decoder in its first field. For each ordered pair of name numbers u,v with numerical pair code m print

    C′(m̄,d(u)) — A(v̄),           C′(m̄,d(v)) — A(ū).

In (1) a match at C′ requires the same numerical code. Then any equivalence respecting the compared inputs already respects the answers. This holds for a finite prefix with even one of the two links present. Thus (1), the clean waves and the stopped comparison all persist. The first meeting with a program on a path to a label forces the input into the specified pair. This gives the assertion for the closed program x ↦ J(C′(m̄,x)). In contrast to this partial operation, a monomial taking 0 to 1 would be constantly 1.

## 6. Counts and what is still missing

Among closed operations B → B the fixed counts are exactly **one, two and countably infinite**.

* Constant c fixes only c.
* For exponent one the unit coefficient gives the identity. All other coefficients give only 0 by cancellation.
* For exponent a ≥ 2 every nonzero fixed element x must satisfy c x^{a−1} = 1. Thus x = c = 1. Zero always works.

The monomial property also forbids a closed pairing B² → B injective in the ordered pair. Ignoring a coordinate cannot work. With positive exponents a,b compare (pᵇ,1) with (1,pᵃ). In particular the additional pairing from the earlier construction cannot be retained. The impossibility of a retraction needed none of this rigidity.

For a closed F with **all** fixed points in B, the unrestricted count is exactly one, since one point exists and two would give the injection of §1 outside B. For the literal squaring term the restricted count is two, the unrestricted count countably infinite. The same holds of **every** closed extension of squaring. More generally every closed F fixing 0 and 1 has that unrestricted count. There is no assumption that any proposed extra class normalizes.

A new realization on a retract as in [the product reduction](finite-joins.md#2-from-finitely-many-idempotents-to-every-count) would therefore need much more than a correct table. In particular no observation separating 0 and 1 could miss even one payload cofinally at either of these points. Can one assign classes to **raw** inputs retaining arbitrary persistent payloads while keeping 0 and 1 distinct? The finite presentation argument uses raw names whose equality reduces to equality of numerals at an exposed A. For arbitrary input terms a new β equality can invalidate a proposed finite assignment. Nothing in the freezing argument decides such an equality.
