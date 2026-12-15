# Recovering one field at a time

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723756504) · [Rotation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723803925) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723868493) · [Four inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723910270) · [Systems](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723976169) · [Review](../reviews/extracted-fields.md)

**Results.** In any finite simultaneous system having just finitely many closed solutions, there is a uniform bound on paths of recoverable fields. Recovery includes reading an argument that is passed forever without inspection. A cycle gives infinitely many solutions, even with arbitrary other equations. For an individual operator a single proposed periodic point with a specified form forces a rotation to a system on two fields, accounting for **all** fixed and periodic classes. There are cases where one field can be dropped, even when it is a persistent universal generator. Dropping a field just because two proposed solutions agree on it can change the fixed set in both directions.

These are ordinary proofs in finite untyped λβ, including nonnormal terms. Write = for β-conversion. The [unrestricted count](../research/problem.md) remains open.

## 1. Four inputs

A row is a term in variables z₁,…,zₖ with k positive. Closed tuples are lists of k closed terms, compared componentwise. Fix **any** closed tuple S. Write I = λx.x, Ω = (λx.x x)(λx.x x), and let t₀,t₁ be Ω, Ω I. Write Δt for k copies of t. Use the four assignments to two lists of variables x,y

    (Δt₀,S),   (Δt₁,S),   (S,Δt₀),   (S,Δt₁).                          (1)

A column of four closed answers is available if a single term in x,y gives those values on (1). This property depends on S. Columns are closed under any term operation applied pointwise. The following column

    t₀, t₁, t₀, t₁                                                    (2)

is unavailable. Indeed an open L(v) giving tᵢ at tᵢ for both i reduces to v. Join the answer at t₀ to t₀, which reduces only to itself. Follow the marked input. It cannot provide a binder. Its only possible surviving position is the whole answer. If it disappears the same path gives t₀ at t₁, impossible. Thus a program for (2) reduces to v both on (Δv,S) and on (S,Δv). Take its weak head path with both variable lists free.
It cannot diverge or reach a binder, since these outcomes persist on both substitutions. If it reaches xᵢ with arguments, (Δv,S) retains those arguments at head v, impossible. With none, (S,Δv) gives the closed Sᵢ, also impossible. Use the other axis for a y head.

### The recovery rule

Say one row A recovers a row B if for every S and every four closed tuples vᵢ, availability of the column A(vᵢ) implies availability of B(vᵢ). The representing program has 2k variables and must work on all four assignments. It requires no closed inverse. It is transitive. In particular a closed operation applied to A recovers its result, and separately recovered columns can be used together.

Here is a sufficient test. Use the [machine and stack entries](long-arguments.md#1-a-configuration-preserved-by-conversion). In a root segment a push at slot s has s frames pending before the push. Record its operator, operand and all pending arguments in order from the top, inlining environments. For a completed push let L be its length, h its relative height and t the visit number of the push starting at one.

For **each** integer b ≥ 0 choose a closed observer H, possibly the identity, such that H(A(z)) with the z variables free runs forever without accessing them. Choose a completed push with L > 2·4²ᵇ (the exponent is 2b). Require one closed decoder of its ordered record which also works at every push in this window in the same open run.

* The push is completed and its slot s is the same.
* Its length and visit number are each within a factor 4²ᵇ of the corresponding originals, and its height is within 2b.
* Working means that applying the decoder to the entries returns B(z) up to β **openly**.

The decoder and the selected call may depend on b. Both numerical comparisons use inclusive endpoints. There is no bound on decoding time. One can ignore the timing tests by requiring the decoder on the whole slot.

**Proof of the test.** Let M(x,y) give A(vᵢ) at (1). Take b to bound the four finite conversion lengths. Applying H by an application outside each term uses the same bound, so the order of choices is valid. The run of H(A(vᵢ)) in all four cases has exactly the common open trace, with the tuple substituted in the records.

H(M(x,y)) also runs forever with both lists free. A binder would persist. If it reached an x variable with p pending arguments, the first two assignments would have exactly p and p+1 permanently pending arguments. Indeed Ω consumes all its own pushes and none already pending. This contradicts [preservation of permanent pushes](divergent-cost.md#completed-intervals) and the common trace on the other side. A y variable fails by the last two assignments. Thus the run and its records specialize as before. No property of S is assumed.

Transfer the selected push through the first conversion to the common M trace. Transfer that one push back through **each** conversion. All transfers survive by [the length bound](long-arguments.md#1-a-configuration-preserved-by-conversion). They preserve slot, entry classes and the stated windows. For the visit number, apply the factor-four bound to the prefix through the retained push. Applying the decoder to the record in the open M trace therefore gives a single new term producing B(vᵢ) on all four assignments. This proves recovery.

For example with D = λd p q.d d p q, the row

    C(A,B) = D D A B

recovers **both** A and B. After the initial identity observer call, at slots one and zero the stored operands are always A and B respectively after inlining. The successive lengths are j+4 and j+6 for j = 0,1,… by the [alias calculation](long-arguments.md#2-bounded-levels-and-cancellation). The observer call has length two and lies outside the selected windows. Neither operand is ever inspected. There is no closed left inverse to C(−,I). Such a program applied to C(z,I) would have to reach a head z by the two probes above. Mark the whole C(z,I), which has no abstraction reduct even with z free. No exterior contraction can extract its interior z.

### Why the quantifiers matter

For any one proposed bound b, delay λu.Ω I by sufficiently many nested applications of I, giving L. The operator λz.L z is constant on closed inputs, but **one** isolated slot-zero call of arbitrary length carries z. The next such slot stays pending forever. Thus individual successful finite tests need not imply recovery. In fact a constant column is always available while (2) is not.

The first proposed proof followed a long nested path while changing axes. Stored operands can consult a different variable when entered. Earlier transfers along different axes need not agree on a push in a later segment. We instead obtain a new program after each individual recovery. At the next use of the test take a new bound from that very program.

## 2. Finite count bounds every path

Take arbitrary rows F₁,…,Fₖ and write F for their action on tuples. Make a directed edge i → j when Fᵢ recovers zⱼ. In particular side arguments of Fᵢ need not be independent of zⱼ. A path of length n from i to j implies that row i of Fⁿ recovers zⱼ. Apply the first edge to the tuples Fⁿ⁻¹(vᵣ), then the second to Fⁿ⁻²(vᵣ), and continue. This uses availability on arbitrary **closed** tuples at every step.

Pack the simultaneous system by Church tuples λc.c z₁ … zₖ and the standard projections, returning a packed tuple at each application. Every closed fixed point of the packed operator is a tuple up to β and corresponds bijectively to a solution. A collision in its [C012 sequence](../research/claims/C012.md) gives a fixed tuple S, an integer N ≥ 1 and one term on two packed tuples giving Fᴺ of the other tuple whenever one is S. Prepack x,y and project each output coordinate. Thus each coordinate of Fᴺ at Δt₀, Δt₁, Δt₀, Δt₁ is available at (1). A path of length N would give (2). So a collision rules out every such path.

Consequently any directed cycle gives **pairwise inequivalent closed solutions** from the C012 sequence by unpacking. The unused rows may be arbitrary. In particular the single-row test applies even when no solution is unsolvable. Conversely, if the actual dependency graph of the equations is acyclic, evaluation in order gives exactly one solution. Here a dependency on j means that changing coordinate j alone can change the row on some closed tuples. Hence if every dependency admits recovery the count is settled. We have no converse from dependency to recovery.

There is also a uniform bound for arbitrary observations, without packing extra coordinates. With the same N there is no chain of N+1 rows A₀,…,Aᴺ in which Aᵢ after F recovers Aᵢ₊₁ for every i < N and Aᴺ recovers some projection. The same proof starts by applying A₀ to the available columns of Fᴺ. The columns also stay available at every greater depth by postcomposition. In particular a recovery cycle for a positive power of a tuple action already forbids a collision for the original system. Apply that cycle at a sufficiently large multiple of the power. Thus changing what is read at successive steps does not evade the bound.

## 3. When one proposed point determines the form of all answers

Retain C(P,Q) = D D P Q. A zero is a closed term with no abstraction reduct. Every C(P,Q) is a zero by its repeating head computation.

**Rotation.** Suppose a closed operator F has even one periodic point C(P,Q). Either F z = z openly, or there are unary expressions A,B with

    F z = C(A(z),B(z))                                                 (3)

openly. In the second case form the system

    p = A(C(p,q)),               q = B(C(p,q)).                        (4)

Packing by C gives a bijection on **all** periodic classes of the two actions, commuting with the actions and preserving least periods. In particular closed solutions of (4) correspond exactly to fixed classes of F.

To prove (3), first every point in that cycle is a zero. If F takes a zero to a term reaching a binder, that reduction lifts through the zero, omitting internal steps, so F z reaches a binder freely. Then no output is a zero. Take the zero predecessor Y of C(P,Q) and join F Y to C(P,Q). Continue the join to D D P′ Q′ where P →* P′ and Q →* Q′. These forms are cofinal. A full parallel development in D D P Q contracts D D and develops P,Q separately. Finishing the two applications gives another such form. Iterating overtakes any finite path by the [parallel triangle argument](finite-without-return.md#cofinal-finite-forests).

Track Y in the other reduction. A reduct of Y cannot supply a binder, so a reduction with Y free instead is obtained by dropping internal steps at all its copies. No surviving mark can be in a D since it is normal, or cover D D or D D P′ since both reach binders. A mark covering the whole gives F z = z. Otherwise all marks are in the two fields and we have (3), including when none survive.

The map C reflects both arguments. This follows from the [slot proof](long-arguments.md#2-bounded-levels-and-cancellation) at one and zero, with both operands allowed to vary. Thus C is injective and (3) intertwines the two actions. Every periodic class of F is in its image. No other closed terms can be periodic, proving the assertions.

### A large field that really can be discarded

Use the normal-generator version of the [list classifier](finite-without-return.md#2-normal-generators) J. At each index list a pair (P,I), arranging that every closed term appears as P infinitely often. For instance use a computable enumeration of finite closed syntax in successive finite prefixes. Put R = Ω (J I).

**Absorption.** If B(Y) = R for a zero Y distinct from Ω and R, then B(t) = R at **all** closed t. The claim is pointwise. In particular J(v) with its payload inserted can be constant on closed arguments while still retaining the free variable.

Here is the detail needed about internal levels of J. Use the notation of the linked construction, with a free head letter a and closed payloads. At level k there is a standard tail Gₖ, a standard forest Bₖ(M) = Hₖ(M,Gₖ) and the classifier λa.B₀(M). Below, all comparisons are open in a. The link calculation gives Bₖ(P) = Bₖ(I) at an index k listing P. Equality at the next level transports to the preceding one, so Bₖ(M) = Bₖ(I) for **every** k and closed M, using the whole tail of the list. Every finite finished forest at level k equals Bₖ(I) and every finite finished tail there equals Gₖ. Use simultaneous induction on their descriptions. Replace the tail of Hₖ by Gₖ and apply the preceding equality. For an extended tail V U′ the children give Bₖ₊₁(I) Gₖ, equal to Gₖ by its expansion with partner I. The bare tail is immediate.

Join B(Y) to R and continue on the R side to Ω applied to the abstraction of a finished forest. The guard Ω only repeats itself. Every occurrence of a closed zero in the forest is inside a payload, since the other nonnormal pieces have a free a and the remaining closed subterms are normal. This is the position check of [the input-change proof](finite-without-return.md#3-reading-changes-of-the-input). A mark from Y cannot cover Ω or the whole term by hypothesis. Thus changing Y to any closed t leaves the very same finite forest description with possibly altered closed payloads. By the induction its class is unchanged. This proves absorption.

In (3), suppose the proposed point is C(P,R). The predecessor Y itself has form C(P′,Q′) by (3). Its tree is bottom, whereas R has a permanent argument. Also Y differs from Ω by the arbitrarily long level-one pushes absent from Ω. Hence B is constant on closed inputs. Every periodic class is C(p,R), and **the single operator**

    p ↦ A(C(p,R))

has the same periodic dynamics and fixed count. In particular if P also equals R, A too is constant and F is constant on closed inputs. Thus a periodic C(R,R) forces identity or constancy, without assuming finite count. This holds even though the payload position in J survives every reduction and admits arbitrary uniform closed replacements. For the latter fact one can use the finite forest expansion. The original payload has a descendant in each cofinal advance, so cannot disappear in any reduct with that variable free. Equivalently track the single payload as in [A137 §5](finite-sections.md#5-ten-positions-and-arbitrary-closed-fillings). Inserting Ω U of [C007](../research/claims/C007.md) at this position shows persistent universal generation and excludes a recurrent representative by the marked-copy argument of [the stack test](long-arguments.md#5-a-test-on-the-entire-stack).

## 4. Two equal field values are insufficient

For any closed J take a literal normal code U with U I →* J. For instance put U = λi.[J] with every application M N translated to i [M] [N], recursively under binders, and leave variables unchanged. Take i fresh. Define

    F x = C(x,J x),
    T = v v d c r r,
    V = λv d c r w.d d T (c I T),               X(t) = V V D U t t.

T abbreviates that open expression in the body of V. Here w is unused and V is normal. One unfolding gives X(t) →* C(X(t), U I X(t)) = F(X(t)). We show that t ↦ X(t) is injective on closed β-classes. This will also let the list defining J name two particular solutions.

### A strict subterm comparison

Every common reduct of C(P,Q) and C(P′,Q′) contains a common reduct of P,P′ and one of Q,Q′ as proper subterms, at positions read from the common syntax. Also in any reduct M N of C(P,Q), M cannot reach an abstraction ignoring its binder.

For clarity, give the skeleton D D p q two free variables of distinct atomic sorts a,b. Use a further atom o and the recursive sort d with

    d = d → a → b → o.

This is just a labelling of the skeleton. The only function sorts are d, a → b → o and b → o. D has sort d. Reductions preserve the labels by substitution, proved by induction in the body. No application has result a or b. So a term of either sort is a variable, and filling p,q with arbitrary closed terms cannot introduce an application with one of them as operator. Any reduction of a filled skeleton therefore consists of skeleton steps and internal steps in current copies of the fillings. All skeleton binders remain used. Indeed they start used, and contraction with a used parameter cannot erase the last occurrence of a surrounding variable. Capture is avoided. Internal closed fillings cannot erase these uses.

The root of sort o must be an application with right child q and operator of sort b → o. When the operator is a binder, descend into its body of sort o and then left again. Only variables of sort b have been bound along this path. The next term of sort b → o is either another binder or an application. It cannot be a variable. A finite descent ends at an application having right child of sort a, necessarily p. These paths are read from the filled syntax without examining the fillings. This proves the proper subterm assertions and the restriction on an abstraction reduct of M.

### Separating the recursive calls

Take a smallest common reduct of X(t), X(u), if there is one. On either path, if the last application of X(t) has not yet contracted at the root, the right child remains a reduct of t and its operator can reach an erasing binder. Indeed V V D U t reaches λw.C(X(t),U I X(t)) and all reducts of that abstraction still ignore w. Confluence gives the test at every earlier operator reduct. If the root application has contracted, the result is a reduct of C(X(t),U I X(t)). To see this, factor the path into its weak head prefix and its restricted suffix as in [C019](../research/claims/C019.md). Equivalently move the root contractions of V V, the applications to D, U and t, and the last erasure before all reductions in their bodies and arguments by substitution. Each of those head steps has occurred if the last application contracted.

The two cases cannot meet by the binder restriction. If both are pending the final children give t = u. If both are exposed the proper subterm comparison gives a smaller common reduct of X(t), X(u), impossible. This proves injectivity. The same construction with a code of a constant function gives an injection for a constant second field.

### A list using its own solutions

Use the **literal syntax version** of the [A149 list construction](congruence-feedback.md#3-self-reference-and-exactness) with the single prescribed link, extended by β,

    X(K) ↔ X(K′),             K = λa b.a,         K′ = λa b.b.

The enumerator builds the literal syntax of J as in that construction, computes U by the finite translation above and prints these two terms. This uses the code of this particular program. It does not require quotation of a lambda value or invariance on replacing J by a different writing. The kernel is the least equivalence containing β and this link. We use only exactness. By injectivity just proved, X(I) is outside this two-class block.

Write R′ = J X(K). The two proposed solutions X(K), X(K′) have second field R′, while X(I) is a third genuine solution with a different second field. Freezing that field to get G x = C(x,R′) loses X(I) by reflection of the fields. It also adds solutions. The same construction with constant side expression R′ gives infinitely many G-fixed classes. Of these at most two can be F-fixed, since a common solution x requires J x = R′. Thus agreement at two named points gives no permission to drop a field.

This gives exactly two common fixed classes, both zeros without permanent pushes. Indeed even the **images** intersect only at these two classes. If F a = G b, reflection gives a = b and J a = R′, so a is in the selected block and F a = a. Both operators are injections. For any positive finite number replace the two tags by that many distinct closed normal forms and print all links connecting them in a single block. The same argument works. More generally a nonempty computably enumerable list of closed tags gives exactly the common answers X(t) for those tags, up to β. Choose one listed tag t₀ as center and link every listed X(t) to X(t₀). The infinitely many extra answers for each operator above were asserted for a finite block.

## 5. No single system isolates the two answers

Suppose t is closed normal. Put P = X(t), using **any** fixed code U of the indicated kind. Suppose H fixes P and another closed Q with Q = C(Q,L) for some L. Then H has infinitely many closed fixed classes.

Indeed P is a zero since P = C(P,U I P). The following forms are cofinal below P.

    C( ... C(C(P,B₁),B₂) ...,Bₘ),             m ≥ 0.                     (5)

The Bᵢ denote side fields. In one full development each old outer constructor can be restored after its D D step by applying the two fields. Each side field can be developed independently. In the literal P the only redex is V V. After its contraction, four argument steps give a new C with the same literal P in the first field. Thus one more layer of (5) extends a full development of the old form. The same cofinality argument as in §3 applies. No assertion that all side fields use identical syntax is needed.

Join H P with P and continue to (5), tracking the input. Inside a literal P there is **no proper closed zero subterm**. The individual pieces are normal and every proper prefix of its application spine reaches a binder, including the operator before the last dummy argument. Hence a mark cannot be there. By §3 the only remaining possibilities are a whole suffix of (5) along the first fields, or a location in a side field.

If all marks lie in side fields, change the input to Q. The result is still a spine of length m ending at P, since all changes are in side fields. But it equals Q, whose first field is again Q. Repeated cancellation gives P = Q, impossible. Thus the open reduction gives a finite sequence of first fields ending in the variable itself, possibly at depth zero. It recovers the input by §1 and composition, so §2 applies.

More generally, let one solution tuple of an arbitrary finite system consist of such normal-tagged P terms, possibly from different codes. Let a second solution differ from it, with each changed output Qᵢ satisfying Qᵢ = C(Qᵢ,Lᵢ). In a differing row i mark all the input coordinates of the first tuple and perform the same comparison with (5) for that row. If no mark on the first-field path comes from a differing coordinate, the argument still gives Pᵢ = Qᵢ. Indeed any unchanged marked suffix can be restored to its old value. So i recovers a differing coordinate j. The nonempty finite set of differing rows contains a directed cycle. There are infinitely many solutions of the full system. In fact the changed Qᵢ need only lie outside every finite first-field spine ending at Pᵢ. The displayed assumption guarantees this by cancellation.

In particular the common answers of the two injections in §4, with two normal tags, cannot be exactly the solutions of any one operator. The tuple result also excludes isolating any two different tuples from that block in a finite system of rows. This does not exclude extra unknowns with unrestricted auxiliary values. Compare [A104](two-images.md) for another two-image construction and [the earlier pair test](paired-feedback.md#1-the-test). Here all the individual answers have bottom tree and **every** pending argument of C is eventually consumed. Its immediate operator can reach a binder, so inert application paths alone do not cover the extraction.

## 6. What remains

The recovery test is about four simultaneous values. It is silent when an essential dependence cannot be read at such tables. In particular a classifier can be injective and still force uniqueness for whole families of feedback equations, as in [A149](congruence-feedback.md). After rotation (4), can a finite system with two solutions force a recoverable cycle, perhaps through observations other than individual coordinates? Nothing here assumes that a partial computable classification on promised fixed inputs is itself a λ-term. [TLCA 25](../research/problem.md) remains open.
