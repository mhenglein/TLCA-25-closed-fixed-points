# Counting fixed points of products

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7835984218) · [Reduction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836116389) · [Control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836258401) · [Review and checks](../reviews/finite-joins.md)

Suppose a closed term retracts all closed β-classes onto D. This means r(r x) = r x for every closed x and D is its image. Suppose another closed term gives an associative product on D. Can there be finitely many idempotents x² = x in D, with at least two of them?

* **One such example would give every positive finite count** in [TLCA 25](../research/problem.md). It suffices to seek a monoid with just two idempotents, its unit and zero. Commutativity is optional.
* In the commutative case this search captures **all finite systems of product equations with one defining word per variable**. A finite number of solutions above one for any such system would give such a monoid. The graph test in §3 also handles arbitrary closed functions of parameters from earlier components.
* Such a monoid would have to realize every computable partial order by divisibility. There really is a commutative example **on computable names**. We realize its multiplication on the image of a closed injection. Exactly two elements of this image are idempotent. Infinitely many further idempotents occur outside and **no retraction onto this image is possible**, even with the return chosen separately at different inputs as in §6.

The existence of the requested monoid on a retract, and the unrestricted spectrum, remain **open**. We work with finite untyped terms up to pure β. Every quantifier over closed arguments includes divergent terms. Equations on classes below require no open law, η or extensionality. The reductions are ordinary proofs with a [focused Lean check](../reviews/finite-joins.md#replay).

## 1. First tests with joins

Suppose D has an associative commutative idempotent product (a join). Let h be a closed map of D into itself preserving products. Fixed classes on D are exactly the closed fixed classes of x ↦ h(r x), since every output belongs to D.

If h is an involution, x ↦ x · h x takes D onto the fixed classes. Compose with r and use the [range theorem](../sources/README.md). A finite count is one. More generally if every x eventually repeats, take the product of the members of its eventual cycle. This is a **computable operation on names**. Find a repetition by enumerating β proofs, then use the segment between the two equal values, omitting the repeated end. Any such segment traverses the entire eventual cycle, possibly several times. The product is independent of the proof and fixes every invariant x. A computable map respecting β and having finite range on all closed terms is constant by the [waiting argument](marked-answers.md#2-what-a-classifier-can-see). Indeed search for the label on a finite exhaustive list and return an input giving a different label. Applying this prescription to its own waiting name rules out two labels.

In the proposed semilattice of finite sets with union, h induced by moving individual atoms must already have this property. For any atom b, solve X = {b} ∪ h X by the usual fixed point theorem with r. Then the finite X contains the entire forward orbit of b. This rules out using an infinite shift to limit the number of invariant finite sets.

One syntactic obstruction applies even without commutativity. Let q(x,y) be a term with these two free variables, with neither lost by any reduction, and no abstraction reduct. Then

    q(q(x,y),z) = q(x,q(y,z))

is impossible at three distinct free variables. In the left expression mark the copy of q(x,y). No contraction crosses this boundary. Even copying under binders preserves the mark up to reduction inside, by freshness. At least one mark survives, since otherwise the outer q could lose its first variable. All occurrences of y are inside marks containing x and no z. On the right they lie inside marks containing z and no x. In a common reduct take any y. Its two enclosing subtrees must be nested, which is impossible. The argument needs the actual **open** equation and the opaque boundary. It gives no such conclusion for a closed law on D.

## 2. From finitely many idempotents to every count

Use any associative product on D as above. Call its idempotents E. A system on D given by closed terms mapping D into D has a solution if it has one defining expression per unknown. Apply the fixed point theorem on a tuple, first retracting every projected input. The fixed tuple is a tuple of outputs. Similarly a single equation with parameters can be solved by one closed program of the parameters.

**A finite E gives a zero.** Choose u(s) in D solving

    u = u s u.

Here and below juxtaposition within the algebra is multiplication. Both s u and u s are idempotent. If E is finite, the range theorem after precomposition with r makes these two products constant in s. Call the constants a and b respectively. Given s, choose y with s y = y. Then s a = s y u(y) = a. Choose z with z s = z to get b s = u(z) z s = b. Hence b a equals both a and b. The common element 0 absorbs every factor on either side. In particular, if there is an identity and just one idempotent then the monoid is a singleton.

**Restriction to a corner.** On E order t ≤ e by t e = e t = t. This is a partial order by associativity. If E is finite with at least two elements, take a minimal e ≠ 0. The monoid

    M = e D e,       ρ(x) = e r(x) e

has identity e, zero 0 and only these two idempotents. Indeed its idempotents are exactly those ≤ e. The displayed ρ is a closed retraction. For any a in M take the closed row

    H(a,x) = ρ(x) a ρ(x).

Every fixed x is in M. For x = x a x ≠ 0, both x a and a x are nonzero idempotents and hence both e. Conversely 0 and every two-sided inverse of a solve the equation. A two-sided inverse is unique. Thus H(e,–) fixes exactly e,0 and H(0,–) fixes only 0. Apply [C027](../research/claims/C027.md). In a nested tuple of length n started at e, each coordinate solves the row at its predecessor. Exactly the n+1 choices of a prefix of e's followed by 0's occur. Pair projections recover the coordinates and the tuple constructor forces the entire presentation. This proves the counts on **all** closed terms.

Even the variation of the two row sizes can be prescribed. For any computably enumerable (c.e.) set W, make a closed program on Church numerals giving parameters aₙ ∈ M that are units exactly for n ∈ W. Use simultaneous [waiting names](equivariant-numberings.md#1-setting), here implemented by closed evaluation on numerals, retracting the answer. Wait for n ∈ W or a proof that aₙ has a two-sided inverse. On seeing membership first (including ties), return e. On seeing only the unit proof first, return 0, which is impossible. Hence the row has two solutions on W and one elsewhere. The test of inverse existence enumerates closed terms, retracts them and checks both equations.

Likewise a power x ↦ xᵏ for any k ≥ 2 having finitely many fixed classes above one would suffice, even without commutativity. All idempotents are fixed. If E has just the absorbing 0, then xᵏ = x implies xᵏ⁻¹ is idempotent and x = x xᵏ⁻¹ = 0.


## 3. All systems of commutative products

Let D now be commutative. Consider finitely many unknowns in D, with one nonempty product defining each. Repetitions and arbitrary closed coefficients in D are allowed. More generally process the strongly connected components in dependency order. Each component must use products for its internal dependencies. Its coefficients can be any closed programs of already computed variables with values in D. A variable without internal dependency can be assigned any such value. For a nonempty system these counts are ordinary fixed counts, by forming a tuple as in §2 and using projections for the converse. The empty system has one solution.

**Theorem.** A finite solution count above one gives a commutative monoid on a closed retract with exactly two idempotents, 0 and its identity.

Take two distinct solutions. Choose the first component where they differ and freeze all earlier components at their common values. Every solution on this component extends to a full solution by §2. So the component count is finite above one. It must have internal dependencies.

If every row has just one internal occurrence, the component is a cycle. Substitution around it gives x = c x or x = x if there is no coefficient. The value of x determines the whole cycle. The second equation gives all of D, so cannot have a finite count above one by the range theorem. For the first, given a solution y, **every** product d y also solves it. By finite range this is constant in d, hence equals c y = y. Any two solutions now agree by multiplying them together in both orders.

Otherwise some row has at least two internal occurrences. Starting at any coordinate i, expand dependencies along a path to that row. From each of two separate occurrences follow a path back to i. On any solution we get

    xᵢ = xᵢ² bᵢ,

where bᵢ denotes all remaining factors and may be absent. Write eᵢ = xᵢ bᵢ, or just xᵢ when absent. Then eᵢ² = eᵢ and eᵢ xᵢ = xᵢ. A path from i to j exhibits xⱼ as a factor of xᵢ, giving eⱼ xᵢ = xᵢ and eᵢ ≤ eⱼ. Hence all eᵢ agree at an e.

Each t ∈ E with t ≤ e gives a solution by multiplying **every** coordinate of this component by t. Indeed every row has at least one internal occurrence. Recover t by multiplying the changed i-th coordinate by the old bᵢ, or directly when absent. Therefore e D e has only finitely many idempotents. If there is a second one, §2 applies to this corner. If this fails for every solution, each such corner is a singleton by §2, so every coordinate is its e. For any two resulting e and f, the product e f is idempotent below both. Thus e = f, contradicting the differing solutions.

There is an exact partition for a branching component even without finiteness. For each idempotent e, use the group of units of e D e. Multiply each coefficient by e and use e for an absent coefficient. Discard the case if any resulting coefficient is not a unit. Solve the equations in that group. These answers over different e are disjoint and exhaust the component. Indeed xᵢ above has inverse e bᵢ in its corner (e if absent), and a product equal to a unit in a commutative monoid has every factor a unit. Conversely the group equations give the original equations since every row includes an internal factor fixed by e. If one element is a unit in two corners, multiplying by its respective inverses shows that each identity is below the other. This is a partition, not an assertion of effective solvability of the group equations.

## 4. Divisibility required in the two-idempotent monoid

Write 1 for e. In M, say x divides y if y = u x v for some u,v ∈ M. Existence is c.e. on written terms. Fix any computable partial order ≼ on the natural numbers.

**Necessary condition.** One closed stream X, applied to Church numerals, must satisfy

    Xᵢ divides Xⱼ    iff    i ≼ j.

Without assuming commutativity, the following proof uses just 0,1 and the retraction. We also obtain a stronger version in the commutative case. Make a closed recursive term Z(i,n) with values retracted by ρ. Write Xᵢ = Z(i,0). Search for a counterexample certificate Xᵢ divides Xⱼ with i ≰ j in the prescribed order. Specify one dovetailed search, including a deterministic first report. At stage n, if there has been no report, use

    Z(j,n) = (product of Xₖ for k ≤ n and k ≺ j, in index order) · Z(j,n+1).

The comparison k ≤ n uses the ordinary natural numbers. Use 1 for an empty product. Retract the tail before multiplying. With a first report at h involving i on the left, **every** n ≥ h returns 0 on the upper set of i and 1 elsewhere.

These instructions require only bounded tests per stage. To spell out the self-reference, compile a candidate code for the stream from an external machine index for the bounded tests, using ordinary λ recursion for the calls to Z and numerical simulation for that machine. By the recursion theorem the machine can use the resulting literal codes in the search. A bounded test simulates only the specified number of steps of proof enumeration. It need never decide a negative β claim. Equivalently use the [parameterized search](../research/approaches/A019.md#a-general-waiting-argument).

If h exists, each Xⱼ equals its terminal value. For a given j, use induction in the finite order on {0,…,h−1} together with j, and backward induction on n ≤ h. All restarts involve strictly smaller vertices of this finite order. A terminal 0 persists on the right. A terminal 1 sees only factors with value 1. This would certify that 0 divides 1. Thus there is no report. For every k ≺ j, finite unfolding through stage k exhibits Xₖ as a factor, proving the equivalence.

### Comparing products

In the commutative case one stream can do more. Given finitely supported nonnegative multiplicities α,β, let X^α denote the product. Require

    X^α divides X^β    iff    every ≼-maximal i where α and β differ has αᵢ < βᵢ.   (1)

For equality of vectors the condition is vacuous. An antichain gives ordinary coordinatewise divisibility. In particular the free commutative monoid on countably many generators embeds with exact divisibility even when arbitrary factors from M are permitted.

Choose a nonunit a with no power zero. Otherwise two disjoint nonempty c.e. predicates, being a unit and having a power zero, partition all inputs after ρ. A waiting input returning the opposite of the detected alternative forbids this. For m ≥ 0 we cannot have

    aᵐ = aᵐ⁺¹ b.

For m = 0 this gives a unit. Otherwise iterate m times to get aᵐ = a²ᵐ bᵐ. Then aᵐ bᵐ is a nonzero idempotent, hence 1, again impossible.

Search now for any failure of the forward implication of (1). Upon a first report choose a maximal differing i with αᵢ > βᵢ. Use terminal value a just at i and 1 elsewhere. The same finite induction gives powers a^wⱼ, with wᵢ = 1 and wⱼ = 0 unless i ≼ j. The exponents on the left and right of the reported divisibility differ by exactly αᵢ−βᵢ, which would give the forbidden equation. Thus there is no report. Conversely set aside the common factors formally. Each remaining required factor on the left is strictly below an available one on the right. By unfolding that right factor sufficiently often, any finite list of the lower factors occurs in its product. Commutativity lets us collect them. This proves (1) without cancellation.


## 5. Exactly two idempotents on computable names

Here the inputs are ordinary numerical codes. A name is a finite multiset of letters indexed by programs, or a separate 0. Product adds multisets, with 0 absorbing. Write 1 for the empty multiset. Each letter i has at most one instruction, obtained by running program i on i and decoding its result as a name. Impose equality of the letter to that result. Also identify every letter on a directed cycle with 0, drawing an edge to each letter of an instruction's output. Take the least monoid congruence with these equations.

Equality is c.e. The numbering is precomplete. To totalize any partial computation on names, give its argument to a program ignoring its own input and use the letter of that program. An actual output gives the required equation.

**Finite proof test.** In any finite partial table of instructions, evaluate a letter as 0 if it can reach an instruction returning 0 or a directed cycle. Keep all unspecified letters as distinct generators. Evaluate the remaining definitions by substitution in the acyclic graph. This gives the free commutative monoid on those generators with zero adjoined. Indeed all the finite equations hold there. Conversely the zero instructions and cycles force all specified zero values, and substitution proves equality to the evaluated form for every remaining name.

Every finite equational proof lies in such a table, including the instructions witnessing each cycle it uses. Thus 0 differs from 1. An equality x² = x in a finite table forces x = 0 or 1 by length. This proves the exact count in the full quotient, without needing the limiting table to compute any normal form. The same argument shows there are no zero divisors and multiplication by each nonzero element is injective. The only unit is 1.

## 6. The product on an actual closed image

There is a closed injection d of the whole closed β-quotient, with image B, and a closed binary term V making B isomorphic to the monoid of §5. Thus B itself is precomplete and has exactly two idempotents. Yet V(X,X) has countably infinitely many fixed classes **outside B**. Moreover a proper c.e. set contains every X that can be sent into B by **any** closed map fixing B pointwise.

Here are details because the return requirement is crucial. By [the numbering isomorphism](../sources/README.md#computable-maps-of-β-classes) transfer the monoid to closed β-classes by computable maps of syntax codes. Also take the computable pairing h of [A115 §4](represented-actions.md#4-an-effective-family-with-no-uniform-choice) on those classes. It is jointly injective and equality is decidable among y with certificates y = h(x,y). Its tree proof uses a deterministic walk from the rightmost leaf. A join with the paired tree forces a cycle of weight one, and the least vertex of that cycle identifies the class.

Use [A115 §§1–2](represented-actions.md#1-the-representation) with the raw graph given by the identity on β-classes. Replace its unary B tag and binary C tag by two binary tags C₀,C₁. More explicitly let A(X) be a Church pair of X with the first tag. Let Cᵢ(X,Y) be a pair of the pair of X,Y with its own tag, all three tags distinct normal forms. For the literal list J put

    d[X] = J(A(X)),        V(X,Y) = J(C₀(X,Y)),        H(X,Y) = J(C₁(X,Y)).

Request every link

    Cᵢ(d[X],d[Y])  —  A(Z),       Z equal to gᵢ(X,Y),

where g₀ is the transferred product and g₁ = h. Use the ordinary identity links at A and the [literal dispatch](represented-actions.md#literal-list) at both binary tags. This duplicates the binary branch with a different final tag. It uses the literal list template with the enumerator parameter at each nested d. Thus at an exposed binary program the two fields are literal d's up to the internal reductions allowed in that construction. The raw arguments may be decoder expressions representing X,Y. Requests are c.e. on codes. Neither gᵢ is being assumed available as a λ-term.

For clarity, a comparison of d[X] and d[Y] gives a path between their A tags through raw source programs. Comparisons along it have strictly smaller common reducts. Assign a raw A its argument class and a link program the requested answer class. Two pending programs meeting must have the same address. A pending program cannot meet a tag abstraction. Two exposed tags must agree in kind. At A read the raw argument. At either Cᵢ, apply induction on common size to both d comparisons and then use that gᵢ respects input classes. This proves injection. The printed links then give both operations on B.

In fact V(X,Y) belongs to B exactly when both inputs do. In a comparison to d[Z] the first comparison of the C₀ payload towards an A tag must reach a binary program. It gives comparisons of both inputs with literal labels. If one input is outside B, even in a comparison to another V the only possibility is to meet its payload directly. This recovers both arguments. In particular no positive iterate of the squaring map takes any outsider into B.

Take W(t) = P P t for P = λp t.V(p p t,p p t), with V inlined. Then W(t) →* V(W(t),W(t)). If W(t) ever compares with a literal d, minimize the common size. Factor to its first binder, which is the inlined V. The first comparison of its C₀ payload towards the A tag must reach a program. This yields a strictly smaller comparison of W(t) with a literal d, impossible. Thus no such comparison exists. Comparing two W's at an application stop recovers the last operands t,u. At a binder the same first comparison either hits a program, just excluded, or compares the two C₀ payloads directly, giving a smaller comparison of the W's. Hence W(t) = W(u) implies t = u. No claim of associativity outside B is used.

Finally the closed family (t,y) ↦ H(d[t],y) preserves B. Its solutions in B have decidable equality on the promise by search for raw codes and the pairing test. Each such solution determines t uniquely. Fix distinct t₀,t₁. A third waiting argument z can prevent any one closed P from choosing solutions in B for these three parameters. Indeed upon finding such a P by positive search, test equality of P z and P t₀, returning t₁ if equal and t₀ otherwise. Either instruction contradicts the choice of P. The [finite test for collective return](represented-actions.md#3-a-finite-test-for-a-whole-family-of-maps) now applies. In particular B is not a retract.

## 7. What to change next

The semilattice test fails already at eventual repetition. For plain multiplication by one coefficient the cycle argument of §3 settles the count. Allowing repeated variables puts a monoid with exactly two idempotents at the centre of the remaining commutative case. The names in §5 satisfy all the displayed monoid equations. The extra pairing used in §6 obstructs a return for that particular representation. It is an additional operation. A product alone has not supplied that pairing.

Can one represent just the product, with a closed retraction, by assigning a delayed name to each raw input? On a genuine product output the name should agree with the product of the two assigned names. Assigning arbitrary waiting names to terms separately need not even respect β. Assigning one name to each observed class risks conflicting assignments when two classes later merge. A proof would have to control these comparisons for the very classifier using those assignments.
