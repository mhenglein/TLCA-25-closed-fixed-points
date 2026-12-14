# Counting the agreements needed before a return

14 December 2026 · [Issue 127](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/127) · base `fdabda5b1bfa1754daa4629db94495b79ef9111b`

**Update of 14 December 2026.** [A098](../research/approaches/A098.md) resolves the priority question below. For the same links and feedback search, every allowed order merges the two distinguished blocks when only those two are selected. There is one fixed class. Selecting all pairs violates exactness. The statements of open cases below describe the earlier investigation. General C016 remains open.

## Plan before implementation

The target is [C016](../research/claims/C016.md) at n = 1 in [closed λβ](../research/problem.md). The [previous construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d36c54f2fb26fd560929afb01ebff7f9cc478d2f/notes/label-fibers.md#6-a-single-classifier-with-two-different-pairs-of-maps) gives both kinds of maps separately. The pair that gives genuine opposite labels on all inputs misses one of the two distinguished data. Test the same pair on both data first, then on the whole data range.

1. Start from [A017](../research/approaches/A017.md) and [A080](finite-return.md#4-testing-a-guard-that-can-stop-at-a-finite-list). Use [A026](../research/approaches/A026.md) to track when a choice of a target has actually been made. Give unresolved searches distinct last arguments. Can a first contradictory label comparison force an earlier one?
2. Check what the proof must expose in the literal list. Separate the links on the two distinguished data from those needed on arbitrary data. Check joins of intermediate arguments, sharing in parallel reduction and [A027](../research/approaches/A027.md). Test active and inactive requests, coincident targets, and the example using its own row in A080.
3. Try to close the induction or find a counterexample. Test whether any obstruction persists with different classifiers or maps. Check all fixed classes and reversal on all closed inputs for any proposed solution, including off-image inputs and unsolvables. Keep [Q001](../research/questions/Q001.md) separate.
4. Formalize stable implications with isolated output and one Lean worker. Check actual statements, axioms and kernel replay. Record the ordinary assumptions and controls. A bounded miss remains UNKNOWN.

## 1. Result

**This family cannot be repaired after omitting even one block.**
A different pair of closed maps cannot help. This includes a construction that gets the joint range right on every input and reads any specified one of the two fixed data correctly, with the exact kernel. With both fixed data selected the same construction can fail exactness in just one way. The fixed classes on all inputs can be counted even without knowing whether that failure occurs.

For a larger family of literal lists, any retraction requires the extra entries alone to cover **every ordered block** of the required kernel. This holds even if the retraction uses none of the listed operations. It holds under a weaker local condition in which the reader can change with the two data and with the probe. Section 6 gives the precise restriction on lists.

**C016 at n = 1 remains open in general.** Selecting everything gives both laws. I cannot prove exactness there. Selecting both fixed data gives a candidate for two fixed classes conditional on one inequation. Section 5 gives a priority order that falsifies that inequation. No general impossibility for other priority orders, for different lists or for arbitrary classifiers follows.

### Notation

All terms are finite, untyped and closed, except in explicit abstractions and reduction arguments under binders. Use = for β-conversion up to bound renaming, with no η. Write →* for forward β-reduction. A zero has no abstraction reduct. Put

    eⱼ = λx.x(x(…x)) with j+1 occurrences of x,    I = e₀,    δ = e₁,    Ω = δ δ,
    K = λx y.x,    K′ = λx y.y,    ⟨u,v⟩ = λs.s u v,    p* = (v,u) for p = (u,v),
    W = λu a b z.z (u u b a),     T(a,b) = W W a b,     L = λx z.z x,
    a₀ = (I,I),     a₁ = (I,δ).

E on raw pairs identifies all diagonals, joins a₁ to its reverse and otherwise compares coordinates separately by β. The two indicated blocks are distinct. For a closed C let

    c(p) = C ⟨u,v⟩,      Z(p) = T(c(p),c(p*)),       D = { Z(p) },
    A = Z(a₀),            B = Z(a₁).

The [two slots](../formal/FrontierResearch/Slots.lean) are recovered under β and L T(a,b) = T(b,a). The desired kernel is c(p) = c(q) iff p E q. For new closed maps U,V put

    R X = T(U X,V X),    F X = L(R X) = T(V X,U X).

The joint law requires U X = c(p), V X = c(p*) for a common p at every X. The data law requires U Z(p) = c(p) at every p. All statements below include terms without head normal forms.

### The parameter and the conclusions

Choose a computably enumerable (c.e.) set S of raw pairs closed under E and reversal. Say X is selected when X = Z(p) for some p in S. For **each S** the construction makes a new C,U,V. Here are the conclusions, with no separation hypothesis.

1. U,V have the joint law and both correct answers on the selected data. For nonempty S, the first answer on Z(p) is correct **exactly** for p in S. The same is true of the second.
2. The exact formula for this classifier is

       c(p) = c(q)   iff   p E q   or   (p,q ∈ S and Z(p) = Z(q)).          (1)

   Thus equality of first labels is invariant under reversal. No merger can cross from inside S to outside. Outside S only E is possible. With S all pairs, (1) supplies no upper bound beyond the two slots.
3. If some selected p satisfies H c(p) c(p*) = Z(p) for a closed H, **every** solution of X = H (U X) (V X) is selected. In fact the solutions are exactly those Z(q) with q in S and H c(q) c(q*) = Z(q).
4. The following are equivalent for this family.
   * S contains all pairs.
   * The constructed U,V satisfy both laws.
   * Some U′,V′ satisfy both laws for this C.
   * There is a closed retraction onto D.
   * For every p,q and every zero z there exists a closed H returning the corresponding first labels on Z(p),Z(q) and returning some label on T(z K,z K′).

   The last test needs no map for the reverse. The implications to a retraction when S is full use (1), even if C has additional identifications. The implication from a retraction to two maps uses [Projection.necessary](../formal/FrontierResearch/Projection.lean).
5. The very same C has another pair M,N giving both correct answers on **all** data. Its joint law holds exactly on D. Its version of F has countably infinitely many extra fixed classes.

For empty S the construction and (1) still work. Part 3 then has no instance. Part 4 still excludes every retraction. The claim about the precise agreement set of U,V uses nonempty S.

## 2. The ordinary construction

Use the [literal stage list](literal-return.md#2-one-closed-classifier). J(H) means its actual output abstraction on tag H, after contracting the application. Put

    D₀(p) = ⟨⟨u,v⟩,e₀⟩,   Bⱼ(X) = ⟨X,eⱼ⟩,
    c(p) = J(D₀(p)),      M X = J(B₁(X)),      N X = J(B₂(X)),
                          U X = J(B₃(X)),      V X = J(B₄(X)).

Abstraction of the payload defines each operation, including abstraction of the whole inner pair for C. In statements involving reducts of c or Z always use the contracted expressions above. A link P — Q means one level whose two programs give P and Q up to β. The stage expansions give J(P) = J(Q) for each link, independently of every kernel calculation.

Keep the four families of links

    D₀(u,u) — D₀(a₀),      D₀(a₁) — D₀(a₁*),
    B₁(Z(p)) — D₀(p),      B₂(Z(p)) — D₀(p*).

Write X ↦ p for the **two** additional links

    B₃(X) — D₀(p),         B₄(X) — D₀(p*).

Print Z(p) ↦ p for each p in S. Also enumerate all finite closed syntax Xᵢ. Repetitions are allowed. Print Xᵢ ↦ qᵢ at **every** index, including indices whose searches will run forever. Each qᵢ is a pair of closed terms available before its search is run. At once we have E preservation, both data equations for M,N, the selected equations for U,V and the joint law for U,V.

### The pairs qᵢ

Write lᵢ = ⟨K,eᵢ⟩, rᵢ = ⟨K′,eᵢ⟩. The two coordinates are Wᵢ lᵢ and Wᵢ rᵢ. Search fairly, using deterministic ties, for one of these positive certificates.

* Xᵢ = Xⱼ for j < i. Choose qⱼ.
* Xᵢ = Z(p) for p in S. Choose p.
* Xᵢ = H (U Xᵢ) (V Xᵢ) and H c(p) c(p*) = Z(p) for some closed H and p in S. Choose p.

On choosing (u,v), return the syntax of λt.(t K) u v. This gives exactly u,v at the two arguments above. Also search for a reduction of Wᵢ to an abstraction and in that case return Ω. Use a [closed term totalizer](../sources/README.md#computable-maps-of-β-classes) for the search. Its only required guarantee is conversion to the returned syntax on success. The abstraction case cannot win since a term converting to Ω has no abstraction reduct. If the other searches never succeed, Wᵢ must therefore be a zero.

For precision, take a numerical program index e for the code calculations. For a proposed e the finite enumerator syntax contains e as a numeral. The compiler for e writes the qᵢ codes and the programs for the searches above using this proposed enumerator in C,U,V. The syntax of earlier qⱼ can be computed by recursion on i. To get Wᵢ, take the totalizer applied to a specialized index for the search at i ignoring its argument. The code calculation names that very expression in the abstraction test. These instructions operate on codes without evaluating any Wᵢ. Use [Kleene's program recursion theorem](../sources/README.md#simultaneous-labels-and-retraction) on the compiler, with an input tag for each operation. Only the computed partial functions have to agree. This is the same use of totalization as in [A019](../research/approaches/A019.md). The resulting program computes all codes and the unbounded searches refer to the actual finite terms.

### Literal endpoints

Use the [bounded dispatch](finite-return.md#compiling-the-list). Number the positions at level k by the two Church numerals 2k,2k+1, using the indicated unevaluated successor expressions. A level specifies a request and a time bound. Check the raw syntax, membership certificates when applicable and bounded program computations for the payload codes. On failure print D₀(a₀) at both ends. Use arbitrarily large bounds for every request. Running the qᵢ searches to completion is never a prerequisite. Repetition of requests is harmless.

Use the selector form Θ(λw t.(select t) B⁰ … B¹⁵ t), where Θ = G G with G = λr y.y(r r y). Each Bʲ ignores its last argument and gives a literal tag template using w for the enumerator in J. The selector returns a projection on fresh variables. The alternatives fit in sixteen places. They require the raw tag, tags 1 through 4 on literal data, and tags 3 and 4 on arbitrary decoded inputs. Raw terms are [decoded from syntax](literal-return.md#why-the-list-has-the-required-literal-reductions) and unused places can duplicate templates. Different choices of raw code on each side use the same template with a computed parameter.

By [Dispatch.stops](../formal/FrontierResearch/LiteralReturn/Dispatch.lean), every reduct of an endpoint program either has its address last up to conversion or reduces from the **actual printed tag**. In particular tags 1,2 use literal Z on decoded raw expressions. For them and the selected tags 3,4 assign that literal pair, reversed for 2,4. For a raw tag assign the pair literally inside it. For the other tags 3,4 assign qᵢ or qᵢ* even if the actual input expression is a decoder converting to Xᵢ. At each link the two assignments agree up to E. This uses only coordinate conversion and the displayed E-links. The assigned pair is a function of the source syntax since raw tags are abstractions and endpoint programs are applications with distinct last numerals.

Let g(X,p) record the printed tag 3 arguments X with assignment p and tag 4 arguments X with assignment p*. Record the expressions as actually printed. The relation is c.e. and is contained in

    f(X,p)   iff   (X literally Z(p) and p ∈ S)
                    or (X = Xᵢ and p literally qᵢ for some i).           (2)

In the first clause, the printed raw pair is in S by saturation. Each f entry gives both links up to β by the request for its pair or index. The tags 1 and 2 do not enter g.

## 3. Why the computations have the stated effect

### What follows from a successful test

If the second test wins then Xᵢ = Z(qᵢ). This also holds when the third wins. Indeed the two unconditional links give U Xᵢ = c(qᵢ), V Xᵢ = c(qᵢ*). The totalizer gives qᵢ E p and we have preservation of E. Thus

    Xᵢ = H (U Xᵢ) (V Xᵢ) = H c(p) c(p*) = Z(p) = Z(qᵢ).

In either case qᵢ is in S. No converse to E preservation was used. A pointer to j < i gives both Xᵢ = Xⱼ and qᵢ E qⱼ. Follow pointers to the end. Every selected input has a positive test, so its answers are selected pairs with the displayed equality. At an unselected input the only possible returns are pointers. These end at the least index in that input class, since every other index can point to it. Thus for f(X,p), f(Y,q), X = Y,

    p E q    or    (p,q ∈ S and X = Z(p) and Y = Z(q)).                 (3)

If X solves X = H (U X) (V X) for an H as in part 3 of §1, then every index for X has a positive test by the third clause. An endless wait at the least index is impossible. Hence X is selected. The two selected equations now give the precise solution set in part 3.

### The actual kernel

Write r for the relation on the right of (1). It is an equivalence preserved by reversal. For the mixed transitivity cases use saturation and E preservation. For the reversal case, equality of data implies equality of exchanged data by application of L. A pair in r gives equal first labels by E preservation or slot recovery.

For the converse take two literal labels with a common reduct P. Use [Links.extract](../formal/FrontierResearch/Links.lean). Its path contains the two raw sources and literal endpoint programs only. It uses printed links and joins of sources at terms with fewer nodes than P. Count variables, applications and binders. Induct on the number of nodes of P for **all pairs at once**. Compare the assignments along the path.

* Links preserve E. Two pending endpoints in a join must have the same address. A pending application cannot be an exposed tag, which is an abstraction.
* Exposed tags must have the same index by projection and distinct normal forms. At 0 project twice to obtain coordinatewise equality.
* At 1 or 2 project to a smaller join of the two literal slot terms and then to a smaller join of first labels by [encSmaller](../formal/FrontierResearch/TwoClasses/Return.lean). Use induction, then simultaneous reversal for tag 2.
* At 3 or 4 project to a smaller common reduct of the **printed arguments**. Equation (3) gives r on the assignments, with reversal for 4.

This gives r across the path, proving (1). The same calculation works with any reversal-stable equivalence containing E in place of r, provided the joins at 3 and 4 of size below the original bound preserve it.

For nonempty S apply part 3 of §1 with H = λu v.T(u,v). Then R fixes exactly the selected data. If U Z(p) = c(p), the joint law and reversal of (1) force V Z(p) = c(p*). The same argument starts from V. Thus Z(p) is selected. Applying (1) to the equal first labels and using saturation gives p in S. This proves the agreement assertion even on a collapsed list.

## 4. The count and the controls

Suppose S contains a pair E-related to its reverse. Apply the third test with H = λu v.T(v,u). The fixed classes on **all closed inputs** are precisely

    { Z(p) | p ∈ S and Z(p) = Z(p*) }.                                (4)

No other class in D, off D or unsolvable is fixed. The formula is unconditional under the stated condition on S. If S contains both distinguished blocks and the kernel is exact, the two blocks give two different data and exhaust (4). When S contains all pairs, R is a retraction regardless of extra identifications by (1) and both data equations. Then F² = R, F³ = F pointwise. The exact case would answer C016 and give a negative answer to [Q001](../research/questions/Q001.md).

### Either one, then both

For S just the block of a₀ or just the block of a₁, the second disjunct of (1) implies E. This constructs an exact classifier in each case. U,V have the joint law everywhere and get both answers right at precisely that chosen datum. F has exactly one fixed class.

For S the union of these two blocks there are two alternatives.

| Condition | Kernel | All fixed classes of F |
| --- | --- | --- |
| A ≠ B | Exactly E | Two, represented by A and B |
| A = B | E with just the two distinguished blocks joined | One, represented by A |

Neither case yields the data law for U,V. Already p = (I,e₂) is missing. Section 7 rules out **any** replacement for this C. Finding the first alternative would still answer Q001 by the all-input count. There is no proof here that it occurs.

Here are further checks in this two-block case. At an unselected input the least index i has answer (Wᵢ lᵢ,Wᵢ rᵢ) with Wᵢ zero. In a reduction of Wᵢ t the root is never contracted. Thus equality of two such terms at idle indices gives equality of the last arguments and of the operators. The two coordinates differ and cannot equal any eⱼ. Their E-block is ordinary coordinate equality and is outside S. Two such blocks agree only for the same i by the second part of the markers. They cannot be each other's reverse by the first part.

It follows from (1) that R is injective on closed classes. Equality on selected inputs is reflected since they are fixed. No idle answer meets these classes. Equality between unselected outputs forces the same least index. Also R X = F Y requires Y selected, since the reverse of an idle answer cannot occur. Consequently

    R(L X) = L(R X)   iff   X = A or X = B.

In the reverse direction use fixedness under both R and L at these terms. This tests commutation even where it fails. F itself always gives the reversed pair. It is injective since L² is the identity on slots. For any k ≥ 0, use H = λu v.Fᵏ(T(v,u)). Both A and B satisfy the target test. Part 3 of §1 shows that Fᵏ⁺¹ has no further fixed classes. In particular every periodic class is fixed. F³ = F cannot hold everywhere in this two-block construction, since F is injective and Ω is outside (4).

### The second pair still fixes infinitely many classes

The first-edge argument in [the direct list](literal-return.md#5-every-closed-input-and-the-fixed-classes) still applies. If M X is any label, the first edge away from B₁(X) must be a smaller join to an exposed tag 1. The programs are applications, B₁(X) is an abstraction and the other endpoint has index 0. Thus X equals a datum. Conversely the old links give the two correct answers there.

For F₀ X = T(N X,M X) take

    P(x) = T(J(B₂(x)),J(B₁(x))),   d = λw t.P(w w t),   Yᵢ = d d eᵢ.

Each Yᵢ is fixed. To compare it with a datum or with another Yⱼ choose a smallest common reduct for any such comparison with i ≠ j in the latter case. Before the two head contractions the last argument is still the normal eᵢ. No exposed slot has such a last argument, since each J-output has no normal form. Two pending terms require i = j. Compare two exposed slots by projecting a smaller join of their first J-outputs. The first edge leaving B₂(Yᵢ) must project a still smaller comparison of Yᵢ with Yⱼ or with a literal datum. Only tags 2 can appear at that edge, and every printed tag 2 has a literal datum inside. This contradicts minimality. Thus the Yᵢ are pairwise different and outside D. There are countably infinitely many extra fixed classes and countably infinitely many in total, by finite syntax. On D the fixed data are exactly all Z(p) equal to Z(p*). Every fixed class has a representative with a head normal form by unrolling a slot.

## 5. A smallest incorrect join and a failed priority rule

Let P be a smallest common reduct of **any** c(p),c(q) with p and q outside a common E-block, if such a reduct exists. By §3 with r = E and the same induction below this bound, there must be a pair of entries of g

    g(X,i),    g(Y,j),    X →* Q ←* Y,    |Q| < |P|,    ¬(i E j).

Here i,j are pairs. Otherwise every join used in that argument would preserve E. By (3), both pairs are in S, X = Z(i) and Y = Z(j). After interchanging the two sides if necessary we also have

    there is no r with i E r and Z(r) →* Q.                           (5)

Indeed if there were such a literal representative on both sides, the first slots would give a smaller incorrect label join. Thus at least one side comes from a general request Xₖ ↦ qₖ with X = Xₖ and i literally qₖ. Every literal selected entry already has the forward path. At k the finite chain of earlier pointers ends in an actual selected answer. It cannot end at a forever waiting index, since every representative of X is selected.

Conversely these two assigned entries at a common reduct with distinct E-blocks force failure by (3) and recovery. So exactness is equivalent to excluding these configurations. Condition (5) concerns the **same endpoint Q**. Confluence permits extending Q but there is no smaller-size guarantee after that extension. The [disjoint joins in A027](../research/approaches/A027.md) already pay for the individual joins on the path. They do not include those new extensions. The [cost estimate in A026](../research/approaches/A026.md#3-joining-a-path-costs-rounds) also does not let us charge the largest individual parallel cost for an entire composed path. No priority in time follows here from minimality in size.

### Forcing a merger with two valid choices

For S containing both distinguished blocks take H = λu v.T(v,u). Put X₀ = (λx.F(x x))(λx.F(x x)) and X₁ = F X₀. These are different syntax with X₀ = X₁. Both satisfy the third test with H even before identifying any answers. Both a₀ and a₁ pass its target equation by the ordinary E-links alone.

Reserve these first two indices. At 0 give first priority to that certificate for a₀, at 1 to the certificate for a₁, ahead of the earlier pointer. The certificates can be computed effectively. They use the displayed unfolding and the fixed raw links for the transposition, whose positions can be reserved explicitly. Verify the proposed finite certificates before using them and run the ordinary search on failure. No appeal to an unsuccessful search is involved. Then q₀ E a₀, q₁ E a₁ and the two rows force

    A = R X₀ = R X₁ = B.

For S the two blocks, this realizes the one-class alternative of §4. The same order fails for S all pairs. It also falsifies the inference that a finite first test, followed by a permanent stop on detecting A = B, ensures separation. Keep the four basic families, selected entries and just these two additional requests active while searching for that equality. Their finite derivations already imply it, so the guard can stop there. The total-coverage assertions for the infinite list are not being applied to the stopped one.

In contrast to [the wrong answer in A080](finite-return.md#5-a-certificate-supplied-by-its-own-row), **both** answers are eligible symmetric targets. The test avoids that particular mistake but still permits two conflicting choices on convertible inputs. This example tests the allowed priorities. It does not force this failure when both choices must be made in one common component process.

## 6. A necessary condition for any reader of such a list

This section uses the literal stage list with the five tag forms of §2. Allow arbitrary assignments to the two extra tags recorded in a c.e. relation g, unrelated to the computations of §2. Keep the literal stop conditions, normal distinct address markers different from I, raw assignments and E-related assignments across links. No exactness assumption or two-target condition is needed. Say a pair p is listed if g(X,t) for some X,t with p E t. For this definition record tag 4 with its **assignment reversed back** as in §2.

**Coverage theorem.** Suppose that for all p,q and every zero z some closed H gives

    H Z(p) = c(p),      H Z(q) = c(q),      H T(z K,z K′) = c(t)            (6)

for some t. Then every p is listed. In particular a retraction forces this conclusion by [Projection.necessary](../formal/FrontierResearch/Projection.lean). The old raw and literal data links do not count toward this coverage.

### Comparing with a slot

Use a theory r, an equivalence of closed terms containing β and closed under application in both places. Let p ≈[r] q be the equivalence on pairs generated by E, p with p*, and all coordinatewise r-comparisons. Orientation is temporarily forgotten. Let P be the theory generated by equating all slot terms. P still preserves all eⱼ in the strong sense x P eⱼ implies x = eⱼ by [Ground.exactWitness](../formal/FrontierResearch/RawChange/Ground.lean). In particular ≈[P] keeps a₀ apart from a₁. The property of being one of (I,δ),(δ,I) up to β is invariant under all its generators.

For M,N each a zero or I, let θ be the theory generated by T(M,N) = Z(p). Assume that no g-entry has pair ≈[θ]-related to p. Then for any H,

    H Z(p) = c(p) and H T(M,N) = c(t)    imply    p ≈[P] t.               (7)

Use the indicator h of the ≈[θ]-class of p. It respects E and reversal, agrees on θ-equivalent coordinates and vanishes at every g-entry. I claim that c(t) ≡ c(u) in θ implies h(t) = h(u). This will give (7) by applying H to the generator and using θ contained in P.

Here are the details of the claim. Use [finite paths in one extension](theory-return.md#3-reading-a-proof-with-one-equation). There is a chain of length n between reducts of the two terms. Each step is structural except for whole slot replacements using the two columns of the added equation, with column exchange and simultaneous reversal allowed. Conversely comparison by any such path implies equality in θ by [Exact.sound](../formal/FrontierResearch/TheoryReturn/Exact.lean). Induct on n and then on the size of the left label reduct, for all pairs at once.

Give each source the weight h of its assigned pair. The [stage weight argument](../formal/FrontierResearch/TheoryReturn/Weight.lean) needs equal weights across links and on sources with reducts compared at this chain length and smaller left size. Link equality holds by E. Check the latter condition at the stops.

* Two programs still carrying their addresses agree in the last number. A normal address cannot compare to either first column cell since these are zero or I. It cannot compare to either second column cell since no J-output has a normal form. Hence [pending](../formal/FrontierResearch/TheoryReturn/Stops.lean) projects the last argument across the chain. A pending application cannot compare with an exposed Church pair.
* For two exposed tags, project the pair and compare indices. Normal rigidity forces the same tag. At tag 0 project once more to get θ-equivalent coordinates. At tags 3 and 4 both weights are zero.
* At 1 and 2 use the first cells of the literal slots. If there is no whole replacement, these cells compare structurally at the same length and a smaller left size. If there is one, the [two ends of the chain](../formal/FrontierResearch/TheoryReturn/Boundary.lean) each reach a column with fewer steps. Neither first cell can reach a zero or I, since it is a J-output. Therefore both compare at shorter length to one of c(p),c(p*). Induction gives equality of weights in either case. Reversal of assignments at tag 2 has no effect.

These are exactly the hypotheses of the stage calculation. This proves the claim. The symmetric indicator allows both second-column cells to give the same weight. No cancellation rule for arbitrary applications is used.

### Two omissions with a common probe

A finite set of c.e. predicates on closed syntax each missing an entire β-class misses a common zero by [the avoidance argument](zero-return.md#2-all-zero-arguments). For use here one can totalize a search on its own syntax that returns a fixed missed representative on a hit of the corresponding predicate, or Ω on a binder reduct. Confluence and the choice of representatives exclude every return. The predicates need not be decidable.

Suppose some ordered pair is missing from the listing. Apply avoidance to the two tests for whether the projections of a closed term are listed in one order or the other. Each test misses the class of a Church pair, using the omitted pair in the respective order. Obtain a pair u missing in **both** orders. Repeat the two tests together with membership in the ≈[P]-class of u. The third test is c.e. by finite derivations and proper since a₀,a₁ stay apart. This gives v missing in both orders with u and v unrelated by ≈[P].

Now for p = u and p = v separately consider the c.e. test on z

    some g-entry is ≈[θ]-related to p,    θ generated by T(z K,z K′) = Z(p).

It misses every z converting to ⟨c(p),c(p*)⟩. There θ is β, and ≈[β] just means E in one of the two orders. Use avoidance for these two tests together to find a zero z. Both z K and z K′ are zeros. If (6) held at u,v,z, then (7) in the two separate theories would give u ≈[P] t ≈[P] v, impossible. This proves the coverage theorem. The same proof excludes even separate proofs in the two extensions with one common answer t at this input.

## 7. Application to every proper choice of S

Suppose p is outside S. Its reverse is outside S too. A listing for either order must come from an input whose least index waits forever by (2) and §3. Its pair is E-related to that idle pair. Section 4's marker argument applies to any two such waiters, regardless of S. They cannot have reverse E-blocks. Hence at least one of p,p* is missing from the ordered listing. The coverage theorem rules out (6) on all tests and proves the remaining implication of part 4 of §1. This argument works even if **some** idle pairs lie in S. It never infers that an idle pair lies outside an arbitrary S.

For the two-block choice one can use concrete tests without any avoidance theorem. Put pⱼ = (I,eⱼ), j > 1. Its ≈[P]-class consists of pⱼ and its reverse up to coordinatewise β. This follows directly on the generators by preservation of the eⱼ in P and separation of the E-block. Neither a selected answer nor a pair of zeros can land there. Thus (7) applies at every T(M,N) with M,N each I or a zero. Agreement on Z(p₂) and Z(p₃) forces a miss at **each** such input, including T(I,I). This works in both alternatives of §4.

For an infinite test, take the E- and reversal-closure of a₀,a₁ and all

    dᵢ = (T(eᵢ₊₁,I), T(I,I)),    i ≥ 0.

These are the [additional required inputs from issue 124](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d36c54f2fb26fd560929afb01ebff7f9cc478d2f/notes/label-fibers.md#2-what-a-map-can-do-at-x-and-y) up to notation. They are proper and pairwise distinct by slot recovery. No slot equals an eⱼ. Otherwise every slot would equal that witness by preservation in P, contrary to slot recovery. Hence p₂,p₃ are still missing, and the same concrete obstruction applies. This builds a joint pair realizing all those **equations** at the specified data, but does not guarantee separation among those data. The exact count formula is (4). If A ≠ B and no dᵢ is identified with its reverse, it gives exactly two even without separation of every dᵢ from every other one.

## 8. Verification and remaining problem

The arguments here use ordinary mathematics and the following conditional results in [AnchorRows](../formal/FrontierResearch/AnchorRows/). The files have no dependency on unmerged first-round code.

| Modules | What Lean checks |
| --- | --- |
| Pins, Table | Positive link implications, common reduct induction and (1) from the table and assignment hypotheses. |
| Feedback, Count | From the search alternatives and positive links, the earlier-index induction, the exact solution set for H, (4), the agreement set and the criterion for exactness. |
| Alternatives, Support | One or two fixed classes, the effect of conflicting assignments, the conditional full case and (5) at a minimal bad endpoint. |
| Invariant, Orbit, Coverage | The comparison with one extra equation, ordered coverage from (6), and the obstruction from one omission given the explicit search hypotheses. |
| Markers, NormalTests | The ordered gap at every proper choice, equivalence with existence of replacements, and the concrete test without search hypotheses. |
| Dynamics | Injectivity of R in the two-block case, exact commutation test and all positive periods of F. |

The ordinary construction supplies `Table.Tape`, `Feedback.Search`, `Table.Subrow`, `Invariant.Marks` and `Markers.Marked`. Lean does not construct the program indices or the list. For `Coverage.Searches`, the predicates on a code z are the two listing tests on its projections, membership of that projected pair in a specified ≈[P]-class, and the test for a g-entry in the ≈[θ]-class of a specified p. Each has a finite certificate for the enumeration of any entries used, all β-conversions and the finite trees generating the relations. The ordinary proof uses this c.e. fact directly. The internal `Histories.Search` witnesses for these tests are premises in Lean. The special priority construction, the count for M,N, the infinite dᵢ example and the guard with finite activation are ordinary arguments. No independent review or shared audit is claimed.

At the [Lean revision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/5bbda8ab2d1f445334d95de7a30cff3beb814fb6) a fresh isolated build with Lean 4.33.1 and kernel replay passed for all twelve modules. There were 120 named theorems with matching statement and axiom reports. Eight used no axioms, 54 used only `propext` and `Quot.sound`, and 58 also used `Classical.choice`. No additional axiom appeared. Run from `formal/`, with one Lean worker in a separate checkout.

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.AnchorRows.Dynamics
for unit in Pins Table Feedback Count Alternatives Support Invariant Orbit Coverage Markers NormalTests Dynamics
do
  mod="FrontierResearch.AnchorRows.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/AnchorRows/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

The [repository handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/127) records the final branch tip and the clean `python3.12 scripts/reproduce.py --output <fresh-directory>` check. No bounded failure is used for a negative conclusion. Such failures are UNKNOWN.

**Remaining problem.** A proper selection in this construction cannot solve C016. For the complete selection one needs an order of actual assignments preventing the first collision of §5, or a different classifier. In particular can the assignments be coordinated so that every conflicting join of printed arguments has both forward paths to that very endpoint from representatives of the respective blocks? The two-choice control shows why individual correctness of each assignment cannot establish this. Neither impossibility for all classifiers nor an exact example with both laws has been proved. Q001 also remains open.
