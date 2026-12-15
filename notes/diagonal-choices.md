# Independent arguments, one extra field and a decision on fixed inputs

15 December 2026 · [Question and plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7725295938) · [First example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7725382037) · [Review](../reviews/diagonal-choices.md)

Work modulo β alone on arbitrary closed terms. Let I = λv.v, K = λa b.a, Ω = (λv.v v)(λv.v v). Take the closed injection

    F = Ω I.

It acts by F x = Ω I x. Confluence and the rigidity of Ω give injectivity. This operator does not expose its input at the head.

**Results.** Allow a choice to use any number of separate arguments in a presentation of F that agrees with F on closed diagonals. Even **all** such choices miss infinitely many disjoint closed injections into the actual fixed classes of F. One additional constant argument suffices to obtain these injections. Every computable invariant on all closed pairs (G,X) with G X = X has the same value on the examples and ordinary choices. With F fixed, a computable invariant separates them on a restricted promise. The restriction includes all the diagonal choices and all classes with a directed return, with a test on more general proofs.

The restriction matters. We do not have a classifier on every F-fixed input, or a finite fixed set of size greater than one. [Q001](../research/questions/Q001.md) remains open.

## 1. Every arity and every diagonal presentation

At arity k ≥ 1 a presentation H satisfies H z … z = F z at every closed z, with k copies. A choice Q satisfies

    Q h = h (Q h) … (Q h)

at every closed h. An ordinary choice uses k = 1. The two equations imply F (Q H) = Q H. Neither equation is assumed on a variable.

**Lemma.** The possible classes of H are exactly

    λx₁ … xₖ.Ω I xᵢ              (1 ≤ i ≤ k),
    λx₁ … xₖ₋₁.Ω I.

The second line includes F itself for k = 1. Indeed at z = Ω K the target Ω I z has only itself as reduct. Lift a reduction to this term from H z … z, using independent variables xᵢ for the inserted copies. A marked copy has only self-steps and cannot supply a binder. Its only possible surviving position is the final z. Some copy must survive since otherwise the diagonal would be constant. Thus H x₁ … xₖ reduces to Ω I xᵢ.

To peel off the initial arguments, whenever the operator before the last argument never reaches a lambda, the final argument stays separate. Then i = k and the preceding expression reduces to Ω I. It cannot itself end in another unsupplied variable argument since I is closed. In the other case a binder can be exposed before the last application. More explicitly, apply the arguments one at a time. Either the operator at some step has no binder reduct, in which case all remaining arguments persist and the preceding reasoning leaves exactly the last one, or all k are consumed. Each exposed prefix can be reabstracted over the corresponding fresh variables, since applying a known abstraction just renames its bound variable. This proves the list without η. Its converse is direct.

Every resulting Q H is Y F for an ordinary choice Y. In the first case supply Q with λx₁ … xₖ.g xᵢ and abstract g. In the second supply λx₁ … xₖ₋₁.g instead. Conversely ordinary choices are included. In particular this reduction of arities is specific to the presentation problem. [At self-application](pointed-decision.md#4-unequal-times-at-self-application) even two independent arguments suffice to go beyond ordinary choices.

## 2. A repeated measurement

Use the [closure machine](pointed-tests.md#1-the-cost-of-an-observation) with one unit per syntax visit, keeping all aliases. For any fixed X, the computation is infinite with exactly two permanent pushes. The first operand is again in class X and the second is in class I. Indeed this holds literally in Ω I X and is preserved through conversion, by [the ordered argument comparison](long-arguments.md#1-a-configuration-preserved-by-conversion). The loop at Ω consumes all its own pushes.

Descend j times into the first permanent operand, starting with j = 0. Next descend into the second permanent operand. Write aⱼ(X) for the cost of this **last segment only**, from entry into that closure through displaying its first binder. It is finite and the sequence is computable on the fixed promise. To find the two pushes in a segment, one can simply wait for the second permanent push by the following positive test.

At a push check by simultaneous search for β-proofs on the inlined closures that the operator and operand have respectively the classes Ω I and X, or Ω and I. The two permanent pushes pass by conversion from Ω I X. Conversely a push passing either test is permanent since its operator has no binder reduct. The operator classes are distinct. Dovetail over the visits, and descend on the actual closure identified, without replacing it by its inlined syntax.

For any b-step conversion the aⱼ values change by factors at most 4ᵇ uniformly in j, by [replay through descents](divergent-cost.md#time-along-a-path-with-permanent-arguments). Thus boundedness is a class invariant.

Every ordinary choice at F has bounded aⱼ. In fact for a literal productive specialization p(F) each measurement is one. Productivity means that p(f) with only f free exposes arbitrarily many nested unary f heads. Its weak head path reaches f q(f) with q productive. This holds in particular for every pointwise choice by [A108](closed-choices.md#2-why-the-tests-can-be-repeated). At F the one pending operand is the continuation and the next permanent push is the literal application Ω I supplied for f. The closure for I is a binder already. Upon descent into the continuation the same reasoning applies. Inlining the environment there reproduces q(F) with the occurrences supplied for f still literal. Equivalently run with f rigid until that name is reached, at which point the inserted closed term is dispatched. No lookup is needed inside its stored I. This argument applies to productive specializations even when the input is not fixed.

## 3. The missing classes

For m ≥ 2 define, with uᵐ s meaning m nested applications,

    Cₘ = λd u w.Ω (u I) (d d (λs.uᵐ s) w),
    Xₘ(t) = Cₘ Cₘ I (Ω t).

Three driver steps followed by contracting I I and reducing λs.Iᵐ s to I give a directed return Xₘ(t) →* Ω I Xₘ(t). At level j the variable u has undergone j updates. The [same identity calculation](pointed-decision.md#4-unequal-times-at-self-application) gives

    aⱼ(Xₘ(t)) = 2 + sⱼ,             s₀ = 3,        sⱼ₊₁ = 3 + m (1+sⱼ).

Count an application and the final display in addition to the cost of u dispatching its supplied argument. The j-th roots therefore tend to m. Different m give disjoint images, none meeting any diagonal choice at any arity. They even miss every productive specialization of F up to conversion.

At each m the map is injective. In the segment at level j the setup push storing the field Ω t is completed after j+6 visits including its push and pop. The intervening work is two further pushes, j lookups of d and the three pops. The other completed pushes in the segment store terms with binder reducts, including the pushes in Ω. A sufficiently long field push survives any given conversion on the starting term, retaining the class of its operand. Hence equality implies equality of Ω t and Ω t′, which cancels to t = t′. The tag need not normalize.

### One more argument

Replace Ω in the body of Cₘ by a parameter h, keeping the field unchanged. The resulting Q(h) satisfies Q(h) = h I (Q(h)) even openly. With h = Ω one gets the examples. The family (h I,Q(h)) contains the examples at **the literal F** and reaches the unique solution of a constant operator at h = λa b.I. Using λx.h I x as the operator instead would miss F itself, since no η is allowed. Every classifier on the full pointed promise must be constant on this family by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). It therefore agrees with all ordinary choices, each of which also gives a family reaching the same constant operator.

Dropping I and instead testing at the bare operator Ω fails here. The analogous code with h (d d (λs.uᵐ s) w) in the body gives Q(h) = h (Q(h)) for every h, an ordinary choice. Even using (u h) in place of h gives the same open law since the initial u is I. Work **before** dispatch of the operator is allowed in a productive term.

## 4. From a fixedness proof to linear equations

Here is a computable test for boundedness of the aⱼ on a larger promise. It matters that the syntax visits are counted, including the lookups. It is different from the parallel dates of [A015](../research/approaches/A015.md).

**Positions.** For one finite syntax T use one coordinate per node, distinguishing occurrences. In the machine, each visit carries the position in T of the node being dispatched. A stored closure retains that position. At a head display, or after a chosen descent, we may count just the visits of the selected segment. Counts are column vectors.

For a reduction T →* U there is a nonnegative integer matrix M with rows indexed by T and columns by U such that for any corresponding finite segment

    visits(T) = M visits(U).                                               (1)

Indeed for one contraction make a word of positions of T at each position of U. Start with the unique retained source position. At the root of each copy of the operand prepend the lookup of the variable occurrence giving that copy. At the root of the entire contractum prepend the contracted application and its binder **before any lookup**. Leave all other words unchanged.

To check this inverse to deletion, the only entrance into the body root of the contracted binder is by its pop. The only entrance to a substituted operand root was by that particular variable lookup. This also holds for a stored operand because a push stores the unevaluated syntax and environment, with no alias chasing. If the body itself is the bound variable both prefixes occur. No deleted push supplies a permanent argument and no deleted binder gives a display. Thus expanding each visit by its word gives the old segment in order, even after earlier descents. Take multiplicities and multiply the matrices in path order. Distinct copies of a node need not have the same word.

**Two paths.** Given X fixed by F, take any p > 0 and join X with Fᵖ X. The exterior Ω I applications can only reduce by self-steps, so the certificate has the form

    X →* Fᵖ V,             X →* V.

Let B be the matrix for the second path. Let A consist of the columns for V alone in the matrix for the first path. For the measured segment let wⱼ be its vector at X and vⱼ its vector at V. Then

    wⱼ = B vⱼ,               wⱼ₊ₚ = A vⱼ.                                 (2)

Indeed after the first p descents along the recursive operands in Fᵖ V the closure is the literal V, with no new lookups. The measured segment lies wholly in it. All the vectors here count visits on actual runs. It would be incorrect to use the complementary columns of the first matrix for administrative setup outside that segment.

**A decidable sufficient condition.** Start with all rational row vectors on positions of X as E₀. Iterate

    Eᵢ₊₁ = { r : r A = s B for some s in Eᵢ }.

This descending chain of subspaces stabilizes by finite dimension. Test if the all-ones row e belongs to the stable space E. At success choose a rational linear map L on E with r A = L(r) B, by choosing an s for each basis row. This uses only linear systems. Then for 0 ≤ j < p,

    aⱼ₊ₙₚ(X) = (Lⁿ e) wⱼ.                                                 (3)

Use (2) inductively. Compute the first p vectors by §2. The test succeeds for B of full column rank, in particular for a directed proof with V = X and the right path empty. It can also succeed with a rank defect.

For clarity the boundedness of these integer sequences is decidable. They have one common rational recurrence obtained from the first linear dependence of the successive Lⁿ e. A bounded integer sequence satisfying a monic recurrence is ultimately periodic by repetition of a finite window. Here is a finite test of the converse condition and of periodicity.

Remove a factor zᵇ from the recurrence polynomial and discard the first b entries. The remaining recurrence has nonzero constant coefficient. In degree zero the tail vanishes. Otherwise its window map T is invertible over the rationals. For a window w, test whether Tᵐ w = w for some m > 0. Invertibility makes any eventual cycle a cycle from the start. Restrict T to the rational span of w,Tw,…, which can be found by linear algebra. On dimension d > 0 the test asks whether that invertible restriction has finite order. Choose an odd prime l not dividing any denominators of its matrix or inverse in this basis. Test powers through l raised to d². This suffices because reduction modulo l is injective on a finite cyclic group of these matrices. Indeed a nontrivial kernel would contain a matrix of prime order q of the form I + lᵃ U with a ≥ 1 and U nonzero modulo l. In its q-th power the first nonconstant binomial term has order a at l if q ≠ l and order a+1 otherwise, in some entry. The remaining terms are divisible by a strictly higher power, also for q = l since l is odd. This contradicts the identity. A zero-dimensional span already gives a zero tail.

### Which promise this gives

Search over equivalent representatives and proofs passing the test. Also search for equality to Y F for a closed Y passing the two positive period tests of A108. The latter search uses only finite certificates. Output the bounded label in that case, otherwise use (3) at a successful matrix test. All successes agree by conversion invariance. On the promised fixed inputs covered by at least one search this is a partial computable classifier, total there. It handles all the diagonal choices, every directed return in the class, and in particular every Xₘ(t), which gets the other label. The **same two labels cannot extend** to all pairs in the pointed promise by §3.

## 5. A failure at one proof is inconclusive

Let R = I I and P = (λv.v v) I. For a second tag reducing to R set

    T = (λz.I z) I.

Use T here with the reduction **inside its left binder** to R. Put

    W = λd w.Ω I (d d T),           X = W W P,              V = W W R.

The right path contracts P to R. In B the two variable-body positions of the resulting I copies have identical columns. On the left unfold X, discarding P, and take T to R as indicated in the new call. This yields F V. In A the two corresponding columns have different sums. The first body variable comes from z via contraction of I z, the other from a literal I. Thus e A cannot be s B. Nonetheless V itself has a directed return and its repeated fields are literal I. If W instead uses P in place of T, use the same right path. Now the left path is a directed return followed by the right path inside its tail. Hence A = M B for a matrix M and all rows pass despite the same rank defect. This illustrates why the test is existential over proofs. It does not prove that searching for another proof will always succeed.

The unclassified case is a fixed class with no known presentation controlling both visit vectors and no two-test choice giving it. Does every X fixed by Ω I have one of these presentations, or can a fixedness proof support growth that is not governed by a rational recurrence even up to constant factors? More generally the example excludes a transfer by diagonal choices alone. It does not exclude an operator with finitely many fixed classes above one.
