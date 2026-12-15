# Observing a hidden argument throughout the image

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733493531) · [One anchor](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733548654) · [Nested tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733643180) · [First extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733689167) · [Single application](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733775779) · [Control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7733917236) · [Review](../reviews/one-zero-anchor.md)

Call a term a **zero** if it has no abstraction reduct. Let F be closed. We prove the following restriction on the original fixed set, including all nonnormal terms.

**If F takes even one zero value and has only finitely many fixed classes, every output of F gives the same answers to the tests below.** Use any closed input, including one that is neither fixed nor eventually periodic. Only **one** application of F is needed. Thus the same answers hold throughout the periodic part. Conversely a discrepancy forces countably infinitely many fixed classes of F itself.

The tests include the ordinary tree of binders and applications with permanently inactive operator. They can also open a self-application and read arguments which that tree never displays. The extracted terms may be applied to each other before testing again. The proof combines the [directed cost drop](join-cost.md#1-what-changes-when-we-apply-f) with a new lifting argument using [ranks and supplies](open-speed.md#2-transporting-a-supply-of-an-argument). Compare the [eventual tree theorem](hidden-demand.md#1-results), which applies more generally to unsolvable fixed points. Section 6 gives infinitely many fixed classes agreeing even under the new tests. These are ordinary proofs. [TLCA 25](../research/problem.md) is open.

## 1. The tests

Write Ω = (λy.y y)(λy.y y). Work with finite β-conversion, including on terms with specified free names. Start with the output F t. At any time we may retain terms, form finite λ-expressions with them, use ordinary substitutions for free names and introduce fresh local variables. The test program does not receive t separately. It may do the following.

1. Read a variable, open a lambda at a fresh name or split an application whose operator has no abstraction reduct. Read either or both children. These rules apply up to β. A term can also have none of these displays.
2. Test equality to Ω.
3. Test for a presentation

       P P,           P = λx.R(x)(x x),           R(P) =β Ω.              (1)

   In case of success return the **open** R(x) at a fresh x, with its other free names retained. It is either Ω up to β, giving arity zero, or has head x with k ≥ 1 arguments. In that case these arguments are available separately by rule 1.

Use only finitely many steps in any one observation. Choices may depend on earlier answers. The tests are semantic. In particular there is no requirement that failure of (1) be recognizable by search. The result concerns the shapes, variable names, arities and successes or failures of the tests. The returned subterms themselves need not be β-equal. Testing equality of two arbitrary returned values is outside these rules.

The [guard comparison and Ω lemma](open-speed.md#5-a-computable-invariant-on-the-promised-inputs) apply with any additional rigid variables. In the Ω lemma a head other than the substituted variable cannot become Ω. In (1) the operator R(x) has no abstraction reduct, since such a reduct would persist in R(P). Consequently every reduct of P has the form λx.R′(x)(x x). Every reduct of P P consists of finitely many applications with operators convertible to Ω, followed down the successive right children by a **pending** application of two reducts of P. At a root contraction with two different reducts of P, substitute the right half in the left guard and duplicate that right half. The new operator still equals Ω. At a common endpoint the number of preceding applications is determined since a pending operator is a binder. The halves then agree by conversion and opening their binders gives open agreement of the guards. This proves that the test is well defined. See [the classification](open-speed.md#4-reading-the-finite-binders) for its relation to one-step production.

## 2. A single anchor

Here is a direct preliminary result without a finite-count assumption. Suppose G takes a closed zero A ≠β Ω to a value with presentation (1). Then openly

    G z =β Ωⁿ z     for some n ≥ 0,          or G z has presentation (1).   (2)

In the second case R can depend on z. Its equation holds with z free, and the arity is the same as at A.

Join G A to the given presentation and advance each operator before the pending pair to literal Ω. Mark the input A along the path from G A. The exterior steps replay with the marks replaced by z, since no reduct of A can act as a binder. A surviving mark cannot lie in Ω. Its proper parts are normal and Ω itself is excluded. A mark covering the pending pair or a whole suffix therefore leaves exactly Ωⁿ z. Otherwise the marks are inside the halves. They cannot cover a binder or any node containing its local x free. The two restored halves have the form

    P₁(z) = λx.R₁(z,x)(x x),            P₂(z) = λx.R₂(z,x)(x x).

In the arity-zero case first reduce both guards to Ω. In the positive case only the arguments at head x can have changed. Both R₁(z,P₂(z)) and R₂(z,P₂(z)) reduce to Ω at A, so both do so **openly** by the same marking argument with endpoint Ω. One contraction leaves Ω applied to P₂(z) P₂(z) up to β. This last term without the prefix is Ω-fixed, proving the second alternative. We have not inferred that the two restored halves agree.

Only the **right** half is safe here. Let D = λa b c w.Ω, Tₜ = λs.s D t, Pₜ = λx.x Tₜ (x x). Then P_z P_A =β P_A P_A openly, since T_z T_A reduces through D D A z to a constant returning Ω. At z = A the left T_A in the two equal halves appears to give a path to the marked input. That copy is discarded in the actual open equation.

If even one G-periodic point has presentation (1), the point is a zero different from Ω. No open G z can reach an abstraction in this case. Thus G takes zeros to zeros, by lifting any proposed binder computation. Its cycle cannot pass from a zero different from Ω to Ω, since that would make G constant at Ω by marking. Apply (2) at the predecessor on the cycle. In the power case G fixes every Ω-fixed class, an infinite set by [the injections](open-speed.md#5-a-computable-invariant-on-the-promised-inputs). Otherwise the entire image is in the same arity, even before a count assumption. In arity zero G is constant. The same-arity condition alone leaves many possibilities.

## 3. Which operations preserve the comparison bound?

Write d(U,V) for the least number of parallel rounds from U to a common reduct with V, infinity in the absence of a join. The other path has no bound. We use the [diamond and simultaneous substitution rules](positive-rate.md#1-rate-and-return-time). Advancing the source is free, chaining adds costs, and simultaneous substitutions into a comparison use the maximum cost of the several comparisons.

**Exact projection.** Suppose U and V are written as in (1), with guards R and S. Then

    d(R(x),S(x)) ≤ d(U,V).

Take a common reduct and follow the right half of the pending pair in §1 on the charged path. In any one round the half reduces by at most one round if the pending root stays. If the root contracts, the new right half is exactly the old right half after that round's internal steps. The newly created pending application cannot contract in the same round. Earlier exposed operators cannot consume their arguments. Thus at the common endpoint the common right half has cost at most the given budget from the initial one, with an unrestricted path from the other side. Open the two binders. Since the operators R(x) and S(x) cannot become binders, their comparison inherits that budget. The same reasoning without the pending pair applies to ordinary applications with binderless operator, and to binder bodies.

Suppose F takes a zero value and has finite fixed count. Then F z cannot expose a binder, and it cannot reach head z by [C002](../research/claims/C002.md). Its infinite head computation therefore persists on every filling. In particular **all outputs and all fixed points are zeros**. If its closed action is constant the test theorem is immediate, so assume otherwise. The identity action has infinite count. Hence F is genuine in the sense of [A129](join-cost.md#1-what-changes-when-we-apply-f).

With z fresh call a template B(z), possibly with additional free variables, eligible if there is a finite c depending only on this template and F such that for all **β-convertible closed fixed inputs** X,Y,

    d(B(X),B(Y)) ≤ d(F X,F Y)+c.                                        (3)

The restriction to convertible inputs matters. We do not compare two inequivalent solutions at finite cost. The eligible terms include F z and terms independent of z. They are closed under the following operations.

* Change to any openly β-equal presentation, by chaining with two fixed open comparisons.
* Form applications, abstract local variables and perform simultaneous substitution on those variables, using only eligible ingredients. The maximum rule keeps a single additive constant.
* Open a binder or split an application with a binderless operator at free z. The latter stays binderless at X and Y since both are zeros. Apply exact projection.
* Extract the guard of an open presentation (1), again by exact projection.

**The variable z is ineligible.** By [A129 §1](join-cost.md#1-what-changes-when-we-apply-f) there are closed fixed terms Xₕ for all natural h and a fixed b such that whenever h ≠ k and Xₕ =β Xₖ,

    d(Xₕ,Xₖ) − d(F Xₕ,F Xₖ) ≥ h−b.

There are matches with arbitrarily large h by finite count. This contradicts (3) at z. In particular no eligible expression can reach head z, since an open variable spine splits by the ordinary rule.

This is also a test without a zero output hypothesis. For any genuine F a derivation of (3) at z contradicts finite count. When using ordinary application projection in that argument one must establish the absence of a binder on the relevant fixed fillings. A path that works only on two proposed inequivalent answers does not supply the comparisons.

## 4. A presentation at any one filling

We need to lift a positive test to an open template even when the supplied term can expose a binder. Let B(z) be eligible. An ordinary path can change representatives, enter a binder body or take either child of an application whose operator has no abstraction reduct. Every term reached remains eligible. In particular none can reach head z.

**Ordinary displays are uniform.** A weak head computation of any such term replays on every filling until a binder or another variable head, or forever. At an application, a left term which can reach a binder still can. A left term without an abstraction reduct cannot gain one under substitution. Otherwise the head computation of that left term must first reach z, giving an ordinary path to z. Thus the first semantic display as in [open-speed §1](open-speed.md#1-observation-and-cost), if any, occurs at exactly the same step. These checks apply again in each opened child. Equality to Ω at one filling implies open equality by the [Ω lemma](open-speed.md#5-a-computable-invariant-on-the-promised-inputs), since head z is impossible.

**Hidden display.** Suppose B(T) has presentation (1) for just one closed T. We prove that B(z) has such a presentation openly. Observe the successive semantic displays of B(T). The open calculation at B(z) gives the same segments with the same head steps. Every displayed left child is Ω by conversion at T, hence Ω openly. When replaying the open labelled trace on the filling, give it initial zero labels. Substitution preserves the rank of each existing head contraction, and carries every fresh token on the corresponding roots. The filling is never activated on the chosen head paths. In particular the supply edges and ranks for these events are identical.

Join B(T) to its presentation. Choose d larger than all ranks contracted from B(T) to that common term. Consider the projection of [open-speed §2](open-speed.md#2-transporting-a-supply-of-an-argument). The common term consists of a finite prefix followed by two reducts of the same P. Its sufficiently late trace has one event in each layer, of unboundedly increasing rank. Indeed both halves have the form λx.R′(x)(x x). After one step the right half supplies both halves of the next application. At each late layer i the event supplies a token to the consumed binder in **both** layers i+1 and i+2. For the second token occurrence follow the copy in the argument which is then passed on through substitution.

Every event from B(T) of rank ≥ d survives to the common term. Conversely every sufficiently late event of the common term comes from one of those events, since its rank in the inherited labelling tends to infinity. Now perform d complete developments of the **open** B(z). These retain exactly the events of rank ≥ d of its head trace, with layers and the supply relation between surviving events intact. In particular the developed open term itself has, beyond a finite prefix, one event per layer with the same two supply edges. This argument never commutes complete development with an arbitrary filling.

Reset labels at that late start. Each event is a root contraction, since a semantic segment ends at the first application with binderless operator. Its result therefore has a displayed operator and a payload which is itself a pending application. Consider the fresh token of one step. It cannot reach a later binder through the display root. The next consumed lambda bearing it must be an **entire inserted argument**, as there is no intervening step. That argument is a binder, so the new pending application was already specified by the body of the old half. Its operator position was the bound variable. The inside of the new binder predates the token. To supply the token to the following consumed lambda as well, the new operand must therefore be a second copy of the same binder. Indeed in this single-step regime no calculation occurs inside an operand, and a binder below its root could not have acquired that fresh token. This forces the literal subexpression x x.

Hence after this step the pending pair consists of two identical halves. The next step uses one of them in the form λx.R(x)(x x), with R(P) =β Ω openly by the left-child test above. The whole finite prefix collapses by Ω-fixedness, proving (1) openly. At the fresh x the Ω lemma gives either R =β Ω or head x with positive arity. Both alternatives and the argument count survive every filling. This completes the lift.

## 5. All tests together

Run any finite observation from an actual output F t. Maintain eligible representatives with z free for every intermediate value. The ordinary and hidden lifts give exactly the same branch at every filling. An extra success at another filling would lift as well, so negative answers are uniform too. After a successful lift the corresponding subterms are eligible by §3 and the uniqueness of the decompositions. Application, binding and local substitution preserve eligibility. Induction proves the assertion of the introduction. For a fixed input to a periodic orbit, use its predecessor to see it as an output.

One can even take a finite list of intermediate values from a single successful calculation and apply an external computable β-invariant test that is total on those tuples throughout the image. The tuple comes from fixed templates with z free. Closing the local parameters by abstraction, composition with the templates gives a total invariant on all closed inputs, hence is constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). Totality on the fixed inputs alone is a different premise. A classifier supplied by a finite exact list is only guaranteed there.

## 6. Two tests of sharpness

Let B₀ = λu v.u and B₁ = λu v.v. Define literal expressions

    D = λa b c d e w.Ω,       Tᵢ(s) = λq.q D Bᵢ s,
    Pᵢ(s) = λx.x Tᵢ(s) (x x),       Eᵢ(s) = Pᵢ(s) Pᵢ(s).

We have Tᵢ(s) Tᵢ(s) →* D D Bᵢ s Bᵢ s →* λw.Ω, and Pᵢ(s) Tᵢ(s) →* Ω. Hence Eᵢ is in (1) at arity one for every s. The hidden test sees Bᵢ and s by opening the guard argument Tᵢ(s). The ordinary application tree sees Ω and the same continued value forever. In fact no reduct of either term displays an operator other than Ω up to β at a permanent outer application.

Fix a nonempty binary word and compose its E constructors from outside in. Use the resulting closed operation on z, or put L(z) at the bottom instead, where

    D₀ = λw u.w w u,                 L(z) = D₀ D₀ z.

Every reduct of L(z) is an application with a binder-producing operator and last argument a reduct of z. Indeed its two head stops repeat, with operator D₀ D₀ or λu.D₀ D₀ u. Use exact factorization to the endpoint. It has no abstraction reduct and no display with binderless operator. It is never Ω. The operator cannot reduce to λu.u u, since with u free the left child of any reduct of D₀ D₀ u reaches a binder.

**Infinitely many fixed points.** Write C(z) for either composite. Set W = λw v.C(w w v) and Y(t) = W W (Ω t). These are fixed for the operation C and inject all closed labels into its fixed classes. Suppose otherwise and minimize the size of a common reduct at inequivalent labels. Before unfolding, a pending term has a binder-producing operator and last argument a reduct of its zero tag. By exact head factorization all other endpoints are reachable from the actual C(Y(t)). Its exposed outer operators have no binder reduct, while at a pending pair its operand is a binder. Thus neither possibility can meet a pending tagged call, and two pending calls force equality of tags and labels. At a join of two exposed outputs follow the right pending halves as in §3. Inside the rigid spine of Tᵢ take the last argument. This gives a smaller common reduct of the next pair of inputs. Repeat down the word. At L take the last argument by the head-stop calculation above. We obtain a smaller common reduct of the original Y calls, a contradiction.

L itself has infinitely many fixed classes too. Use W = λw v.L(w w v) with tags λa.t for arbitrary closed t. A pending operand is now a binder, whereas the exposed operand is a reduct of a fixed point of L, hence a zero. The same descent applies.

**What the tests detect.** Take two words of the same positive length first differing at any chosen position. Every operator making even one fixed output from each construction periodic must have infinitely many fixed classes. Indeed it takes a zero value, and the two periodic values give different Bᵢ at that position. They have the same first arity. The word length is unbounded.

**What they miss.** All outputs for one fixed word with L at the bottom agree on all the tests in §1. We give the argument since merely agreeing down one infinite spine would be insufficient.

Let U vary among closed zeros different from Ω having no application display with binderless operator. This includes every L(t). Start with any context of U and use a free z for U. If a variable, lambda or permanent application displays at one filling, lift its reduction by marking that U. A whole mark cannot give any such display by the definition of U. In the application case the left child remains binderless on every other such filling. Indeed it cannot reach a binder openly, and substitution of zeros cannot create one. Thus the branches and the opened templates are uniform throughout this family. The Ω test lifts by marking as in §2. A positive guard test lifts by (2), whose marking proof works also with extra local variables. The power alternative would force U itself to be Ω-fixed by cancellation, contrary to the absence of an application display. Recombine the templates and continue. This proves uniformity for arbitrary finite tests, including arbitrary contexts of the word applied to U.

Consequently even these strengthened observations cannot by themselves witness all infinite fixed sets. The unresolved question for the finite-count argument is whether two inequivalent solutions agreeing on every such test must still occur in an inseparable pair for classifiers defined only on fixed inputs. The examples proving agreement here have explicit injections and hence such pairs. No general implication is proved.
