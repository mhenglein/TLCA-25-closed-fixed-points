# What a repeated fixed value must hide

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7797934997) · [Self application](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7797974502) · [Iterates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7798177100) · [General test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7798424162) · [Threshold](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7798603739) · [Review](../reviews/updated-calls.md)

What if a packet of the [synchronized encoding](observable-answers.md) is updated by the **answer to the call itself**? This still gives a closed injection of all closed β-classes into the fixed classes. Applying a suitable injective classifier to that answer makes the operator constant. We obtain tests for general updates and a necessary condition on an arbitrary operator taking a zero value.

Use finite untyped λ-terms with β alone. A zero has no abstraction reduct. A closed F taking even one zero value and having finite fixed count must have **one closed fixed class A** with the following property. Starting with F z at a fresh z, the rules of §3 can never yield z. They allow open β-conversion at any step. For example one can

* open a list label if its payload at A is unprinted,
* take the operand copied at every turn of an infinite head computation of the form below,
* for a call with an update, recover the packet after **every sufficiently large number** of updates.

One A must work for all lists, contexts, updates and successive tests, with no bound on the costs of the individual presentations. Section 4 gives a related test without the zero value hypothesis. These are ordinary proofs, including nonnormal terms throughout. We do not know that every operator with two inequivalent fixed points fails a test. [TLCA 25](../research/problem.md) remains open.

## 1. Two readings of the same term

Fix a closed zero class A. Define M(A) on templates E(z), with other free names allowed. Require one concrete term with no free z and **two** sets of marked positions, red and blue. Each marked subterm is closed, of class A. Within a colour the positions are disjoint. Replacing the red subterms by z gives E(z) up to open β, and so does replacing the blue subterms by z, independently. Either set may be empty.

Carry a mark on a whole subterm through interior reductions, and copy or erase it with that subterm in exterior reductions. Zeros cannot supply a binder across a mark. Require that **no common continuation by reduction ever puts opposite marks at the same root**, including at the start.

This last condition has an equivalent local test. Disjoint closed marks can never come to overlap. For a nested pair replace the inner occurrence in the outer term by a fresh w. Require that the resulting expression cannot reduce to w alone. Indeed any first coincidence of descendants within the outer term replays with the inner subterm frozen, since it is a closed zero. Earlier exterior steps could only copy or erase the entire outer mark. Conversely reducing to w lifts back to a coincidence. In particular if a pair could meet, the outer term would reach the exact inner term by **weak head steps alone**, by [factorization](../research/claims/C019.md) to w and substitution. Weak head reduction is deterministic, with no steps under lambdas. We call two terms comparable if one reaches the other by these steps, allowing equality.

Every further reduction of a witness still witnesses membership. For each colour the exterior steps replay on the corresponding open template. Thus if E(z) has any β-presentation R(z), we can continue the witness until **both** open readings are reducts of R(z). First join the red reading with R(z) openly, taking those steps also on the concrete term. Then do the same on blue. Any extra steps inside red marks leave the red reading unchanged.

It follows that z itself is outside M(A). Otherwise we can make both readings literally z, forcing coincident marks since the concrete term has no free z. Every term independent of z is in M(A). Membership survives open β, application, abstraction of other names and substitution of members for other parameters. Combine the witnesses literally after renaming. No marked position can receive a substitution internally since it is closed, and the local test is unchanged.

## 2. One fixed class for all tests

**Theorem.** Let F be closed, with a zero among its values. If F has finitely many closed fixed classes then F z belongs to M(A) for some fixed class A.

If F z has a closed reduct, choose its class. Otherwise F z has no weak head normal form. A binder would persist on every filling, and a variable head would give infinitely many fixed classes by [C002](../research/claims/C002.md). The infinite head run therefore persists on every filling. In particular all the values of F are zeros.

Let I = λx.x. In F replace each application M N recursively by e M′ N′ with e fresh to get a normal expression Fₑ. Its specialization Fᵢ at e = I reduces to F. Use

    V = λv e r.e Fₑ (v v e r),              X(t) = V V I t.

Take distinct closed normal tags t. Three head steps give I Fᵢ (X(t)), so each X(t) is fixed. Choose any class A containing two different tagged terms, possible by finite count.

Write U ⇒ᵏ W for k [parallel rounds](../formal/FrontierResearch/Directed/Budget.lean), idling allowed. Minimize k+l over pairs of reductions from two such differently tagged terms of class A to **comparable** endpoints, with k and l rounds respectively. Joins exist by confluence.

At least one reduction contracts V V. Otherwise both endpoints are unchanged. But one such raw driver cannot reach another by head steps. Its intermediate stops have arities two and one. From the third step on, the open head computation of I Fᵢ z never consults z and cannot lose every z since F z has no closed reduct. Hence a literal original X(t) persists. It cannot be a proper subterm of the other raw driver, whose only nonnormal proper subterms are prefixes of arity below three.

On each contracting side discard through the first round contracting V V. This leaves precisely the first head contractum since V and the tags are normal. On a side with no contraction discard nothing. The two remaining sources reach the respective I Fᵢ (X(t)) by head steps. Push these prefixes through the remaining rounds as in [copied front projection](recursive-receivers.md#projecting-to-the-copied-front). For one round a head redex either fires in that round or can fire next, with a round from the original contractum by parallel substitution. Iteration gives reducts of the two indicated applications within the remaining budgets, reachable by head steps from the comparable endpoints. They are still comparable by determinism.

Mark each input X(t) in its indicated application. Through the paid rounds any surviving mark is a reduct of that input within its side's remaining budget, by parallel substitution. Move the earlier endpoint by head steps to the later. These extra steps cannot enter a mark. Otherwise the corresponding open reduct of I Fᵢ z would reach head z. Thus the same internal budgets hold at this single concrete term. Use red for one side and blue for the other. The two open readings both give F z by conversion. If opposite marks could ever meet, §1 gives comparable marked subterms here, contradicting the minimum since at least one round was discarded. This proves the theorem.

The argument gives membership for **each** repeated class of this family. The assertion is existential with respect to the entire fixed set. An arbitrary prescribed fixed class need not arise from these drivers.

## 3. Reading terms in M(A)

The rules concern **templates**. At each use first take any open β-presentation of a member and advance both readings as in §1.

**Ordinary displays.** Open a binder at a fresh letter or take either child of a permanent application U V, meaning U has no abstraction reduct at free z. U also stays a zero with closed zeros inserted for z, since such insertions cannot supply a binder. Both open reducts have the indicated constructor. Restrict the common witness to the selected child, renaming opened binders together.

**Copied fronts.** Use

    front = λf g i y w.f f □ □ □ □,            stage = L B □ □ □ □,

where L,B are fronts and each square is arbitrary syntax in scope. Read B. Indeed each open reduct can reach a stage with its first operand reduced from B by the [same projection](recursive-receivers.md#projecting-to-the-copied-front). The infinite head paths cannot consult z. At the later of the two stages in the concrete computation the earlier reading still has a stage, since every later arity-five stop repeats its copied operand. Restrict to that operand.

**Unprinted payloads.** Take any one literal [A123 list](finite-without-return.md#2-normal-generators) J with closed prints. If J(P(z)) belongs to M(A) and P(A) is β-inequivalent to every print, then P(z) belongs to M(A). Additional free parameters in P are allowed. Use a fresh wrapper variable a.

In each open reading follow the original field a P(z). It travels whole, allowing internal reductions. Under the wrapper binder no closed mark can cover that field since it uses a. At least one old field survives in each reading. Otherwise the same exterior steps could lose an arbitrary replacement payload. Specialize z at A and compare with a printed payload, contradicting the [score](finite-without-return.md#reading-a-finished-forest) for the unprinted class of P(A). This argument works with external parameters left open. The forest calculation only needs payloads free of a and independent of its internal binders.

Continue the concrete term to a standard forest from J(P(A)), using confluence and the cofinal waves. In these waves just one structural field has an operand in the class of P(A), since a complete block forwards its old field once. Any surviving old field from either reading has an operand in that class. It cannot be inside a payload, since those omit a, or in a normal generator. At a generator field the operand specializes at its bound index to a print, while an old operand is independent of that index. Thus the fields coincide. Each open reading there still has its old operand up to β. Restrict to that operand to prove the assertion.

**Calls and updates.** Use any [path presentation](observable-answers.md#2-a-path-that-can-end-at-any-depth), up to open β. It consists of d stages with the next expression in the copied front as operator of an application at its third square. It ends in Δ Δ P r, with Δ = λv q.q I v q and P as there. Read the terminal program, name, update and each sufficiently late packet by the rule of that section. All belong to M(A).

To see this, take each open reading to a reduct of the presentation. The red one can be continued openly to a literal path by cofinality. Lift to the concrete witness. Any marks from red lie in loose slots, including update syntax and packet, since the open z can occur only there. Do the same now on blue. Red marks are still in loose slots by [agreement under reduction](observable-answers.md#reading-a-path). Indeed use the root bits there on the concrete path, which may overestimate where marks travel but retain every whole marked zero. Both erasures now have the same literal path structure at a common depth d′. Read at that depth and at any n ≥ d′ before reducing any of the substitutions. No substitution can enter a closed mark. Thus these readings have witnesses obtained by copying and substituting with both colours present. Agreement on the open paths proves the assertion. A constant update can erase the initial packet z altogether, so one cannot require that packet to belong.

**Starting at one filling.** In fact for a member E(z) it is enough that E(b) for one arbitrary closed b has a path. Here we claim an open path with arbitrary loose slots, including the program's loose slots. Apply [the projection through substitution](driven-returns.md#1-exact-projection-through-a-substitution). There is an open reduct with disjoint masks z N₁ … Nⱼ replacing pieces of that path, restored by reduction at b. This is the situation of [the head calculation for masked terms](recursive-receivers.md#which-parts-of-the-syntax-are-forced). Its only requirements for forcing the loose path syntax are that a member cannot reach head z, that one can open binders and permanent applications and that one can take the copied front. All hold here, since a free z spine would give z by taking left children.

Specifically at a stage two full blocks and the next use of the copied argument force both five-binder fronts and their two f positions. Read the field in the copied front. Its operator is a zero at b, hence also openly, so descend again. At a terminal use its first exposure and then the same projection twice more. The initial two binders of Δ and head q are demanded, as are the program binders and head e, both pieces of I and both fronts. In the copied field the leading v and its supplied value now drive the next exposure, using the second Δ. This also forces the q argument supplied to the next program. The subsequent exposure demands the forwarded v and q from the second Δ. As in the cited proof this forces the entire Δ Δ and v v q syntax. This calculation makes no demand on the packet or update. It therefore applies unchanged to general paths. In particular for E(z) = C[F z] under §2 the path test at **any** one input suffices.

### Consequence for tables

Let C be closed apart from its input. Take a finite nonempty family of closed inputs bᵢ and suppose C[F bᵢ] equals the [encoding](observable-answers.md#an-encoder) of tᵢ with program for Gᵢ. The operators Gᵢ may be different. Obtain a single open path as just proved. Its name B(z) and some late packet K(z) belong to M(A), with

    B(bᵢ) = Gᵢ,                K(bᵢ) = Gᵢⁿ tᵢ

for a common n by agreement and finiteness. The same two templates serve all rows. Conversely, given such templates closed apart from z, one can recover the encoded answers **from bᵢ** by the reconstruction in the cited section. This converse alone gives no program on F bᵢ.

## 4. A uniform threshold without any zero hypothesis

For any closed F with finite fixed count **greater than one** there is a fixed class A with this restriction. For every B ≥ 0 there is an N such that **no** derivation below gives z at cost ≤ B. The same N applies to every use of every rule in every derivation. We use a bound on changes of presentation here, which §3 does not need.

1. Start with F z and every expression independent of z at cost zero. Use application, abstraction of other names and simultaneous substitution on those parameters. Take the maximum input cost.
2. Change E to an openly β-equal E′ at extra cost d(E′,E)+d(E,E′), where d(M,L) is the minimum number of parallel rounds from M to a reduct of L.
3. Open a literal binder, take either child of an application with operator a zero at A, read a copied front at a literal stage, or remove a literal A123 list with unprinted payload at A as in §3. These cost nothing extra.
4. From a literal call as below, read its program and any updated packet at any time n ≥ N. This costs nothing extra, even with z in the code, with arbitrary updates and with no bound on n.

All rules apply finitely many times with arbitrary branching. The length of a string of rule 3 projections is unrestricted. In particular a conversion between two update templates costs at most the same price when performed at **all** layers of an iterate, by parallel substitution.

### Projecting through a call

Use the [general code](observable-answers.md#2-a-path-that-can-end-at-any-depth) of §3. Write

    Δ = λv q.q I v q,          C(P,x) = Δ Δ P x,
    P = λe v q r.e L B □ □ □ □,

where L,B are fronts and the third square of B is (v v q U) □. For the literal update T_P(x) substitute I,Δ,P,x for e,v,q,r in U and I for all five local names of B. Leave any external names free. Use literal iterated substitution with T⁰(x) = x. After seven head steps the call reaches a stage whose copied front has a new call at that operator position, giving C(P,T_P(x)) after specializing the five local names.

Write (k,l) for the two budgets of a join at **one** endpoint. Given a join at (k,l) between C(P,x) and C(Q,y), we have joins within (k,l) of

    P and Q,                  T_Pⁿ(x) and T_Qⁿ(y)

for **every** n ≥ min(k,l). In fact the packet conclusion starts at some j ≤ min(k,l), which can be smaller than either price.

First, for any two terms reaching stages by head steps, reductions at (k,l) even to **comparable** endpoints give a join of their copied fronts within (k,l). Push the head prefixes as in §2. A round on a stage either retains a stage with the first operand reduced by that round, or contracts the first head redex. Then four more head steps give a stage with that same reduced first operand. Each complete block repeats this operand. The witnesses reached on the same deterministic run therefore have literally equal operands. This uses no bound on the length of any head path.

Now induct on k+l. Until the Δ Δ step a call retains arity three with exactly two binders at the head. Any reduct after that contraction at arity three has at least three head binders. Indeed factor the remaining path into head steps and a restricted suffix. The partial program at three arguments still has three binders, as does a partial front at three. Interior reductions preserve these binders. So either neither side contracts Δ Δ, giving direct projection with j = 0, or both do.

Let a,b include the first such rounds. At those stops we have

    (λq.q I Δ q) P′ x′,            (λq.q I Δ q) Q′ y′,

with program and packet reduced within a,b respectively. Apply the preceding stage calculation with the remaining budgets k−a,l−b. Open the copied fronts and read the indicated call. The f spine persists and the call is a zero even before specializing the local names, so its application cannot contract at the root. Specializing to I gives a join within those budgets of

    C(P′,T_P′(x′))       and       C(Q′,T_Q′(y′)).

By induction recover the programs and packets at some further j′ ≤ min(k−a,l−b). Prepend the original program and packet reductions, simultaneously throughout j′+1 updates. This costs at most a,b by parallel substitution. The program shapes have only variable heads at the prescribed positions, so reducing the program reduces the distinguished U in place. This proves the bounds with j = j′+1. Finally the program join gives the update join at a fresh packet variable. Substitute simultaneously in all extra layers to get every n ≥ j, without increasing either price.

### Using one delayed comparison

Use [A129 §5](join-cost.md#5-a-fixed-target-iteration-and-a-limit-of-the-test). F is genuine there since it takes two values and cannot be the identity on closed classes. Among its delayed fixed points Xₕ choose one class A occurring for unbounded h. Fix a representative Y of A. For given B take such an h with

    d(Xₕ,Y) > d(F Xₕ,F Y) + B,             N = d(F Xₕ,F Y) + B.

For every derived E(z) of cost c ≤ B we have

    d(E(Xₕ),E(Y)) ≤ d(F Xₕ,F Y) + c.

This holds at the start. Simultaneous substitution uses the maximum. Chaining directed comparisons adds costs by the parallel rectangle, so changing a presentation costs at most the two open prices. Opening a binder or permanent application projects the actual join. For the copied front use the calculation above. At a call pick a join realizing its left price. The smaller of its two budgets is at most N, so the late packet rule follows.

For the list rule, start a join on two literal labels. The old fields a P(Xₕ), a P(Y) travel whole on their respective paths, each operand reducing within its own budget. At the common endpoint the two sets of old fields cannot nest since neither operand contains a. At least one pair already coincides. Otherwise the disjoint fields would remain disjoint in the continuation to a cofinal forest of §3, where each side still has an old field and only one slot has this unprinted class. Strip the coincident fields at the **original** endpoint. This proves the estimate without assuming the operands are zeros. Since the estimate fails at z the restriction follows.

For example suppose some E(z) = C[F z] is openly β-equal to a literal call with packet z. Suppose its update is openly β-equal, at a fresh packet variable w, to J(w) for one literal list independent of z. Then at the chosen A **some** Jⁱ(A), i ≥ 0, must be printed. Indeed choose a budget paying for the call presentation and the two open prices of the update conversion. Apply the late rule once, change to the corresponding iterate of J by simultaneous substitution at this fixed cost, and strip all lists if none is printed. This would give z. The argument applies to all such E and lists at the same A.

The order of quantifiers matters. With arbitrary outputs we have not justified choosing a new, arbitrarily expensive conversion in response to the N just obtained.

## 5. Using the answer itself

Specialize §4 to a normal P. Let U be normal with just e,v,q,r available. Use I in every unspecified square of L,B and P. Put

    H(x) = C(P,x),           T = T_P,
    D(s) = L (λf g i y w.f f I I (s I) I) I I I I.

H also denotes the closed operator Δ Δ P. Every H(x) is a zero. We have

    H(x) = D(H(T(x))),                     H(x) = H(y)  iff  ∃n, Tⁿ(x) = Tⁿ(y).       (1)

Indeed the first equation is the seven steps of §4. The forward implication follows by projection and the converse by unfolding to the common depth. A general closed operation E on two inputs can be used so that T(x) equals E(x,H(x)). Guard each application by e as in §2 and insert v v q r for the recursive call. In price statements keep the actual substituted syntax.

### A sufficient condition for infinitely many classes

If for **each** fixed class A there are arbitrarily high m with Tᵐ(z) outside M(A), then a closed program injects all closed β-classes into the fixed set. For example it suffices to recover z from each such iterate by §3, with presentations, contexts and prices depending arbitrarily on A and m. Section 2 already gives infinitude in this case. We prove the stronger injection.

    V = λv d r.d d P (v v d r),              X(t) = V V Δ t.

Here V is normal and three steps give H(X(t)). Suppose X(t) = X(u) in class A for some **inequivalent closed** tags, with no normality restriction. Minimize k+l for a join at (k,l) of

    Tⁿ(X(t)),       Tⁿ(X(u))

over all n ≥ 0 and all such pairs at A. A join exists at n = 0. If one replaces n by any m ≥ n the join is still possible at the same budgets by substitution. Choose m as in the hypothesis. Mark the inserted drivers in the two paths. They are closed zeros of class A. Since this cannot witness membership in M(A), §1 gives comparable reducts of X(t), X(u) within (k,l). Indeed if the marks in the common term cannot meet, erasing each colour gives a reduct of the corresponding open iterate. Each surviving marked subterm has incurred at most its own side's budget.

In those reductions of the drivers at least one side contracts V V. Otherwise we have raw drivers at reduced tags. They cannot be equal, and no later head stop is a raw driver. The first two stops have smaller arity. H at arity three has two binders at Δ. The partial program at arity three has its body headed by I and the partial stage by a front, unlike the bound d in V. All later blocks still use a front.

Discard through the first such contraction on each active side. Since V and Δ are normal, each new start is the first head contractum at a reduct of its tag. Leave an inactive side at its original source. The resulting sources still reach H(X(t′)), H(X(u′)) by head steps for inequivalent tags representing the same original classes. Project from their comparable endpoints to the copied fronts as in §4. This gives a join of

    H(T(X(t′))),       H(T(X(u′)))

at the remaining budgets. Apply §4 to these calls. The resulting comparison of some positive power of T on the new drivers contradicts minimality. This proves injectivity.

### Two elementary updates

* For U = v v q r we have T(x) literally H(x). H preserves **every pair of join budgets** in both directions. The forward preservation follows by context. For reflection induct on their sum. If both calls have fired, the reduced-budget comparison in §4 is of H(H(x′)), H(H(y′)). Use the smaller-budget induction twice, then prepend the old packet reductions. No fixed-point hypothesis is needed. For injectivity of X, use the same driver comparison as above minimizing at n = 0 alone, and reflect twice at the last step. The hypothesis on M(A) is unnecessary here.
* If T(x) equals J(H(x)) for a [contractive J](congruence-feedback.md#1-the-condition), each H(x) solves Y = D(H(J(Y))). [Finite elimination](separate-inputs.md#1-finite-elimination) gives a unique solution, so H is constant. More generally, suppose T(x) equals E(x,H(x)), where for each fixed x the operation Y ↦ E(x,Y) is a closed combination of finitely many separately contractive calls Jᵢ(Wᵢ(Y)). Then

      H(x) = x    iff    x = D(H(E(x,x))).

  Both prospective answers solve the same uniquely solvable equation at that x. Without this condition the implication from left to right still holds.

## 6. A dichotomy for finite update trees

Here is a family with an exact count even when the call appears many times inside its own update. Use the code of §5. Build U from the following finite tree, avoiding capture throughout.

* Leaves r and arbitrary constants normal in the code variables, independent of r. An ordinary closed expression can use the e guard.
* Tuples of positive length with the literal syntax λs.s R₁ … Rₖ, and recursive calls v v q R.
* Literal [A123](finite-without-return.md#2-normal-generators) lists on R, written under a fresh a as

      λa.e f₀ f₀ g₀ 0̄ (a R) (e g₀ f₀ g₀ 0̄).

  Use either lists with all prints normalizable, or separately contractive lists. The latter can even be [injective](contractive-tails.md#1-contracting-all-the-lists-together).

If **every** path to r passes a contractive list, there is just one periodic class. Otherwise there is a closed injection into the fixed classes. Treat the empty path at r itself as unguarded.

**All paths blocked.** At the first contractive lists cut each branch. Each cut value is a closed call Jᵢ(Wᵢ(x)), using the actual closed H inside Wᵢ as needed. Thus T(x), and by (1) also H(x), is a closed combination of these calls. Apply [finite elimination](separate-inputs.md#1-finite-elimination), also to all powers by postcomposition. The same reasoning works outside the tree grammar whenever any Tᵐ(x) is a closed combination of such calls, since H(x) = Dᵐ(H(Tᵐ(x))).

**A path remains.** Fix it. T preserves failure to have a normal form along this path. A call H or list has no normal form, and the tuple binder and head persist. Moreover at a list on this path the actual old operand does not normalize, so is unprinted. We may reflect joins of those labels to joins of the old operands at the same two budgets, by §4. Here the two leading identity guards in the list template are still present. The argument is unchanged. The old a R is already a whole field, cannot supply a binder, and must survive since replacing it after total loss would contradict the score. Continue the concrete join to a cofinal forest after removing the two identities on the standard side. The normal prints, normal generator pieces and one nonnormalizable old field force coincidence already in the original join.

H reflects joins at any two budgets on nonnormalizable closed inputs. Induct on the sum. In the firing case of §4 we have a cheaper join of H(T(x′)), H(T(y′)). Reflect the outer H by induction. Follow the path through T, projecting tuples and lists as just proved and reflecting **each** H by the same induction at the same smaller sum. Every required input is still nonnormalizable, including the reducts x′,y′. Prepend the packet reductions. In the nonfiring case use direct projection. The full reflection statement now also gives reflection through T along this path with no budget penalty. Apply the driver proof of §5 at n = 0, reflecting first H and then T after the strict decrease. The drivers are zeros so the restriction on inputs causes no problem.

In particular no list of the given syntax with all prints normalizable can also be contractive. Otherwise applying the two arguments separately to its update on r gives opposite counts.

For example take just one J on r. Using the list with only (I,I) and using an injective contractive list both give **injective** T and H on all closed classes by (1). The first H has infinitely many fixed classes and the second has a unique periodic class. Putting J on the recursive answer instead gives infinitely many fixed classes in the first case and a constant H in the second. The exact input kernel of the list alone cannot predict the result.

**Next question.** Can a list with genuinely nonnormal prints defeat the comparison along an unguarded path without giving a uniqueness argument? At a proposed finite count, §3 requires all sufficiently late packets to have the two readings at one class. An unprinted payload is then available again, but a printed one might move to a different position. We have no exhaustion or separation proof in this remaining case.
