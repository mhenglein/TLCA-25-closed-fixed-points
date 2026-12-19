# A graph test for the tagged list

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7868904926) · [Positive test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7868949702) · [Negative test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869105038) · [Converse](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869197135) · [Verification](../reviews/graph-list.md)

Use the [single list](meeting-prefix.md#1-a-tag-with-a-known-origin) in pure β. Its two designated closed fixed points are P and S. Every closed solution of the full negative schedule equals one of these, including the divergent ones. The unresolved question is whether P and S differ.

We give a finite partial graph with a token α forced at P independently of what the printer produces. At **each** level of the free completion, S can only pass the test if one of the two decoders already passes at that level. This even removes the ten literal surrounding fields from the test. If P differs from S, this one token recognizes P among **all** fixed points and even among points with infinite backward histories. There is an exact interpretation of levels in terms of parallel reduction. In particular a delay can be made to cost one unit per layer even when the term has arbitrary redexes under binders.

For the proposed full schedule this gives a characterization of a merger. A finite decoder hit is necessary and sufficient. We do not exclude all hits, and [the spectrum](../research/problem.md) remains **open**. Our results are ordinary proofs, with the general cost theorem also checked in Lean.

## 1. Levels and parallel reduction

Use [Graph recursion §1](graph-recursion.md#1-the-models). In a partial graph some tokens are codes [E]u for a finite set E of tokens and a token u. Both coding and decoding are single valued. Application of sets uses

    X · Y = {u | [E]u ∈ X for some E ⊆ Y}.

Interpret a variable by its assigned set, an application by this operation and an abstraction λx.M by all **available** [E]u such that M has u at x assigned E. At level 0 take a finite partial graph, the core. Level k+1 adds a distinct new code for every missing pair on level k. The rank of a token is its level of introduction. Dependencies through the result or a domain member never get younger and strictly decrease in rank outside the core. Take the union for the full graph.

At a fixed level, substitution has its ordinary interpretation by induction. Forward β reduction preserves positive judgments, since the body at the chosen domain is below the body at the entire operand. Inverse β may require a missing code. In the union, membership always has a finite derivation, hence uses a finite level and only finite subsets of its assignments. The union therefore validates both directions of β.

For a core assignment to free variables and a core token u let r(M,u) be the least level witnessing u at M, taking ∞ if none. For a fixed test token we write r(M). Let M★ denote full development, contracting the original redexes inside first with no newly created ones. Write ⇒ for one parallel round, allowing idling.

**Clock theorem.** At all natural k,

    r(M) ≤ k  iff  M after k full developments has u at level 0
              iff  some k parallel rounds from M reach a level 0 hit.

Indeed suppose M ⇒ T and T has u at level k, now allowing any assignment at level k. Then M has it at level k+1. Induct on the parallel step. In the root case the result is the developed body with developed operand substituted. Take **all** tokens of the developed operand at level k as the new domain E. This is finite. The body uses this assignment by substitution. The induction hypotheses on the body and operand and the code [E]u, available by level k+1, give the claim. For the other steps keep the old codes and apply induction.

Conversely suppose M has u at level k+1, with u and the assignment at level k. Then M★ has u at k. Induct on syntax. For a variable and a binder the claim follows immediately using the old assignment and old decoding. In M = L N every domain member of the witnessing function code is at level k. If L is not a literal abstraction, that function code itself is at level k, since L is a variable or an application giving the result of another code. Apply induction to both children and keep the application. If L = λx.T, apply induction directly to T with x assigned the domain and to N for each demanded token. Monotonicity and substitution give the hit at T★[x := N★]. These two arguments prove both equivalences, including k = 0.

**Delay.** Define E(M) by recursively wrapping every subterm, including variables and the root, in I = λx.x. Then E(M)★ is literally M. No original application has a literal abstraction as operator after wrapping its children. Thus

    r(E(M)) ≤ k+1  iff  r(M) ≤ k.

At positive finite rank this adds exactly one. At rank zero the wrapper can be free. For a token whose result chain ends at an atom one can force an initial positive rank by using

    J_h(M) = (λx₁ … xₕ.M) I … I

with h fresh vacuous binders and h operands, h larger than the size of the core. A hit needs h consecutive result steps ending at that token, impossible inside the core. More generally the level must be at least h minus the core size. This bound does not depend on any computation inside M.

## 2. Exact tests for normal forms

We will use a particular test d of a closed normal form D. Here is a general construction. It distinguishes even η-short alternatives. Start with a new uncoded atom o_h at each variable-headed call h = x N₁ … Nₛ of a normal form N, regarding the entire spine as one call, and a separate private uncoded atom e_x for each binder. Use distinct names for binders. Set

    τ_h = o_h,        u_h = [{τ_N₁}] … [{τ_Nₛ}]o_h,
    A_x = {e_x} ∪ {u_h | the head of h is bound by this x},
    τ_(λx.T) = [A_x]τ_T.

This is bottom up. Include all displayed codes and their parts. In the full graph allow extra codes, subject to one restriction. Among tokens ending by result steps at some o_h, dependencies through a result or a domain member that stay in this set must be well founded. This holds for the displayed codes by descent in syntax, for fresh free extensions by rank, and for the additional cycles below since they end elsewhere or have infinite result path.

**Exactness.** A closed term M carries τ_N if and only if M =β N. More generally for a subterm use its ancestor assignments A_x. The forward typing of N is immediate. To justify the converse for arbitrary M, first prove that a hit at any of the indicated tokens forces a weak head normal form when the variables have their prescribed assignments.

Give every other token the predicate true on terms. At o_h require a weak head normal form. At an indicated [U]t require of M that M V satisfies the predicate of t whenever V satisfies every predicate in U. These definitions are well founded by the restriction. They are β-invariant by induction and weak head standardization. A variable with any arguments satisfies every predicate. Each indicated predicate implies weak head normalization, by testing an arrow on a fresh variable. Indeed a weak head computation of the application must expose the operator. By induction on a membership derivation, simultaneous substitution of terms satisfying their assignments gives the predicate of the result. In the application case an indicated result entails an indicated operator token. In the binder case use the body at an arbitrary qualifying operand and β-invariance. Substitute variables themselves.

Now expose the weak head form, retaining the judgment by β-soundness. At a binder target, a variable head cannot supply the requested arrow. No suffix of an occurrence chain begins with a domain containing that private atom. Even a singleton child type is never a private atom. Hence the binder is present and the body judgment uses its exact assignment. At a call target an abstraction cannot supply the atom. Its unique head occurrence among all the assignments ending there forces the variable, the number of arguments and every child judgment. Induction down N gives an actual reduction to N. Extra unused names may be assigned the empty set. For example the second binder's private atom distinguishes λx y.x y from I.

## 3. A finite positive test

Use [Meeting prefix §§1–2](meeting-prefix.md#1-a-tag-with-a-known-origin), including its decoding of Q. With application associating to the left, write

    t₀ = λh.h I,           s(t) = λh.t h I,           tᵢ₊₁ = s(tᵢ)
    G(t) = q p q a t,     H(t,x,v) = p p q a t (a x) v
    Bₑ[x] = λa.a e (H(t₀,x,G(t₀)))
    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (G(s(t)))) v)
    g = λp q a t.H(s(t),U₀(t),G(s(t))) G(t).

Here V and U₀ are the two raw prints B¹⁰[M(t) I] at free p,q, with separate normal programs in the two decoders M(t) = t I T p q t. Set J = λu v.u v, K = λu v.u and C₀ = λu v w.u w (v w). Use

    D = λr q.q J I I I (q J C₀ K I r (r r q)).

Install p=f and q=g and set B=B_D, F=λx.B[x]. The closed normal Q decodes by the first traversal to I and by the second to λe x.Bₑ[x]. Thus

    P = D D Q →* B[P],          S = Aₛ Aₛ I →² B[S],           Aₛ = λl u.B[l l u].

Use §2 on the closed normal forms D,f,Q with disjoint markers. Denote the tests by d,d_f,d_Q. In particular f is normal **before** its arguments are supplied. These are all finite syntactic computations.

Take fresh atoms w,b,o. Define v=[∅]v and h=[{v}]v. Use the set L consisting of d_f and three more tokens

    ℓ₁ = [L][∅][∅][∅][∅][∅]h,
    ℓ₂ = [L][∅][∅][∅][{w}][∅]v,
    ℓ₃ = [L][∅][∅][∅][∅][{v}]v.

Next take

    A = {o, [{α}]w, [{d}][{v}]b},           α = [A]b.

Use the indicated partial coding, sharing equal pairs, in particular [∅]v = v. No different decodings compete for a token. The three self-domain arrows are different, as can be read from the positions of the nonempty domains.

**The old input.** Already in this partial graph L ⊆ ⟦f⟧. For ℓ₁ the function variable in the body can use ℓ₁ and ignore all the later operands. For ℓ₂ use ℓ₃ at the root. The inner recursive call has w at the wrapper and can use ℓ₂, giving v which accepts the empty domain. For ℓ₃ use ℓ₃ at the root and ℓ₁ inside, giving h which accepts the last variable providing v. The test d_f is immediate. These are direct derivations at the given assignment L, with no recursion of proofs. In particular for every interpretation Z of the placeholder,

    α ∈ Z   implies   α ∈ ⟦B[Z]⟧.                                      (1)

Indeed a assigned A provides w on Z. The stage uses ℓ₂ and a takes the tag D and the resulting v. None of the raw calls was evaluated.

**The protected self-application.** In the free completion so far put

    R(q,r,x) = q J I I I (q J C₀ K I r x).

At q interpreted by Q, r assigned {d} and x assigned {α}, the result contains α. Use both decoding reductions with r,x free, then (1) with tag r. By finite support choose a finite C ⊆ ⟦Q⟧ sufficient for the q assignment. Enlarge C by d_Q. Keep a finite level of this old completion containing the derivations just used, the witnesses for C ⊆ ⟦Q⟧ and the code [C]α. One may also keep just the finite supports with their coding dependencies. This is effective by enumerating finite derivations. **Only now** adjoin a fresh

    p₀ = [{p₀,d}][C]α.

Use this enlarged graph as the core for §§1 and 4 onwards and complete freely. All positive derivations used in its construction persist. No old domain contained p₀ and the only new dependency cycle is its own. In particular the restriction in §2 holds for all three tests.

At r assigned {p₀,d} and q assigned C, the term r r q provides α. It follows that p₀ ∈ ⟦D⟧ by the finite derivation for R. Hence

    r(P,α) = 0.                                                         (2)

Both occurrences of D are literal here. The tag demand d is imposed on the operand of a self-application and d_Q is imposed on its next operand.

## 4. An exact calculation below the first decoder hit

Fix **any** level including the full graph. Use installed interpretations at exactly that level, including for the literal indices tᵢ. Assume both installed decoder expressions M(tᵢ) I lack α for every i. Then

    α ∈ ⟦B[Z]⟧   iff   α ∈ Z,                   α ∉ ⟦S⟧.                (3)

This uses neither equality of the prints to S nor inverse β at the chosen level.

Mark v and w dangerous. All atoms other than w are safe. A code [E]u is dangerous if and only if u is dangerous and every member of E is safe. This is consistent. The equation at v is tautological, h and all three ℓ tokens are safe, and the two branches from A end at w and b respectively. In particular α and p₀ are safe. Use the rule from older tokens elsewhere. A set is safe if all its members are safe. Applying a safe set to a safe set gives a safe set. Moreover

    A · Z is safe if α ∉ Z,

since its only possible elements are w and [{v}]b and the first requires α ∈ Z.

Take finite R ⊆ ⟦f⟧, T ⊆ ⟦g⟧. In the following formulas a is assigned A, and i is arbitrary. Use application of sets with dots omitted, and write tᵢ also for its interpretation. By induction on |R|+|T| establish the following together.

1. R R T A tᵢ W Y is safe whenever W,Y are safe.
2. T R T A tᵢ is safe.
3. Neither raw print body has α when p,q are assigned R,T.

For the first claim, a dangerous token would come from a code in R of the form

    [R′][T′][A′][t′][W′][Y′]u,

where the six domains are subsets of the respective inputs. If R′ = R and T′ = T, that code lies in its own first domain. Only the three ℓ and p₀ have this property. The latter ends at b. For ℓ₁ the result is h, for ℓ₂ or ℓ₃ the last two domains require w or v respectively. These possibilities are excluded. If the size decreases, the code belongs to ⟦f⟧. Read its six binder premises. Enlarge A′ and t′ to A and tᵢ. By claim 3 at R′,T′, the new wrapper is safe. By claims 2 and 1 there, the new G and the inner call at the successor are safe. Application to Y′ preserves safety, and another use of claim 1 at the original index gives safety at the root.

For claim 2 a dangerous result would analogously use [R′][T′][A′][t′]u in T. Equality of both finite assignments would place that code in its **second** domain. No such code exists here. In the smaller case use its g premises. Both G calls are safe by claim 2 for the smaller pair. The new wrapper uses claim 3 there for the back print. Apply claim 1 there at the successor and then safe application. This settles both calls without using claim 3 for the current size.

For claim 3 the decoder outputs lack α by monotonicity in p,q. Add the ten literal B layers, still at R,T. At each layer the old wrapper is safe, so the two calls just proved give a safe stage lacking v. The only way a can supply b with two operands requires v from the stage. This proves claim 3 and completes the induction. For the full installed calls take finite supports of an alleged failure, enlarging assignments at the same level. Thus even in the union the two safety claims apply. Combining with (1) gives the first part of (3).

Finally if S has α choose an inclusion-minimal finite E ⊆ ⟦Aₛ⟧ with α in ⟦Aₛ⟧ E ⟦I⟧. From the binder premises, by monotonicity and the first part of (3), α lies in E E ⟦I⟧. Hence [E′][T′]α ∈ E with E′ ⊆ E and T′ ⊆ ⟦I⟧. Minimality forces E′=E. The only such self-domain code ending at α is p₀, forcing d ∈ ⟦Aₛ⟧. But d has result an atom after two arguments, while Aₛ has a third literal binder. This proves (3).

## 5. Recognizing a stage against arbitrary arguments

For the rest of the test assume that all raw prints at the indicated indices are β-equal to S. For the full schedule this is the [opposite-expansion calculation](meeting-prefix.md#1-a-tag-with-a-known-origin). It uses the positive fixedness proofs and makes no assumption on P versus S. Keep a free and write

    Gᵢ = g f g a tᵢ,              Uᵢ = f f g a tᵢ (a S) Gᵢ.

Use = for β-conversion in this section. In particular Gᵢ = Uᵢ₊₁ Gᵢ. Here Uᵢ is a stage, distinct in notation from the back program U₀(t) in §3.

**Cancellation.** For arbitrary terms q,A′,t,W,Y,

    T = f f q A′ t W Y     satisfies     T = Uᵢ
    iff    q = g, A′ = a, t = tᵢ, W = a S and Y = Gᵢ.                    (4)

There is no requirement that W already be a wrapper or that Y be a tail. Recall the [weak head factorization](../research/claims/C019.md) and [finished fields](nested-cuts.md#1-the-list-and-the-new-terminal). We detail their use here since the arbitrary operands matter. A zero means a term without an abstraction reduct.

Starting at T, the explicit weak head path continually takes blocks of six steps. Its operand counts run from six to one at a pending abstraction. This is independent of all five arguments since each block starts the next f f at the root. Thus T is a zero and **at every reduct** its immediate operator has an abstraction reduct. Indeed factor to the indicated weak head stop and reduce inside its head abstraction and operands. The remaining prefix with the last operand removed can always reach an abstraction by confluence. In particular a literal full six-argument stop with normal f at its head can be reached only after a whole number of blocks followed by internal reductions.

Finish a common reduct on the Uᵢ side to a finite finished stage at i. By the cited field construction one can do this after any finite path. Its head payload is a S up to conversion. Every finished child at i+1 equals Uᵢ₊₁ and every tail at i equals Gᵢ by induction on the finite forest and the equation for Gᵢ. Compare **to that actual finished term** by induction on its size. A path on the T side uses a whole number n of blocks. At the root q,A′,t persist through the blocks, giving the first three equations. If n=0 read W and Y directly. Otherwise its tail before the internal reductions is

    Tₙ₋₁ ( … (T₁ (T₀ Y)) … ),

where each Tⱼ is another six-argument stage with first two entries f f and the same q,A′, at s(t). The innermost T₀ carries W itself in slot five after the head f. These stages are zeros even though their arguments need not be in the canonical form. Peel the displayed applications from the finished tail. A zero applied to an argument reduces only by reducing each child independently. It cannot give a bare terminal g f g a tᵢ with binder-reaching immediate operator. Thus each peeled stage reaches a proper finished child. In particular apply the size induction to T₀ to conclude W = a S. The leftover Y reaches a finished tail at i, giving Y = Gᵢ. This proves the difficult implication in (4). The converse is congruence.

Define Bad(M) if there are finite argument lists, possibly empty, such that

    M X₁ … Xₙ = Uᵢ Gⱼ₁ … Gⱼₖ.

We use three facts.

* Bad(M) iff some X gives Bad(M X). For the empty first list append G₀ to both sides. Every Gᵢ is bad by its equation.
* If M is a zero and Bad(M X) then X = Gⱼ for some j. In a join peel the explicit applications on both sides by zero cancellation. The Uᵢ side cannot run out of arguments first because its immediate operator always admits a binder. There may be leftover arguments on that side.
* For the T in (4), Bad(T) implies T = Uᵢ for some i. Now neither side can run out first, by the stronger property on both sides.

In particular an arbitrary term admitting an abstraction might erase X. We use the suffix conclusion only for zeros.

## 6. Completeness for this equation

**Theorem.** In the full graph constructed in §3,

    α ∈ ⟦S⟧    iff    S =β P.                                          (5)

Only the normal syntax, decoding, common raw print class and stage facts above are needed. In particular no completeness theorem for graph models is used.

One direction follows from (2) by β-soundness. Suppose now S ≠β P. Use a fixed ambient assignment ρ of A to a and empty sets to other variables. The three exact tests of §2 remain exact on open terms under ρ. The extra variable cannot supply an arrow or call ending at a normal test atom since none of the tokens of A end there. Use fresh binders throughout.

For each token t define a predicate R_t(M) on terms. It always includes the requirement t ∈ ⟦M⟧ρ. Write R_E for the conjunction over E. We require the following equation for every arrow, in addition to membership.

    R_[E]u(M)   iff   [E]u ∈ ⟦M⟧ρ and ∀X, R_E(X) implies R_u(M X).      (6)

Use these extra conditions on atoms and special codes. All term equalities in the table are modulo β.

| Token | Extra condition on M |
| --- | --- |
| o | M = a |
| w | M ≠ a S |
| b | M ≠ S a |
| other atoms | true |
| v | Bad(M) fails |
| α | M a ≠ S a |
| each ℓ = [L]u | R_u(M f) |
| p₀ | R_[C]α(M D) |

Use (6) as the definition elsewhere. These prescriptions are well founded. The normal tests only use their own finite descendants. The rows for v and α break their cycles. The results of the ℓ tokens depend on v,w and omit L, and C was selected before introducing p₀. All other fresh codes decrease by rank in their respective construction. Every predicate is β-invariant. On the normal tests realization is just membership, by induction using application soundness.

We verify (6) at every exceptional arrow. In these checks membership at an arrow and at the tokens in its domain already gives membership at the result of the application.

1. At v this is the first fact on Bad in §5.
2. The realizers of A are exactly the terms equal to a. Necessity uses o. For sufficiency a has all the memberships. An α realizer X is unequal to S since X a ≠ S a. Hence a X ≠ a S. Also a D Y ≠ S a for every v realizer Y. Indeed S a = a D U₀, and U₀ is bad. Variable-headed applications cancel, and every d realizer equals D. This checks the two other members of A and proves (6) at α.
3. The realizers of L are exactly the terms equal to f, by d_f once f is checked. Membership is §3. For ℓ₂ and ℓ₃ a failure at the six saturated arguments would mean Bad(f f q A′ t W Y). By (4) and §5 this gives W = a S and Y = Gᵢ. The first violates the w test of ℓ₂ and the second violates the v test of ℓ₃. For ℓ₁ a failure requires Bad((f f q A′ t W Y) X) with X realizing v. By the suffix rule X = Gⱼ, impossible. These checks prove the stated realizations using only the direct clauses. This verifies (6) at the ℓ tokens.
4. The realizers of {p₀,d} are exactly the terms equal to D. Necessity uses d. For D the p₀ membership was shown in §3. Also [C]α belongs to ⟦D D⟧. Every C realizer equals Q by d_Q, and D D Q realizes α. Indeed it has α and P a ≠ S a, since both closed P,S reduce to abstractions and we can abstract the fresh a in any contrary equation. This last argument needs no η-rule. Thus D D realizes [C]α, proving the remaining instance of (6). No assumption that Q already realizes C has been made.

Finally suppose t ∈ ⟦M⟧δ and a simultaneous substitution assigns to each variable x a realizer of δ(x). Then the substituted term realizes t. Its ordinary membership follows by substitution and monotonicity. For realization induct on the judgment, using (6) at application and at a binder using the body with an arbitrary realizer of its assigned domain followed by β-invariance. This includes empty assignments. Hence every closed term carrying a token realizes it. If S carried α it would satisfy S a ≠ S a. This proves (5).

For the full schedule, each installed M(tᵢ) I reduces to a power of B on an approved or default input and is therefore equal to S. Thus (2), (3) and (5) give

    P =β S
      iff some decoder has a finite level hit
      iff every decoder has a finite level hit.

The levels in the last assertion may vary. If the first such level is R, then r(S) ≥ R. At levels below R every literal B layer preserves the test in both directions. These implications concern **all** proofs of membership at a level.

### A test on all backward histories

There is a stronger conclusion **without a coverage assumption**. Suppose S ≠β P and every raw print is equal to S. If X is closed with a history

    X = X₀,                 Xⱼ =β B[Xⱼ₊₁]       for all j ≥ 0,

of closed terms, then α ∈ ⟦X⟧ iff X =β P. In particular this characterizes P among **all** fixed points even when infinitely many classes are left. No effective presentation of the history is needed.

To prove it take X ≠β P. None of the Xⱼ can equal P since P =β B[P]. Permit all payloads from the classes of S and the Xⱼ. At free a allow any finite finished stage tree with a wrapper a Z for a permitted Z at each node. Its tail is a finite list of permitted stage trees at the next index, ending at Gᵢ, including the empty list. This uses the usual right-associated tail applications. Take their β-classes. Every such tail equals a permitted child applied to a permitted tail, using Gᵢ = Uᵢ₊₁ Gᵢ in the empty case. Finishing after reduction preserves these permissions because every new entry comes from a raw print.

In Bad use any permitted stage tree as the target head and any permitted tails as extra arguments. Every permitted tail is bad. The suffix calculation still forces X′ to equal a permitted tail when M is a zero and Bad(M X′). For a six-argument T, Bad(T) forces W to equal a permitted wrapper and Y to equal a permitted tail. Indeed the proof of (4) to a finished target carries the old W to an actual wrapper position in that target and leaves Y as a suffix of a tail. The proof needed the single class S only to identify the values of those positions uniquely.

Now forbid all the terms a Z at w and all the terms Z a at b for permitted Z, with the analogous change at α. Each Z a is equal to a D applied to a permitted stage by the history equation or the equation of S. So a still realizes A. The two strengthened cancellation conclusions check f, and P a differs from Z a for every permitted Z by the same abstraction argument. Thus (6) still holds and excludes α at X.

Consequently a positive finite level test on a closed fixed input can safely exclude it from a search for **other** classes under separation. It cannot by itself justify assuming separation in the first place.

## 7. All indices at one level

The universal quantifier over i in (3) has a short finite test. Let c be the number of tokens of the final core. At any level k,

    ⟦tᵢ⟧ₖ = ⟦t_{k+c}⟧ₖ                  for every i ≥ k+c.              (7)

Indeed a member [E]u of the successor interpretation witnesses a member [E′]r at the preceding index with E′ ⊆ E and r = [Z]u for Z ⊆ ⟦I⟧ₖ. A witness at i therefore gives a path of i consecutive result steps **inside the outputs**, with nested outer domains. After at most k steps we are in the core. The only result cycle there is v = [∅]v. By step k+c the path must have reached v. If [E]v occurs it persists at the next step with the same domain. Conversely to go back from i+1 to i for i ≥ k+c, the last two outputs were both v. For i positive one may enlarge the last outer domain of the shortened witness to E using the available code [E]v and the witness at i−1. This proves (7). The bound uses the literal successor, so no inverse normalization of the index entered the calculation.

Only the indices 0 through k+c have to be tested, separately for the two programs. This uses ordinary finite evaluation of the printed syntax at that level, even if the controller itself contains a search. The levels can be enormous. No bound on k follows.

### A necessary condition on a first hit

For example one may require every decoder at i to reduce to

    E^{hᵢ}(J_{c+1}(Bᴺ[x])),

where E and J are the delays of §1 and hᵢ ≥ 1 is any total computable cost. These have the same β-values as the original outputs. To keep the old instruction format, mark the original application nodes of Bᴺ[x] before adding the delays. Under the last binder i guard **only** these nodes, replacing their applications u z by i u z recursively. The forward interpreter can emit this intermediate syntax with redexes. Clearing the delays first leaves the ordinary guarded normal code. Supplying I first and contracting only the inserted guards leaves the literal delayed term. It is only necessary here to keep the original positive proofs and [finite negative comparisons](meeting-prefix.md#2-finite-data-and-repeated-choices) on the installed syntax. The construction of c examines no execution of the controller. It is computed from its index, as for §3.

At a first finite decoder level R, a minimizing decoder must have

    r(x) + hᵢ ≤ R,                    x is not the default spelling S.    (8)

In fact the inner J has positive rank, so peeling the E wrappers costs exactly hᵢ. The inner J reduces to Bᴺ[x], now at a level below R. By (3) that level already sees x. But S misses at every such level. Consequently the old input of an actual approval would have to be visible **before any decoder**. In particular a schedule of just these defaults separates P and S. It lacks the coverage argument. Requiring the approved input to be low at all levels would assume exactly what we want to prove.

## 8. A control for using (8) locally

There are lists with **one unfiltered seed** and an arbitrarily large integer n such that

* the least decoder level R exists and R ≥ n²,
* a closed input x has a finite negative certificate as in [Meeting prefix §2](meeting-prefix.md#2-finite-data-and-repeated-choices) and r(x) = O(n),
* both arms of its initial comparison and the path to its old input have O(n) parallel rounds.

The certificate is supplied for x. Only the seed and defaults are printed here. In particular this says nothing about a bound involving the size of the whole negative certificate or the result of actually installing x. It refutes the implication from the local negative trial to missing α right up to R minus any fixed multiple of the initial comparison costs.

### A slow stream

Use the [one-seed comparison](meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed). Let K,E₂ select the first and second entry of ⟨x,y⟩ = λz.z x y. Superscripts on operands in a spine denote repeated operands. Take n larger than the core size c and at least 6. Use

    Aₙ = λu₁ … uₙ b x.⟨x,⟨B[x],b Iⁿ b (B²[x])⟩⟩
    Z(y) = (λx.⟨x,⟨B[x],Aₙ Iⁿ Aₙ (B²[x])⟩⟩) y
    z = Z(P),                      J₀(y) = ⟨P,y⟩
    w₀ = ⟨P,⟨B[P],Z(B²[P])⟩⟩
    read(y) = y E₂^{2n} K,          Y(y) = B¹⁰[read(y)].

Use the decoder at front 0 with a path to read(z). That expression in turn reduces to B^{2n}[P]. This is the instruction with N = 10 and unfiltered input B^{2n−10}[P]. Its ten exterior fields give a path from the raw print to Y(z). Use J_{n²+c+1} from §1 on the decoded outputs at every other address and side with ordinary default values inside. The installation order is given below.

**Lower bound.** A hit of the seed decoder at level k gives a hit of read(z) at that level, by forward reduction. Selecting twice at the first pair of entries gives a hit of

    Aₙ Iⁿ Aₙ (B²[P]) E₂^{2n−2} K.

At each of the next n calls take the witnessing code of Aₙ. At call j, 1 ≤ j ≤ n, it has the form

    τⱼ = [D₁] … [Dₙ][Bⱼ][Xⱼ]tⱼ,

where tⱼ has 2(n−j)+1 result steps to α. For j<n its binder premises give the pair body at b assigned Bⱼ and x assigned Xⱼ. Apply the same pending projections to that body, using their given witnesses. The first two E₂ selections expose b Iⁿ b (B²[x]) with the remaining projections. This uses only forward reduction. Hence τⱼ₊₁ can be taken **in Bⱼ**, still in ⟦Aₙ⟧ since the b assignment at each step is contained in the preceding one. No type of an off-path stream entry is being assumed.

Every τⱼ lies outside the core, since it has more than c result steps to α which ends at an atom. For j<n the arrow with domain Bⱼ is outside the core because its domain contains τⱼ₊₁. So are the n preceding arrows. Ranks therefore drop by at least n+1 from τⱼ to τⱼ₊₁. Thus k ≥ 1+(n−1)(n+1) = n². The other decoders are excluded below this level by their serial guards. The seed hit exists in the union by its path to B^{2n}[P], (1) and (2).

### A cheaper fixed input

Let C₁(u,v) be the one-front field with root payload u and first child payload v, with the same normal tag. Put

    T(y) = R₀ R₀ y,                R₀ = λr y.C₁(Y(y),r r (J₀²(y))).

Use x=T(z). Both z and J₀²(z) reduce to w₀. For the first, expose the pair and perform n+1 steps at Aₙ Iⁿ Aₙ, leaving the last argument in place. For the second, open the second P once and the P in z twice. Thus

    T(z) →* C₁(Y(z),T(w₀)) ←* B[T(z)],            T(z) →* T(w₀).

On the left unfold T and advance J₀²(z). On the right use one front, advance its print to Y(z) and advance z inside T. This is a fixedness proof with the old restriction required by the negative test.

The repeated squares of the cited one-seed comparison still apply. Take the stream with 2i+2 exposed entries P,B[P],…,B^{2i+1}[P] and remaining Z at the next argument. At each repetition unroll another pair at the tail. Joining J₀² of the stream to the next stream uses the same one opening of the second inserted P and two openings of the original P in every entry and in the final argument. The new vacuous steps have no occurrence of the passed stream variable and operate before the argument is substituted. Thus the same substitution exchanges with opening P give the labelled squares. At every early test the input is T(J₀^{2i}(w₀)). Before the first binder its only two-operand stop has a pair as last argument, incompatible with the normal Q. This gives negatives for any **finite** length including the computed one.

Unfold T n+1 times following the continuation n times, then take the front. In read(J₀^{2n}(z)) the projections skip precisely the 2n added entries and return P from z with O(n) contractions, without visiting a guarded Aₙ call. Hence α holds in the resulting term at level 0. Use (1) ten times, ℓ₂ on the chosen front and ℓ₃ on each preceding root with ℓ₂ on its first child. For the latter the first child gives v, which accepts even the empty domain for the remaining tail. By §1, r(x) = O(n).

### Order of installation

There is a uniform way of ensuring that n exceeds c **and** the time needed to write the initial comparison does not invalidate its linear round bound. Only the round count on the three paths displayed above is at issue.

Use [effective installation](nested-cuts.md#5-a-computable-test-for-the-threshold) with an extra natural input m in unary. The address program can write its installed syntax from the program index and m without evaluating itself. Use a second mode of the same indexed program to set the length of a clock. Let ν be a fixed universal two-stack simulation of that mode with these inputs, returning the Church numeral for its actual transition count n. The program at front 0 writes the following **unevaluated** intermediate term, using the forward interpreter as in [First split §2](first-split.md#2-reading-after-the-last-identity).

* Under the last binder i put the read of Z on P with all applications **of the templates B and P** guarded by i. Use unguarded pairing, reading, stream operations and the following builders. Insert literal copies of ν as syntax.
* With the numeral obtained from ν use n K on the two-binder body to add the n vacuous binders, n (λu.u I) on b or Aₙ to add the n operands, and n (λu.u E₂ E₂) on the stream for the read. Build Aₙ before copying it in Z. Only a fixed number of builders are needed. The inserted B contexts, including their tag and generators, can be supplied literally at the holes with no computation needed to unguard them except one parallel round after supplying I.

Before evaluating ν, reaching this intermediate syntax is a finite calculation. In the second mode compute c by §3, a path length for opening P and a bound for this prefix at the seed (one can search for the exact intermediate syntax by enumeration). Perform enough additional machine steps to exceed their sum and m, then halt. This is noncircular. The prefix outputs the code **of** the clock with the already available index. It does not simulate that clock. The other modes for defaults may now run the second mode and use its count. The same program recursion theorem supplies the index for all modes.

For specificity a fixed [two-stack compiler](proof-bounds.md#2-a-machine-that-keeps-the-invariant) can thread an extra accumulator, initially Church zero, applying successor at each simulated transition and returning it at halt. Each transition uses a bounded number of β steps since the universal transition table is fixed. Normalizing the accumulator inside first takes O(n) more steps. The initial stacks are literal with the fixed index and m. Each displayed numeral iteration also uses O(n) steps. Thus the seed path to read(z) takes O(n) rounds by supplying I and clearing the guards before reading the stream. Alternatively run the read under i first, obtaining the normal guarded code for B^{2n}[P]. This supplies the required standard instruction as well. The other three path costs now follow directly from the comparison, with constants independent of m.

This control has an intentionally unfiltered entry. The step still needed for (8) is a restriction that holds **because all inputs, including the earliest source of α, obey the rule**. A single test on the initial comparison does not supply it.
