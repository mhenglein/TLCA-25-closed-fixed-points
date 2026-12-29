# One inert test isolates a recursive term

28 December 2026 · [Plan](isolation-plan.md) · [Full Lean input](Bare12.md) · [Replay](isolation-replay.md) · [Review](../../reviews/moves28/isolation.md) · [Controls and prior results](isolation-limits.md)

All equalities mean β-convertibility of finite untyped terms. An open equality is an equality before substituting for the free variable. There is no η rule.

    δ = λx.x x,      Ω = δ δ,      D = λr.Ω (r r),      Z = D D.

Then Z = Ω Z. A positive iterate of a term F is written Fⁿ, with F⁰(X) = X.

## 1. Three statements

**One observation.** For any finite M(z) with no other free name, suppose M(t) = Z for some closed t. If M(Ω a b) returns under Ω after a positive number of steps for even **one** choice of closed a,b, then M(z) = Z openly. Any number of further closed arguments may be appended to the test input Ω a b. In particular every closed family of Ω-fixed terms taking the value Z anywhere is constant at Z. The theorem covers free occurrences under binders, supports solvable t and needs no uniform fixedness proof.

**The particular recursive calls.** Let C(F,t) be `FiniteSections.Tag.call F t` of [Tag](../../formal/FrontierResearch/FiniteSections/Tag.lean), fixed by F for every closed t. Write Sᵢ(F) for [Probes.sol](../../formal/FrontierResearch/Probes.lean) with index i, i.e. C(F,tag i). For **all** closed F,H,t,

    H(C(F,t)) = Z     iff     H(Fⁿ z) = Z openly for some n ≥ 0.

This is `callTest`. Neither finiteness of the fixed set nor a fixed-point hypothesis on H is used.

**Infinitude test.** Let X be periodic for F with H X = Z. If the open equality on the right fails at every depth, then no C(F,t) gives Z under H, and all Sᵢ(F) are pairwise distinct fixed points. One sufficient reason for failure is an input Y periodic for F with H Y ≠ Z. Thus two such periodic observations force infinitely many **fixed** classes. No period conversion is being imposed on these fixed points. The infinite family misses the distinguished observation of X. Take F = Ω and H = I to get an unconditional example in `hidden`.

These are sufficient tests. We have no reason to expect every pair of inequivalent fixed points to admit the required H. No finite count above one or general dichotomy follows.

## 2. A specialization with no lost operator calls

Here is the stronger open alternative used in the proof. If M(t) = Z then

    M(z) = Z       or       M(z) = Ωᵏ(z a₁ … aᵣ)

for k,r ≥ 0 and arbitrary open arguments. We analyze a finite common reduct. Every reduct of Z is literally Ωⁿ Z for some n. Indeed D has only itself as a reduct, since its only internal redex is the stuttering Ω. The only other effective step opens D D at the end of the chain. This is `orbit`.

Lift the reduction of M(t) to an open reduction using [BohmView.Mask](../../formal/FrontierResearch/BohmView.lean). The open result has the shape of the closed reduct except that any disjoint subterms may be replaced by spines headed by z. In particular, if a substituted operator consumes a new argument, the open spine gains the argument. One must allow the replacement of the *whole* result of that application. The lifting lemma is `Mask.pullRed`.

* A masked δ is unchanged, z-headed, or a lambda with body z-headed or of the form r U where U is z-headed. In the last case applying that lambda to another half gives the other half on a z-headed argument. Every possible half on a z-headed argument reaches a z-head. This also handles an intact first half with a changed second half by one duplication. A masked Ω is therefore unchanged or β-equal to a z-headed term.
* A masked D applied to t is either the unchanged D on t, z-headed up to β, Ω on a z-headed term, or Ω on t applied to a z-headed argument. This follows by the previous calculation in the left position and inspection of r r in the right position. Substitution for r cannot change the free z head.
* Consequently a masked D D is either unchanged or a finite Ω prefix of a z-headed term up to β. A demand on the second half may only show on its next application. This is `DHead`, `selfBig`, `bare`. Induct up through the leading Ω layers by the first bullet.

This proves the alternative. On setting z to Ω a b the second case has, after k layers, a spine headed by Ω with at least two arguments. Every reduct retains at least two. If the result were periodic, cancel the k common leading Ω applications by confluence to equate that spine with an Ω application with exactly one argument. This is impossible by rigidity. This argument proves `isolated` and `isolation`. To pass to arbitrary M, apply it to λz.M(z). Under the binder the application to a fresh name contracts back to the original body. See `abstractHit` and `abstractFixedOpen`.

## 3. Why the guarded calls give an exact test

Use the [guard](../../formal/FrontierResearch/FiniteSections/Guard.lean) on C(F,z). With the label z free, every reduct of c(C(F,z)) for a closed context c protects it in an entire packet or as a discarded operand. Ordinary applications and binders can surround these. This is a syntactic invariant of the specified program, and the proof uses `secure` and `along`.

No protected expression can be β-equal to Ωᵏ(z a₁ … aᵣ). Take a join. The z head survives at the indicated depth. The protected packet has a different literal head and the discarded-argument form has a lambda in operator position. Neither can be a whole Ω layer. Peeling the layers would require a protected bare z head. This proves `noShort`. Thus if c(C(F,t)) = Z for any closed t, the open alternative forces c(C(F,z)) = Z.

Now call c live when for no k and closed W is c(Fᵏ z) = W openly. By [Tag.needs](../../formal/FrontierResearch/FiniteSections/Tag.lean) a live c cannot have c(C(F,z)) equal to any closed term openly. So a hit at H(C(F,t)) forces some open equality H(Fⁿ z) = W. Fill z with C(F,t). Fixedness gives W = Z. In reverse any open equality at Z can be specialized in exactly that way. This proves `stop`, `callSignals` and `callTest`.

## 4. The collision argument

Write deep(F,Y) when Y has a predecessor of every finite length. Write twiceDeep(F,X) when X has such predecessors which are themselves deep. Every periodic point is twice deep. We prove the infinitude test even with these two hypotheses in place of periodicity.

A hit H X = Z at a deep point and failure of every open equality imply variation of H on the image of every power Fᵏ. Otherwise the predecessor of X gives value Z at depth k on **all** closed inputs. Using just Ω I I forces open equality by §2. Conversely an open equality forces H Y = Z at all deep Y by specializing a predecessor.

Suppose two distinct indices of Sᵢ(F) coincide while H varies at every depth. Apply [Live.atSolution](../../formal/FrontierResearch/FiniteSections/Live.lean) to the collision, the variation, the twice-deep X and the hit. It gives a live c with c(Sᵢ(F)) = Z. The guarded-call argument in §3 forbids this. Thus the Sᵢ(F) witness the asserted infinitude. This proves `separated` and `omitted`. The finite-count implication `atDepth` is also checked along a separate route through [the independent fillings theorem](../../formal/FrontierResearch/FiniteSections/Results.lean). This second route shares the underlying calculus and guard.

For the literal example H = I and F = Ω, an open equality at Z would say Ωᵏ z = Z. Fill z with Ω I I. The result cannot be periodic by §2. This excludes every k, and Z is fixed, giving the hypotheses of `omitted`.
