# One literal C suffices for the read

21 December 2026 · [(53) and the exact Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7929838280) · [Bounded origin checks](../../experiments/astra-dec21/reader-origins.py)

## Result

Use the installed operator and code from [Meeting prefix §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#L17-L79). No changes to the printer, syntax, acceptance rule or padding.

* The direct proposed read c X K₁ e (build(Q,c)) **misses P on both d₀ and D**. The earlier changed-C′ tag gives a hit in this read. These statements have targeted Lean proofs.
* A corrected reader A gives **x ↛* P, U ↛* P, x A →* P, U A ↛* P**. In fact U A reaches the first reduct P₁ of P. The old restriction b contracts exactly one redex x → U. The same b on x A leaves just the redex D D at the positive endpoint. Both applied terms represent the same β-class. The directed tests and P₁ path have targeted Lean proofs. The labelled residual calculation is ordinary.
* The reader can retrieve C once. **All nodes of both Q and the right D** at the positive hit come from four specified nodes of that one occurrence. All four occur in Q. The reader contains a recipe for the syntax, including the shape of Q. This is a node-origin result. It does not derive arbitrary code information from C alone.
* The original bare trial is genuine on the indicated repeated route. Applying A to that trial does **not** give a negative certificate with old operand U A. This exclusion holds for every proposed left proof with that operand, using the earlier ordinary display bound. Moreover, A applied to any raw print or any reduct of a raw print misses literal P and reaches P₁. The latter is a Lean theorem for any exposed D field.
* This does not decide P =β S or TLCA 25. The outstanding condition is an actual approved payload return, with the checks on its own selected path.

The starting points were [the handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7927834029), [(52)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7927811859), [the four-site rule §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7911960781) and [(51)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7927509166). No use of (49)–(51) or the four-site theorem is needed to prove the directed results.

## 1. The terms

All notation expands to finite lambda terms. Use capture-avoiding substitution and only β. Keep the original f, g, t₀, J, C, K₁, I. The original code Q is the four-operator Church tree of (C I I I (K₁ I I)) R, with R the [specified forward SKI compilation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/formal/FrontierResearch/Factor.lean#L18-L41) of λe x.Bₑ[x]. This compiled R is separate from the builder R(c) below. The original P is (D D) Q. Write

    O(c,s,r,q) = q J I I I (q J c K₁ I s (r r q))
    D  = λr q.O(C,r,r,q)
    d₀ = λr q.(λs.O(C,s,r,q)) r
    P₁ = (λq.O(C,D,D,q)) Q
    P₂ = O(C,D,D,Q)
    H(a,t) = f f g a t₀ (a t) (g f g a t₀)
    Lₑ = λl v a.a e H(a,l l v)
    x = L_d₀ L_d₀ I                    U = L_D L_d₀ I

Contract the internal displayed redex of d₀ in the **left seed only** to get b. The right seed stays L_d₀. Repairing both seeds gives S, so x and U are fixed and β-equal to S directly. The symbol V* below denotes a selector, separate from the installed front V(t).

    u = λa b c.a                       v = λj c k i t.t c
    gₑ = e u v                         W = λ_.I
    Z(c) = λt d q.O(c,t,t,q)           V* = λj c k i.k I W (Z(c))

Use fresh unused binders. Before inserting a closed M, build it as follows, with c fresh for M.

    Bc(y)     = y
    Bc(M N)   = c (λ_.Bc(M)) (λ_.Bc(N)) I
    Bc(λw.M)  = c (λw _.Bc(M)) I
    R(c)      = Bc(D)
    T(c)      = c (λ_.Bc(Q)) I

Bc denotes the syntax builder only. B[y] still denotes the original field. There are two versions of the reader.

    A₁ = λe h.(λc.e (R(c)) V* (T(c))) (gₑ)
    Aₙ = λe h.e (R(gₑ)) V* (T(gₑ))

A₁ retrieves C once by choosing to reduce gₑ before substitution for c. Aₙ is its one-step reduct under the two binders and is β-normal. Its retrieval copies have one source in e. Use A₁ for the literal single retrieval. The expanded syntax of Aₙ has several retrievals. Both readers give the conclusions below. Neither has a literal Q, D or C subterm. In particular a constructor body which uses c has a free reference to the outer c or e. The fixed closed pieces of the readers are the selectors and the small J, K₁, I and W. The only other larger closed pieces are V* and the readers themselves, distinct from those targets by their bodies.

## 2. Positive path and the four origins

Both g_D and g_d₀ give C by weak head reduction. For d₀ first fire the extra redex after the two supplies. The outer v passes I to the inner result. The inner v gives u C (u u v), and u C (u u v) I returns C. Use the actual C in the left seed's tag.

Build R and T before the main call. An application builder uses C on two constants and I, leaving the body application at the root of C's body. A lambda builder gives

    C (λw _.M′) I →* λb.(λw _.M′) b (I b) →* λb.M′[w:=b].

Its binder is the last binder of C and all newly bound occurrences come from its first b use. If M has free variables, keep them free in the induction. In the closed result every surviving variable has been supplied by this process. No original application node or binder of the recipe survives. The last T operation is

    C (λ_.Q) I →* λb.(λ_.Q) b (I b) →* λb.Q b →* Q.

The last step opens the first actual binder of Q on b. It uses no η. Now the uses of Q's first name j come from the second b site of C. All uses of c, k and i come from the first site. All four names occur because of the actual tree prefix. Every binder and application still has the required source. In the right D all variables use the first site. Thus Q uses exactly four sites and the right D uses a subset of those sites in the **same single C**. The unwrapped Bc(Q) also works if only containment in the four sites is wanted.

Opening x on A leaves A d₀ h, where h is discarded. With the preceding constructions done, it remains to read d₀ D V* Q. The choices are

    V* J I I I →* I                    V* J C K₁ I →* Z(C).

The first is I I W (Z(I)), the second K₁ I W (Z(C)). Hence

    d₀ D V* Q →² (λs.O(C,s,D,V*)) D Q
              →* (λs.Z(C) s (D D V*)) D Q
              →* (λs q.O(C,s,s,q)) D Q
               = D D Q.

Reduce under s. In the middle line the second argument of Z is discarded. Stop before contracting the remaining D D. Neither the right D nor Q is supplied by the continuation D D V*.

## 3. Exclude every negative path

Use [exact weak head factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/6f9296529c679baed29abc25e5838dca92afbccf/formal/FrontierResearch/WeakHead.lean#L284) and [the two-child guard §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7914583880). A possible hit needs a weak head stop at a lambda with exactly two arguments, admitting component reductions to D, D, Q. For the guard take a whole current application L R immediately before its weak head step. Under every closing substitution exclude the two separate pairs (D,D) and (D D,Q). Such passes preserve literal hits in either direction, including inside contexts. The Lean extension uses finite chains of these passes.

**Constructors.** The retrieval path to C is guarded. If either pair could be supplied, the whole intermediate term could reduce to D D or P, hence by confluence one of those would reduce to the normal C. D D opens to one binder whose body stays neutral with five arguments. P reaches a field whose head under one binder stays neutral with two arguments. Neither reaches C. In the application builder the outside steps have last argument I, different from both D and Q. The two constant calls on I are safe for the same reason. In the lambda builder take the two outside steps with I last. Under its fresh b, first contract the subterm (λw _.M′) b. Its operator has an unused second binder, which D lacks. Then contract (λ_.M′[w:=b]) (I b). Its operator has an unused first binder, which D also lacks. Neither operator can become an application. These tests hold after every closing substitution, since substitution cannot capture either unused name. The proof in Lean uses two different renamings of a missing free name and confluence at the normal target. For the last T operation the extra operators under b are λ_.Q, I and Q, normal lambdas distinct from D, so the guard applies again. This proves safety of building both operands, including reductions under binders.

**Outer stops.** In U A the intermediate stop with the last two arguments I,A needs I →* D. At A D h it needs A →* D. Aₙ is normal with a different head, and A₁ reduces to Aₙ. Other intervening lambda stops have the wrong number of operands. In A₁ the c-binding has exactly one operand, so factorization can take that step before other work. Now use the guarded builders to reduce the remaining question to D D V* Q.

**Core stops.** There are exactly three two-operand stops before arriving at P₁. In order they are

    (λq.O(C,D,D,q)) V* Q
    I (V* J C K₁ I D (D D V*)) Q
    (λd q.O(C,D,D,q)) (D D V*) Q.

The first needs V* →* D, the second I →* D. V* and I are normal and distinct from D. The third needs D D V* →* D. But D D V* →* λq.O(C,D,D,q) ← D D, and the neutral body under that binder cannot gain a second binder. Alternatively the unused d already prevents the displayed operator from reaching D. For the intervening steps the outer selector has at least two pending operands while it is still an application, and the inner selector has at least three. In particular there is no need to normalize the recursive operand.

P₁ has one operand, so its next required step gives P₂. The deterministic weak head length to the first binder cannot increase under arbitrary β-reduction. One head step is either consumed or projects to one head step across a parallel round. Induct on the terminating head path and iterate. P admits such a path by the actual [forward compiler](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/formal/FrontierResearch/Generator.lean#L21-L78). P₂ has two fewer steps than P and cannot return to P.

We have thus proved U A ↛* P and constructed U A →* P₁ →* B[P]. The two applied minimum depths are exactly 0 and 1. Both applied terms are fixed because both represent P.

## 4. Why reusing X from (52) misses the point of d₀

Keep the original X and l of [(52)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7927811859). The expression proposed in the handoff, with the letter bound once or substituted, is

    gₑ X K₁ e (B_gₑ(Q)).

For e = d₀ or D, guarded passes reduce the distributor to C and the last argument to Q without losing a possible hit. The first possible two-argument stop needs λz.X z (K₁ z) →* D. Its normal form has a neutral z I l where J is required. The next needs K₁ e →* D, impossible since it normalizes to λ_.D. Then supply Q and guard the weak head evaluation e I l →* J. Leave r = K₁ e I untouched. There is no license to normalize d₀ inside r by an arbitrary contextual argument.

For **all** closed r,t the term Q J I I I (Q J C K₁ I r t) misses P. With two free variables in the final positions it reaches a binder, by decoding λe x.Bₑ[x] first. Factor to the first weak head binder before substituting. The very same number of deterministic head steps works at every substitution, in particular r = D, t = P. This is the length at P₂. The same length argument excludes a hit. This proves the direct rejection even with r nonnormal and t = r r Q. It explains why projecting C first loses the useful redex.

For comparison, with the original changed-C′ tag d in (52), the proposed read does hit. Keep the first retrieved C′. Repair e to D in the right-argument copy and repair the retrieved copies in the builder, giving Q. The old C′ path now gives P. The D arm still misses. That control has no literal C in its changed tag.

## 5. Which route is approved?

### The bare comparison is a genuine approval

Use E = B and the old slot. Put p = (U →² B[x] → B[U]), where the final step is b in the displayed old payload. The comparison is

    a = b followed by p             x →* B[U] ← B[x]
    right arm = B[b]                old restriction exactly b.

In the notation of [Meeting prefix §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#L49-L79) take every sᵢ = U, tᵢ′ = identity, pᵢ = p. Each repeated square compares the very same composite b followed by p with itself. This is equality with arbitrary initial additive labels. Choose m = 2 or any larger finite m. Nest the paths at those old slots, take K from the prescribed histories and M by the finite maximum there. No estimate or enumeration of all M steps is needed for this uniform argument.

The first early input is U. The first two head steps there expose B[x] with the actual old payload x = L_d₀ L_d₀ I. **Both copies of L_d₀ come from the right seed**, and I is the old last argument. The remaining restriction is b. At the next descent exchange b in the left seed past the two head steps of x. It now repairs only the exposed tag. The old payload is again x with the same remaining b. The tag is closed, neither head binder substitutes into it, and its sole copy in the left seed stays in that rigid operand. The additive labels commute under these exchanges. Thus all later yᵢ are x with remainder b, on this one specified route. Both x and U miss P. Their initial two-operand stop has last argument I, then one operand, then a binder. Every required early test passes, for every finite M.

### The changed redex and the applied route

Write z = x A, w = U A. Follow b under the application, giving z → w. In the positive reduction of z the single old redex is copied by supplying e. Every retrieval copy contracts it in g_d₀. The one main copy first becomes (λs.O(C,s,D,V*)) D. Its binder and application survive the reductions under s exactly as the D D of P. There are no other residuals. The reduction of w described above goes to P₁. This is the projection of b through the positive path.

For the label check, exchange b past the seed and receiver heads by substitution. For A₁, supplying e duplicates b into the main tag and the one retrieval operand. That second copy is consumed in both paths, before the c substitution. For Aₙ the same exchange takes place at each of its retrieval copies. At the main copy the two supplies specialize r,q but leave the redex over s in place. The selector reductions performed under s on the positive path are exactly the same after substituting D for s on the negative one. They do not inspect s, and the argument D is not reduced internally. The discarded argument D D V* is left alone. All exchanges are contractions in disjoint subterms or ordinary substitution squares, so the endpoint P₁ agrees with additive labels, not just as unlabelled syntax. Continuing there by the prescribed old openings identifies the applied routes. The reader is still an extra argument at an early input. The bare wrapper is a x, with local a in operator position. It does not apply x to A.

### The same old operand cannot authorize the applied term

Here is a stronger obstruction using the ordinary [Release balance §2, equation (1)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/release-balance.md#L37-L51) and [the early descent test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#L73-L77). These earlier route results are dependencies, not part of the Lean proof.

If Z →* P, its depth-zero display gives a route r. Every display of Z of depth at most two gives the same infinite route. Indeed a first split after k choices would force depth at least k+1+h−3 ≥ 13, where h ≥ 15 is the original minimum raw depth. The bound also covers h infinite.

Suppose Z →* Y, and any proposed negative comparison at Y has old restriction b′ : Y →* W, with W admitting a display of depth 1. Prepend b′ to that display to obtain a route s of Y at depth 1. Prepend instead the proposed left path a′ to its selected old wrapper and take the **same** W display, giving a route t of Y at depth 2. Prepending the fixed Z →* Y makes them equal by the preceding paragraph. By bijective transport along that path s = t already at Y. But t is exactly the result of transporting s along b′, inserting it at the indicated wrapper and pulling back along a′. Thus s is the comparison's repeated route, by uniqueness on every finite prefix. The corresponding W display agrees with the prescribed route at its first choice. Since M ≥ 1, the first early descent would give y₁ →* P, contradicting its negative test. This proof uses only the one-step early exclusion after invoking the short-display bound.

Apply this with Z = x A, Y = x A or U A and W = U A. It excludes **every** proposed left path with that old endpoint. In particular neither the lifted b nor identity at U A can serve. More generally the same argument works whenever W admits a display of depth d ≤ M with d+1 < h−2. Use depths d and d+1 and the early test at d. For d = 0 the initial negative test already fails.

**Consequently no one-round loss in any context can give this old endpoint.** If Z →* P and Z ⇒ W in one parallel round, strip that round past the given hit. At P the residual round is either identity or exactly the contraction of D D, since D and Q are normal and the waiting supply did not yet exist. Hence W →* P or W →* P₁. If W loses the hit, its display depth is exactly 1. This also applies to an arbitrary context with any number of copies of any changed inputs, provided each input changes by one parallel round. The two Lean theorems `oneRound` and `contextLoss` verify the full directed dichotomy. The preceding ordinary argument then excludes W as the old endpoint of a negative trial on **any** Y reached from Z, even with an unrelated long restriction into W. This rules out repairing the applied comparison merely by a different reader or by duplicating its arguments.

If the full ordinary [Meeting prefix §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#L81-L118) is used, the condition d ≤ M in the general bound can be dropped. A displayed route fixed by the comparison would agree forever, contradicting its finite prefix bound for any finite d. In particular every prospective W here must have minimum depth at least h−3. Only the elementary d = 0,1 cases are needed for the one-round exclusion.

### The shortest competing reduction has to be long

There is a useful quantifier in the last bound. For **any** ancestor Z
reaching P and **any** old endpoint W as above, every reduction Z →* W
has parallel length at least h−3. Indeed transport the depth-zero display
along that reduction. Each parallel round costs at most one more displayed
choice by [the marked opening estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/release-balance.md#L29-L35).
Thus a path of length n gives a display at W of depth at most n, while
the preceding argument requires depth at least h−3. If h is infinite
there is no such endpoint. If h is finite the lower bound is at least
twelve parallel rounds. The shortest path need not go through Y and it
need not carry the labels of the trial. For Z = Y and the actual old
restriction this also follows directly by taking d(r) = 0 in Release
balance (2). The bound on **every** competing path uses the short
display argument as well. This is an ordinary consequence. The Lean
test only deals with a single parallel round.

### A direct print cannot supply the hit

For either version of A and **every** reduct m of λa.a D H′, with H′ arbitrary in the local scope, m A misses P and reaches P₁. The rigid exterior and normal D persist, and A discards its stage. See the Lean theorem `anyRaw`. Each raw front and back begins with ten such fields by [the actual installation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#L37-L43). In fact no such raw print reduces as a whole to the positive application either, since a further path to P would contradict the outer binder. This does not exclude other reductions under the intervening fields or use of a different subterm hidden in a printer program.

For every fixed spelling Y, Y =β B[Y], so Y A =β P by the same calculation at the exposed field. Thus the reader is constant on fixed classes at the level of β equality. In particular it takes S itself to the class of P. This does not show that the evaluation preserves S. By the original opposite-expansion argument every actual approval represents S. Conversely [Route order §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/route-order.md#L61-L88) gives a negative trial on every S spelling. Under those ordinary results the existence of *some other* approval of z or w is equivalent to P =β S. The restricted no-lift result above does not assume either answer.

**Next decisive test.** Can a printer use a reader at an actual interior payload and give the applied term an old restriction whose transported display is long enough to evade the preceding short-display exclusion, with a different repeated route? Such a construction must supply the actual right path from B[applied term] and pass the early checks there. A cheap endpoint such as U A or P₁ cannot do it. Further variations of the builder alone do not address this condition.

## 6. Verification and limits

The [exact Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7929838280)
uses the code schema `real u = code (λe x a.a e u) .i` and an independent
seed body v. Specialize u to H(a,x) and v to H(a,l l v) with the installed
f,g. Lean S denotes the problem's C. Use the combined input of
[(52)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7927811859)
and append the linked block with exactly one LF between blocks and one
final LF. From formal, on 6f9296529c679baed29abc25e5838dca92afbccf
with the two imports and their dependencies built, run
`lake env lean -DwarningAsError=true --stdin`. The combined SHA-256 is
`cef162ea2bb29e6f7f8837aa4775d1e26595f5d7657ae538a1aad893c1b992db`.

Lean 4.33.1 passed twice, the second time after independently compiling
the nine source dependencies to a fresh scratch directory. The sources
agree with 2bc131d9373a716dadbb27160c5318b5f3fa0674. Printed axiom sets
are contained in propext and Quot.sound. In the appended block see
fullTrial, oneLater, arbitraryEnd, noEarly, failsDirect, singleUse,
oldDirect, anyRaw, oneRound and contextLoss. The parallel change in
the witness has one root contraction by inspection. These checks cover
directed tests, including exclusions for all paths. Origin tracking,
the labelled comparisons, actual approval and the claims using the
release bound are ordinary arguments. An independent adversarial check
of the negative arm first proposed a counterpath to P. The path ends
at P₂, after both applications have fired, and the objection was
withdrawn. That review confirmed the distinction between the single
retrieval in A₁ and the common origin of the copies in Aₙ.

For a separate bounded check run

    python3.12 -B experiments/astra-dec21/reader-origins.py

The [script](../../experiments/astra-dec21/reader-origins.py) has SHA-256
`b4e04344909d646022db1e660179edb1d514f8344ff2eb3f861c544b9598154b`.
It computes individual origins and additive weights as affine expressions
in distinct initial variables using de Bruijn syntax. It holds f,g opaque
in the seed. Both readers passed on each of three test bodies with the
actual prefix and bracket compiler. All six cases gave one marked residual
at the positive endpoint, the expected final origins in the right D and
Q and equal labels at the projected endpoint. Twelve early exchanges
passed too. The tests ran with Python 3.9.6 and 3.12.5. They do not execute
the installed enumeration or justify an unbounded miss.

Neither the affirmative reader nor the exclusion of this particular old
endpoint resolves P versus S. The missing step concerns an actual return
on the selected route of the unchanged printer.
