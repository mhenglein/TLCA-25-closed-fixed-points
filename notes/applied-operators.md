# Testing a waiting function in all contexts

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7860286058) · [Origin test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7860361614) · [Review and checks](../reviews/applied-operators.md)

Use the [tagged list](meeting-prefix.md#1-a-tag-with-a-known-origin) and [displays](substituted-displays.md#1-what-is-demanded-at-a-return) to its protected call P. Can a short display at a minimizing exit be lost just by changing functions in a term which copies them, passes them to one another, or feeds them to themselves?

* For functions prepared as below, **ordinary applications to closed arguments suffice** to detect the first possible loss. This holds with no test on what the functions do with their operands after producing their first field.
* With the tree condition in §4 one can compute the **sharp bound** for a delay in any context from the values on just r+1 tuples per function of arity r, given those values. A nested chain with one live argument at a time realizes the bound.
* For equivalent functions satisfying that condition **one tuple** per function gives the maximum increase, unless no increase is possible. Arbitrary initial spellings of the functions cost at most four additional choices **in total**, independently of their arities.

These are ordinary proofs. We give a [separate projection check and controls](../reviews/applied-operators.md). The results constrain where a merger could occur. Distinctness and the [unrestricted spectrum](../research/problem.md) remain **open**.

## 1. Which functions are tested?

Terms are finite, reduction is pure β under binders as well, and Ω = (λu.u u)(λu.u u). Use

    D = λr q.q J I I I (q J C K I r (r r q)),       P = D D Q,
    B[x] = λa.a D (f f g a t₀ (a x) (g f g a t₀)).

Here I, J, C, K, the normal code Q and the installed normal generators are as in the linked definition. A finished field has the binder, head and tag as in B, then a finished stage with receiver a and initial index zero, allowing a finite tree of stages. Each wrapper a Y carries one payload Y. Every wrapper survives subsequent completion once, with a reduct of its payload. Additions come from raw prints. In a **display** follow one wrapper in each of d successive finished fields reached by reduction and reduce the last payload to literal P. A zero-length display means reduction to P itself. Write δ for the least d or ∞. A choice can enter any wrapper of that field.

Write h for the minimum δ of the raw prints and H = 1+h. Every term admitting a finished field has δ at most H. Any raw print can be added and selected there in one choice, following new fronts to the required index, keeping the successor spine until the requested normalizations. Also

    δ(B[t]) = min(H, 1 + δ(t)).

Ambient names are allowed. Substituting Ω for any of these names leaves δ unchanged by [lifting the stuttering marks](substituted-displays.md#lifting-a-reduction). Identifying ambient names also leaves δ unchanged, by closing them all the same way. All local binders are fresh.

Take two finite lists of closed functions Uᵢ,Vᵢ in corresponding arities rᵢ ≥ 0. A **prepared** function has the literal form

    Uᵢ = λx₁ … xᵣ a.a D Mᵢ(a,x₁,…,xᵣ)

where the stage expression Mᵢ reduces, with all these variables free, to a finished stage at a with initial index zero. Vᵢ has the same form with stage expression Nᵢ. Write

    uᵢ(t) = δ(Uᵢ t₁ … tᵣ),                     vᵢ(t) = δ(Vᵢ t₁ … tᵣ).

These depths are positive and can be read after taking the r applications. Indeed at a stop before all are taken, the operator still has at least two leading binders with a head of arity two after all its binders. At a stop for P with two pending operands the required operator D has two binders and head arity five. With one pending operand D D has one binder and arity five. Neither match is possible. For a positive display factor the deterministic steps to the field binder first. Thus one can equivalently use the field body with the arguments substituted. The same conventions apply to empty argument lists.

## 2. The application test

Fix an integer cutoff b ≥ 0 or use b = ∞, always testing only **finite** depths. The following statements are equivalent.

1. For all i and all tuples of **closed** terms t, if uᵢ(t) ≤ b is finite then vᵢ(t) ≤ uᵢ(t).
2. For every context L, if δ(L[U]) ≤ b is finite then δ(L[V]) ≤ δ(L[U]).

L can have any number of parameters for the functions, any binding structure, and any number of occurrences, including zero. One direction uses the context applying a single parameter to the indicated closed terms. In the other direction the hypothesis works also for open arguments by the Ω observation above.

### Reading a stage with arguments

Here is the fact about a name collision that we need. Suppose a is a free name and in Mᵢ(a,t) the terms t may themselves contain **that same a**. Suppose this reaches a finished stage at a with a chosen payload having a display of depth e. Then

    uᵢ(t) ≤ 1+e.

Moreover there is a reduct of the open stage Mᵢ(a,x) to a finished stage with a selected payload Y(a,x) such that δ(Y(a,t)) ≤ e.

To see this, lift the path to the stage and keep the operands t masked, using [the one-level argument](substituted-displays.md#2-through-any-number-of-fields) at the **stage**. Work with a free throughout. A lifted mask has the form xⱼ with some stack of operands and specializes to a term reducing to the hidden concrete piece. Inside these masks ignore reductions and absorb an application whenever the mask supplies the operator binder. This works with open t since none of their free names is bound along the reduction. In particular a is already free at the source.

With every xⱼ set to Ω, the masked result can be finished at a. Indeed Mᵢ(a,Ω,…,Ω) had a finished stage reduct, so use confluence and completion. Equivalently wrap the path in λa.a D (–) **after** setting the parameters to Ω. No surviving mask in the finish can meet required syntax, since Ω with a stack never gives a binder or a variable head and its stack edges are all left edges. A surviving Ω itself fits no prescribed piece. Replay the exterior both openly and restoring the hidden pieces of the concrete stage. In the latter replay every original wrapper survives whole into the finish. Thus the selected wrapper was outside the masks and can keep its lifted payload untouched. This gives the required Y. The conclusion about uᵢ follows by changing just the receiver to a fresh name a′ in the open path, then substituting t. The suffix still works since δ(Y(a′,t)) = δ(Y(a,t)) by identification of ambient names. In the other direction a display of the field body with a fresh receiver can always use the indicated name a by identification.

### The first use of a stage

Strengthen 2 to expressions which can use extra symbols

    markᵢ(r,t₁,…,tᵣᵢ)

with arbitrary expression arguments. Read such a symbol as Mᵢ(r,t) on the U side and as Nᵢ(r,t) on the V side, recursively. This permits partial pieces of a function left after any number of its binders have been used. It includes L by writing out the prepared binders, head and tag and using the symbol for the stage.

Consider a display in the U reading. Track the outermost symbols as marks, keeping their argument expressions. Work inside a mark may be omitted. Its concrete occurrence stays a reduct of its reading, including after a substitution into the argument expressions. An exterior contraction can never use it to supply a binder, since an installed stage at any receiver has endless weak head steps, independent of the receiver and the payloads. Thus the exterior reduction replays for the V reading.

As in [the first-use calculation for fields](substituted-displays.md#where-the-input-can-act), a mark touching required syntax on the selected chain can only be the **whole root stage** of one selected field. The check uses just the open finished reduct followed by substitution. The normal pieces, rigid heads, D D and P are excluded by the endless head computation. In a join from that installed stage the six-operand stops retain the initial index and forward the receiver. The four-operand stop has second argument t₀ instead of g and no stop has the seven operands of a nonempty tail. A selected stage thus has initial index zero and its receiver argument r in the U reading reduces to the indicated field name a. The V reading of r also reaches a, by replay on the bare variable target. No mark fits at a variable.

Suppose this happens after j preceding choices. Write tᵁ,tⱽ for the arguments of the mark in the two readings. For a display of depth d we have

    uᵢ(tᵁ) ≤ d−j,                   δ(L[V]) ≤ j + vᵢ(tⱽ).                 (1)

Use L here also for the strengthened expressions. For the first bound one can restore the receiver to a in the U suffix. No reduct of that receiver can give a binder and it can fit required syntax only at a itself, by confluence with a. Keep the receiver marked in the reductions starting afresh at Mᵢ(r,tᵁ), leaving the separate arguments tᵁ unchanged. The name collision calculation now applies. For the second bound replay the prefix to that symbol, reduce its receiver to a and realize any suffix from the V field body at that receiver. The prefix can keep all unselected payloads arbitrary.

If there is no such use, the display replays unchanged. This includes d = 0. These statements also apply when a symbol would first be reached at an unapplied binder's body. They depend on no assumption that the function was fully applied in the context.

### Why a circular application is harmless for this test

Induct on d ≤ b for the strengthened assertion. In (1) the first bound comes with the open Y of the name collision calculation, satisfying

    δ(Y(a,tᵁ)) ≤ d−j−1.

Apply induction to the expression Y with the marked arguments inserted. Thus δ(Y(a,tⱽ)) ≤ d−j−1. This gives uᵢ(tⱽ) ≤ d−j using the same open stage, with the receiver freshened as necessary. The application test at the **single tuple** tⱽ now gives vᵢ(tⱽ) ≤ d−j. Finish by (1). The induction decreased the number of field choices, independently of the size of the argument and even if its expression contains the very same symbol. This proves the equivalence.

In particular the least finite depth at which any context can lose a display is exactly the least finite uᵢ(t) for a closed application with vᵢ(t) > uᵢ(t). The equivalence also detects existence of a display with no uniform depth comparison. If every uᵢ(t) finite implies vᵢ(t) finite then finite display existence transfers to every context. Use the same induction on the **source** display, requiring just finiteness on the target, and the application test for finiteness at tⱽ.

## 3. The whole loss on forward reductions

Assume Mᵢ →* Nᵢ as open expressions for every i. Thus Uᵢ →* Vᵢ, with the displayed binders and head already in place. Conversely any such reduction of prepared functions with matching arities must act just on the stage. Here is a stronger test.

Suppose δ(L[U]) = d < δ(L[V]). Then there exist a single i, a tuple t of ordinary **closed** terms and an integer 0 ≤ j < d such that

    j + uᵢ(t) ≤ d,                    j + vᵢ(t) ≥ δ(L[V]).                (2)

In particular the supremum of all positive increases across contexts is exactly that across the applications. Use zero for an empty supremum. No realizer for L or its arguments is required beyond finite syntax.

### Which side can move the terminal?

Give each application in a term a colour. In a β contraction only the contracted application itself is consumed as an application step. Every application remaining or copied keeps its own colour. If a path contracts only red applications and we project it across any reduction, the residual path still contracts only red applications. For one step across another this follows by marking both redexes. Identical steps cancel. A contraction inside an operand can be copied or erased, retaining its colour in every copy. A step in the body and a surviving enclosing step retain their applications through substitution. For parallel residuals develop the indicated sets inside first, taking their union in a square. Substitution with the colours attached is the same in both orders. Iterate the resulting rectangles, as in [Terminal forks §1](terminal-forks.md#1-what-can-already-be-in-the-target).

Now suppose the original reduction displays P at depth d and the **inner application D D** of that displayed P is blue. Across this display project any red-only path from its source. On the display side it cannot change this P. The only redex there is that inner application. Its surrounding payload is protected by its wrapper or is the entire term. Thus one can finish the exterior with this very terminal unchanged. The red-only endpoint still has a display of depth d. This argues about a specified display even when many other ones exist.

### Proof of (2)

Induct on d, again allowing symbols inside expressions. There must be a first use as in (1), after j₀ choices, so d ≥ 1. From there use the field

    λa.a D Mᵢ(a,tᵁ)

with a fresh receiver. It has a display of some depth s ≤ d−j₀ by (1). In this spelling distinguish applications in the inserted arguments tᵁ from all other applications. There are two independent paths.

* Replace tᵁ by tⱽ in the copies in this field. These reductions exist by the pointwise open reductions on the symbols and substitution, including for nested symbols.
* Reduce just the stage expression by its open path Mᵢ →* Nᵢ with tᵁ substituted.

The former uses only argument applications, the latter only other applications. Colour the D D application of the selected display by its origin. At least one of the paths preserves a display of depth s by the preceding argument.

If the first path preserves it, then uᵢ(tⱽ) ≤ d−j₀. The V bound in (1) gives (2) with j = j₀. Close the arguments by Ω, which preserves both depths.

If the second preserves it, use the name collision calculation on **Nᵢ**. There is an open stage of Nᵢ with a payload Y(a,x) such that

    δ(Y(a,tᵁ)) ≤ s−1,                  δ(L[V]) ≤ j₀ + 1 + δ(Y(a,tⱽ)).

The latter bound uses (1) and that very choice in the V stage. In the new expression only the arguments still have changing symbols. Its U depth is strictly smaller and its V depth strictly larger than its U depth. Apply induction, adding j₀+1 to the number of preceding choices. This gives (2), including the upper limit on j. The base d = 0 cannot lose a display by §2.

In fact this supremum is a finite maximum if positive. Choose any finite open reduction per function. On every tuple it gives a path of the same length on the field body after substitution. A single parallel round costs at most one choice by [Meeting prefix §4](meeting-prefix.md#4-the-first-exit-of-an-approved-input). Thus the finite maximum of the chosen lengths, or zero for no functions, bounds all increases. This argument also shows that the V depth in (2) is finite.

**Arbitrary independent changes.** Even without functions admitting fields, in a family of reductions inside disjoint subterms one can make all but one of the changes while preserving a specified display depth. Keep the one whose source contains the origin of the D D application, if any. This applies to individual occurrences, and also to nested contractions in separately substituted expressions as in the proof. It does not bound the number of times an application **origin** can be used by steps which create new redexes. For example translate each application s t in P to c s′ t′ and supply λu v.u v to c. On decoding, the application in this one abstraction supplies the D D application and the recursive r r in both halves. Indefinitely many successive D D contractions can then have the same application origin.

## 4. Sharp bounds from a finite list of values

We can dispense with the reduction requirement and get a numerical transfer under a different hypothesis. At each function on the all-Ω tuple assume the [tree condition](substituted-displays.md#3-several-parameters-and-incomplete-branches). At each finite height one can expose fields through that height on every choice, stopping also at a bare Ω leaf. Infinite branches and an unbounded number of leaves are allowed.

Write cᵢ = uᵢ(Ω,…,Ω) and pᵢₖ = uᵢ(Ω,…,P,…,Ω) with P at argument k only. Write Cᵢ,qᵢₖ for the corresponding V values. Then

    uᵢ(t) = min(cᵢ, minₖ (pᵢₖ + δ(tₖ))),
    vᵢ(t) = min(Cᵢ, minₖ (qᵢₖ + δ(tₖ))).                                 (3)

Indeed the tree formula gives a coefficient lᵢₖ for the first open occurrence of the variable as a leaf. It is positive since the root is a field. Use δ(P) = 0 and δ(Ω) = ∞. Clipping lᵢₖ at cᵢ gives pᵢₖ and changes no minimum. Open arguments work as well by closing ambient names with Ω. All constants are positive, allowing ∞.

For d ≥ 0, let b(d) be the **greatest** δ(L[V]) over contexts with δ(L[U]) ≤ d. The following recursion is exact. Set b(0) = 0. For d ≥ 1 take the maximum of

    min(H, 1+b(d−1)),
    Cᵢ                                    when cᵢ ≤ d,
    min(Cᵢ, qᵢₖ + b(d−pᵢₖ))               when pᵢₖ ≤ d.                     (4)

For the upper bound allow the strengthened expressions of §2. Without a hit the depth does not increase, and the first entry and its predecessors cover min(H,d). Every finite positive display at the U reading has a field so its minimum is at most H. At a first use after j choices apply (1) and (3). If cᵢ ≤ d−j, use Cᵢ. Otherwise some argument has depth ≤ d−j−pᵢₖ, so use induction on that argument and the last entry at d−j. The V depth in (1) can also be capped at H, since the replay reaches a field there. The first entry of (4) pays for the preceding j choices, one at a time. This includes the case of an infinite V bound.

For attainment start with P. For the first entry wrap the preceding witness by B. For the second apply the given function to all Ω. For the third insert the witness at the smaller depth in just position k and Ω elsewhere. Equation (3) gives precisely the required V value. Thus a **single nested chain** of ordinary applications and field wrappers suffices, even if the full context could use arbitrary recursion. This is a formula given the indicated values, with no assumption that they or the tree promise are decidable.

**Matching leaves.** Suppose that the open leaf depths on V are no larger than on U, before clipping. Then the sharp uniform bound on the increase is the least nonnegative integer e, allowing ∞, such that

    Cᵢ ≤ cᵢ + e                         for each finite cᵢ.                (5)

For sufficiency use (4) with the unclipped leaf depths instead of p,q, which works by the identical proof using (3) before clipping. Inductively b(d) ≤ d+e. Necessity uses the all-Ω applications. In particular the matching holds when corresponding functions are β-equivalent, by the open independence of leaves. Here e is finite by a fixed path to an open join and the one-choice bound. For functions agreeing at Ω and Ω I with the same positive iterate of B, [the two tests](substituted-displays.md#3-several-parameters-and-incomplete-branches) give the same single variable leaf even without assuming open equivalence. Thus (5) also covers these.

## 5. Initial spellings of any arity

Let F be an arbitrary closed function with F Ω … Ω admitting a finished field, using r copies of Ω. It reduces by head steps, now including steps **under any leading binders**, to

    λx₁ … xᵣ a.a E(a,x) M(a,x)

with E reducing to D and M to a finished stage openly. Indeed a finished field on Ω lifts to an open field at fresh names x, by stuttering. The head walk in the application must successively supply all r binders since its final head is the new field name. Trace the walk with one binder at a time retained instead of substituting its fresh name. This is just head reduction of F. Exact factorization to the variable head then leaves independent paths on the two operands. Normalize E alone to D, obtaining the prepared F°.

For every tuple t,

    δ(F° t) = max(1, δ(F t)).                                            (6)

For a positive display factor the weak head computation first to the field binder and then to its rigid head in the body. The same deterministic steps as at fresh names work with t inserted, since none calls those names as operators. Thus the stage is the same and the tag can independently reach D. A display of depth zero extends to one since P →* B[P]. Use positivity of the prepared function for the reverse inequality.

If F →* G then F° →* G° with this same arity. Indeed project the head path of F to the head form across the given path. A head step is consumed or remains one head step on projection over a parallel round. For a step under leading binders remove the same binders in that round and use the weak head case. The endpoint still has the head form, so these projected steps give exactly the head walk from G. The remaining reduction between the head forms restricts to the stages and gives the result after separately normalizing the tags.

### The price in arbitrary contexts

Prepare any finite family simultaneously. Then

    δ(L[F]) ≤ δ(L[F°]) ≤ δ(L[F]) + 4.                                     (7)

Use the [inside-first relation](substituted-displays.md#6-unbounded-weak-head-work-in-one-pass) with the last rule extended to a head step under any number of leading binders. This still costs at most one. For clarity, the rules start with variables related to themselves and structural closure under λ and application. After relating m to n one can append a head step from n. No structural work is restarted after using this last rule at a node.

Substitution and the projection square against a parallel round work as there. In the abstraction inversion a last head step can now give one more head step on its body, and in the projection of a head step one also strips leading binders. The [Lean stdin check](../reviews/applied-operators.md) includes both changes. Thus the pass projects across a display to another single pass.

At its terminal P the two D's and Q are normal. D D itself can expose the q binder, whose body already has variable head q. Consequently the pass on P takes only a prefix of the deterministic head steps through the field binder to the rigid variable head. Each such prefix completes to B[P]. As in the weak head calculation, use a fresh w for the recursive P in the decoding after the first two steps. Factor the known reduction to B[w] to its variable head. No such step consults w. Restore P. At ancestors on the selected chain the additional head rule cannot enter this terminal either. A field head is already rigid, and the selected payload has a permanent wrapper with rigid head. Incomplete stage steps have endless head computation without entering that wrapper. Thus the same terminal isolation proves the one-choice bound. The initial head preparations are one such pass. The disjoint normalizations of the E's together cost at most three by [the box estimate](meeting-prefix.md#1-a-tag-with-a-known-origin). This proves (7).

## 6. A cost that must occur on a single closed test

Assume the merger and minimum from [Terminal forks §5](terminal-forks.md#5-the-alternative-actually-reached-at-a-first-disagreement). For a trial input x of depth d minimizing N+d with its padding N, the first departure after k < d shared choices gives an early alternative A and a prescribed later one Z with

    A →* Z,           δ(A) ≤ d−k−1,           δ(Z) ≥ h ≥ N+d+5.

Suppose a family Fᵢ →* Gᵢ as in §5 and a context L satisfy

    L[F] →* A,                             Z →* L[G].

By (7) the prepared source has depth at most d−k+3 and the prepared target at least N+d+5. Apply (2) and (6). For one i, one **closed tuple** t and some j ≥ 0,

    j + max(1,δ(Fᵢ t)) ≤ d−k+3,            j + δ(Gᵢ t) ≥ N+d+5.           (8)

Indeed j ≤ d−k+2 so the second depth exceeds one. Hence the same ordinary test loses at least N+k+2 choices. If Fᵢ t comes from an approved input by reduction, its padding must be at least N+k+j−3 by minimality of N+d. For already prepared pairs the +3 in (8) becomes −1 and the last padding bound is N+k+j+1. No coverage of arbitrary applications by approvals is assumed.

Under the tree hypothesis one may take t **all Ω**. In fact dispense also with Fᵢ →* Gᵢ if the open leaves match as in (5). To retain j in (8), start with the bounds at L[F°], L[G°] and use (1) and (3) before clipping. At a first use either the U constant achieves its required bound, in which case use the V constant at the same function, or descend to an argument paying its positive leaf depth. The V leaf depth there is no larger. Add the preceding choices and the U leaf depth to the accumulated j. The upper bound on the remaining U depth strictly decreases in this descent. A replay with no hit is impossible given the gap. The descent must terminate at an all-Ω test.

For instance this excludes any such explanation by replacements between functions agreeing with the same positive B power at Ω and Ω I, where every early all-Ω application is already a **reduct** of that power at Ω. The powers at Ω have depth H and the early all-Ω applications then have depth at least H. They cannot satisfy (8). β-equivalence at the two probes by itself gives no such lower bound on the early depth.

### Why the tree promise matters

Take m ≥ 1 and

    U = λz.B[z K P],                      V = λz.B[z K (Bᵐ[P])].

These are prepared and U →* V. Both have the same Ω and P test values H. Indeed the payload at Ω has a permanently stuck head with pending operands. At P it reduces through P K →* D to D applied to the last operand, with one binder and head arity five. Neither has a field, so neither can display P. But on t = λx y.y the values are 1 and min(H,m+1). The selection on the right cannot stop at P before supplying the last operand, since it ends in Bᵐ[P], which cannot reduce to normal Q. Thus the all-Ω and single P tests miss even arbitrarily prescribed losses up to the common cap. In the intended schedule H > 1 whether or not the merger holds. The defect at Ω in this example has a stack.

### One contraction can keep opening the same call

Write Δ = D D and

    Ψ(p) = λq.q J I I I (q J C K I D (p q)).

Then Δ → Ψ(Δ) in one step. The same activation can recur in the following approved comparison. Use the [second code and approved W](instruction-order.md#a-second-code-using-exactly-d-d), with W = Δ Q′, W →* B[W], W =β S. Take an approval at address l with the context Cₗ and padding dₗ there, so a front extension of B[x] reaches Cₗ[B^dₗ[W],x]. Define

    Y = λy p h.Cₗ[B^dₗ[p Q′], y y (Ψ(p)) h],        X(p) = Y Y p Ω.

At x = X(Δ) the left arm takes three heads. On the right extend as stated and use as b **only** the single contraction Δ → Ψ(Δ) in the register. The common old child is X(Ψ(Δ)). At each new repetition the comparison is

    X(Ψⁱ(Δ)) →³ Cₗ[B^dₗ[Ψⁱ(Δ) Q′], X(Ψ(Ψⁱ(Δ)))].

The i previous register steps project to the two copies in this field. In the child they act under one further Ψ, giving exactly the next restriction after b. These are the repeated squares with the initial occurrence of Δ kept under all waiting q's. All early old inputs have last operand Ω until the field appears, so the negative tests pass at every length. The comparison is eligible with no positive test or merger assumption.

The i contractions in the auxiliary open the same Δ successively under waiting binders. After supplying Q′, the decoder of W can expose i successive old layers. These steps are all descendants by repetition of b. They are **not** one development of the original redex. After the first two contractions, every further Δ contraction already has the same original application colour, from the r r in the right D. Yet δ(Ψⁱ(Δ) Q′) = H for every i since W has depth H and these reducts admit fields. The growth does not pay for a minimizing exit.

The application comparison extracts one tuple but does not prove that this tuple is cheap to approve. A minimizer might store just Δ, which fails the first-field test at Ω. Even the example with Q′ has this feature. The next question is whether one can locate a **specific application origin** throughout a repeated comparison which supplies the genuine Q on a short branch, and constrain the paths from the other side that can ever consume it. The count is **open**.
