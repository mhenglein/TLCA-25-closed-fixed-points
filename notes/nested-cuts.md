# A finite depth test before separation

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817910818) · [Cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818127863) · [Counterexample and change of terminal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818179989) · [Repaired threshold](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818388034) · [Review and checks](../reviews/nested-cuts.md)

For one list with padded releases there is a computable test of **every finite bound** on

    L = min over instructions of (padding + least display depth of the input).

A display follows any sequence of wrappers to a literal recursive call. There is no assumption that only one such route is possible. In particular the test works even if the intended fixed points P and S have already merged. They merge exactly when L is finite. Deciding each bound does not decide finiteness.

Section 6 gives an instruction making the **entire count** one in the finite case and two in the infinite case. We do not know which case holds for this instruction. The reduction uses ordinary proofs including [the operand history lemma](splitting-heads.md#getting-an-old-operand-edge) and [noncrossing](gate-intervals.md#1-noncrossing-without-a-normal-form). Only three program properties were checked in Lean. [TLCA 25](../research/problem.md) remains **open**.

## 1. The list and the new terminal

Use the [six-argument stage and four-argument terminal](earlier-releases.md#2-the-list). Here are the templates at free p,q, with field name a, first numeral t₀ = λh.h I and successor s(t) = λh.t h I. Use pure β on finite untyped terms. Application associates left.

    G(t) = q p q a t
    H(t,x,v) = p p q a t (a x) v
    B[x] = λa.H(t₀,x,G(t₀))
    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (G(s(t)))) v)
    g = λp q a t.H(s(t),U(t),G(s(t))) G(t)

Use §5 for V,U. Install p=f,q=g, write F = λx.B[x], and let S = A A I with A = λl v.B[l l v]. We have S →² B[S]. Each raw printed payload is fixed and equal to S by the link argument in §5. This property will always be obtained **before** testing separation.

A finished field is a binder over a stage H with literal normal generators and normalized numeral, having tail either G or another finished stage applied to a tail, with children one level deeper. In reductions we also allow the iterated successors before normalization. Recall the [reading proof](delayed-register.md#3-shortest-depth). The old wrapper a x is carried intact through completed blocks. All additions are raw prints up to reduction. The arities on the operator spine at a stage run from six down to one. A finished stage requires a six-argument stop, and the wrapper and tail reduce independently at that stop. In a nonempty tail the application cannot fire since its operator has no abstraction reduct. The four steps of G are needed before giving such a tail. Recurse on the smaller pieces of the target. The [cofinal waves](proof-order.md#1-the-two-index-schemes) complete any reduct to a finished one, also with earlier wrappers marked. This uses normal generators, including their open print expressions.

Let K be first projection, J = λu v.u v and C = λu v w.u w (v w). Use the normal Church tree Q of the [tested SKI code](return-components.md#1-a-return-that-reads-every-part-of-its-code) for F. Thus Q takes four operators for application, C, K and I. The expression encoded is

    (C I I I (K I I)) R

where R is the [forward compilation](../formal/FrontierResearch/Generator.lean#L52) of F. Put

    D = λr q.q J I I I (q J C K I (r r q))
    P = D D Q.

Both D and Q are normal. The only redex is D D. Firing it creates the next closed D D under a waiting binder q. Supplying Q gives Q J I I I (Q J C K I P). The outer traversal gives I, the inner one gives F. Hence P →* B[P] with exactly the recursive P in the old wrapper. This path extends full development at P, so waves with one such opening and exterior work on the old fields overtake any finite path. In particular every reduct of P can reach a finite nesting with old terminal P.

Write δ(W) for the least d such that W reduces to d nested finished fields following one chosen wrapper at each, ending at literal P. At d=0 require just W →* P. Use infinity for no such display. Keep enclosing names free. Each field choice costs one whatever its position. Write ρ for the minimum at all raw V,U with the actual successor indices, including their normalizations. Taking the unnormalized indices already gives that minimum.

## 2. The root test

A spelling means a term equal to a closed fixed point, possibly with extra names held free in that equality. From a spelling obtain a finished field by joining it to B on that fixed point and continuing the latter to a finished forest. **Every** payload in the resulting field is a spelling. This also holds in any other finished presentation by completing a join and reading its old wrappers. In particular every payload there has an abstraction reduct.

There is a decision for W →* P on this promise. Take the weak head path to the first binder. At each two-operand stop with a binder as operator compare the three parts with D,D,Q. These are all the necessary stops by [exact factorization](../formal/FrontierResearch/WeakHead.lean#L284). For each of the three normal targets test weak heads recursively at binders and variable heads with their exact arities. Run the subtests in parallel. A finite mismatch rejects that stop and complete agreement gives actual reductions.

If neither happened, there would be disjoint holes in the required three normal forms with every surrounding test successful. Indeed there are finitely many requested nodes. Each outstanding outermost hole has a term with no weak head form at its local names. No substitution can enable its head computation, which never consults an external variable. Thus W reaches a damaged P. This would contradict the fixed promise as follows.

* Run one activation, stopping with an installed B and no extra work required in the recursive call. The all-I traversal demands every subtree of Q and its application prefixes. At a node the two children are used in turn as operators on the continuation, since J implements application. Every leaf kind occurs. Thus the argument J and all three identity arguments in this traversal are tested too. In the second traversal the initial C I I I (K I I) acts as I, forcing every part of J,C,K,I supplied there. The node supplying the discarded operand of K was already tested by the first traversal. This is the [two-traversal check](return-components.md#which-cuts-stop-the-program) with the shorter recursive expression r r q.
* The spine down to the two traversals must also be intact. A missing demanded part blocks before exposing even a binder. After the second prefix the undamaged code for R can be decoded to F with the possibly damaged recursive argument left alone. The spellings property then applies to that argument in its old wrapper.
* Hence four activations have to succeed. They require all the initial data. Only the recursive expression in the first D and the operand D can still have damage after the first test. On the next call both applications in r r q, the operator r and the supplied q are required. The second r is required as operator one activation later. Apply the same check to the initially passive D, first active at the second call. Its last possible damage is required by call four.

This proves termination. The argument does not infer that an open term without a weak head form is inert in all exterior comparisons.

**Why the earlier terminal failed.** I first tried D D I with

    D = λr i a.i (λp q t.p p q a t (a (r r i)) (q p q a t)) f g t₀.

In the first D only, replace the body under p,q,t by the installed stage with payload D D I and the surrounding a. That open replacement has no weak head form, yet the altered call still gives B[D D I]. A failed weak head test at this body cannot be dismissed by the fixed promise. The new code must traverse its data before it can supply the outer binder.

## 3. The terminal in a normalization

Use [the box projection](normal-inputs.md#1-a-projection-for-any-literal-target). Boxes are inert unary constructors, with ordinary internal β, and erasure drops them. Normalizing any disjoint collection of normalizable pieces at once can cost at most **three extra choices in total** in a display of this P.

Here is the new terminal calculation needed by that projection. Mark the whole self-application D D, even if decorated inside. At its contraction mark the sole new self-application immediately under the waiting binder, before q is supplied. Other reductions copy or erase whole marks. Nothing can change the interior of a half before it acts, by normality. Trace one succession of marks.

* An initial operator box blocks immediately. After the first application, the two halves come from the original right D, with additional root boxes according to its original outer boxes and the two occurrences of r in the first body.
* At the next application each new half comes from that argument, with any additional boxes of the two r occurrences of the original **right** body. A box on the operator r prevents the third application and one on the argument r prevents the fourth at latest. If four applications are possible then subsequent operator roots are unblocked forever. The test is deterministic for every copy of a given generation. Boxes on the entire marked application or on q do not prevent its internal contraction.

The infinite alternative is incompatible with an internal normal form. In any proposed finite normalization in this case there would be no marks left. To see the problem, erase the boxes and choose n greater than every generation reached in that path. At generation n replace the self-application by a fresh variable z. At generation j below n use its one-step body with the generation j+1 replacement inside. Marked steps become literal equalities. Other steps replay since all replacements are closed apart from z. The resulting source applied to Q reaches Bⁿ[z Q] by the ordinary traversal. The endpoint would lack z altogether. This contradicts confluence since the old wrappers retain z Q through every completion.

In the finite alternative let j ≤ 3 be the first blocked generation. Use the same replacement ending at j. Every surviving mark of the normal form has generation j, since an earlier one could still fire. Join its open erasure to Bʲ[z Q] and complete on the latter side, keeping z Q untouched in the old slot. Substitution of D D for z now gives a display of depth j from the erased normal form. This handles early openings even while the recursive occurrence has not received Q.

The [projection proof](normal-inputs.md#2-three-choices-suffice-at-the-terminal) now applies at the end of any display. More explicitly, it boxes the operator of each exterior application around the pieces and lifts a competing reduction to a display. The internal normal form on that side can be taken by normalizing the boxed terminal first. The wrappers of the exhibited route persist after erasure and exterior completion. A whole displayed P is never used as an exterior operator there. The corresponding path on the other side starts after the specified normalizations. Thus every old choice of the competing display stays selected. Extra choices are needed only inside its terminal.

I first expected one opening, then two. Blocking both decoder heads in each half and just the second r in the second half allows **three** self-applications under internal normalization. The [finite check](../experiments/nested-cuts/trace.py) exercises this pattern and the open replacement. The upper bound needs no assertion about minimum depths in this example.

## 4. All earlier operands at once

Given a path from W to a specified finished field, expose the field binder, then take the [head stops of the closed cut](spine-addresses.md#4-what-can-be-done-on-a-closed-proof). At a stage keep six operands with the operator and operands still reducing separately to the requested data. Expose the wrapper to a Y. At a nonempty tail split off its permanent application and continue on both sides. At G take its four-argument stop. Keep **every** payload Y at this early stop, even if the prescribed value has already executed its program. The head stops are found by factoring the supplied reductions or by searching with the component reductions as witnesses.

Normalize the remaining pieces going to the normal generators, indices and prefix data. This gives the prescribed field with the early payloads. Call these slots old relative to this prescription. For an arbitrary positive display of W of depth d we have the disjunction

1. Some early Y has a display of depth d−1.
2. A raw print has a display of depth at most d+2.

### Why these choices suffice

The first binder may be exposed by head factorization of the competing display. At the remaining stops, each required head step is in a subterm without an abstraction reduct, under just the permanent name a. It stays possible to take the head steps first without losing depth. Until such a step is taken, its residual in a surviving copy still lies on the operator spine of that subterm. It cannot hit D D at the display terminal. The only subterms on the upward left-edge path there are D D and P, both admitting an abstraction, since P is the right operand of a wrapper. The residual squares thus leave the selected terminal alone. Completed fields retain their selected old wrappers under the exterior work.

Apply §3 to the disjoint normalizations at these stops. In the resulting display the first choice must come from one of the prescribed slots or a fresh print by the finished forest reading. The latter gives alternative 2 after subtracting the first choice.

For the former we need the original d−1 **without the three**. Mark the whole a Y at each early stop distinctly, before normalization. Track these marks through the projection. A marked application stays whole up to work inside Y since the head is permanent. At the projection square the same mark can be read on both paths. Indeed the substitutions and structural rules [there](normal-inputs.md#crossing-an-edge) carry an extra bit on an application exactly as for an inert constructor when that application cannot contract. Equivalently write each marked wrapper as a unary constructor with its own head a recorded, allowing work on its argument. The normalization uses none of its interior. The operator box at such a wrapper, if used in the context version of the proof, never has to cross.

On the competing side the selected wrapper in the finished display travels as one whole occurrence. If its continuation is marked it was already marked there. A different copy cannot insert its own application root into this one. In particular a mark inside the payload would not suffice. On the prescribed side the old wrappers keep their marks and new ones receive none. Thus in the old case the selected wrapper **already at the competing display** has payload reached from Y, without using any later opening. Prepend that reduction. This gives alternative 1. Marks inside other early operands or in discarded copies do not affect this inference.

### Nesting

The same cuts may be made recursively in specified slots to any finite height m before the **single** normalization. For d ≥ m expose each new binder only as the immediate payload of a wrapper headed by the preceding permanent name. To make the next field we enter through a Y at level i < m. Surviving copies of an exposed inner binder always keep that immediate parent, so no outer substitution can reach its local names. Steps at stages and tails work as above. A head step in Y could hit the terminal only with its wrapper headed by the i-th binder. That would make this binder the d-th one. Following the immediate wrapper parents upwards would identify the outermost binder with one strictly inside it. This rules out the hit even with copies. Marks and the matching argument may now be applied down the shared old choices. At a first fresh choice at level j we obtain a raw display of depth at most d+3−j. At a final early slot at level j reached through old choices we have the exact remaining d−j. If a stop **inside** the last payload is also desired, require d>m or first extend P by one more old choice.

### The search

On any spelling W and integer k ≥ 0 use §2. On success accept. On failure with zero budget reject. Otherwise take any such finished comparison and try all its early payloads recursively at k−1. They are spellings by §2. This is a terminating procedure on the promise, and acceptance always gives an actual display by prepending the independent completions. Moreover

    δ(W) ≤ k   and   k+3 < ρ     imply acceptance.                    (1)

Indeed the fresh alternative is impossible and the induction takes the old one without any depth loss. This proof uses no assumption on a unique slot or on the cost of the supplied comparison. It permits arbitrary nonnormal terms. Only a finite tree is searched at each k.

## 5. A computable test for the threshold

Use two instructions at address j. One has default input x=S, the other a closed x with a supplied proof F x = x, falling back to S as needed. Use any total effective schedule with padding N ≥ j+10 at both ends. The literal output to be decoded is Y=Bᴺ[x]. Make a normal program Aᵧ = λi.Y′ by replacing every application u v recursively by i u′ v′ with i fresh. Then Aᵧ I reaches Y in **two parallel rounds**, including with nested applications and binders. First substitute, then contract every introduced I u′ inside first.

For the corresponding raw print use

    B¹⁰[M(t) I],              M(t) = t I T p q t.

Use p and q free throughout the ten templates, with fresh local binders and each initial index t₀. Use a closed normal T for each endpoint such that M(t) reduces to Aᵧ at the corresponding index. These are legitimate normal generator bodies. In T = λp q t.… one can protect every application of a program by t I, neutral in the template and equal to I on every numeral. Decode the spine index by the [sentinel procedure](key-projection.md#3-replaying-a-comparison-at-a-free-base). Compute the code of Aᵧ and use the forward interpreter. Its behavior at free indices is irrelevant to the reduction at a supplied numeral.

If the instruction reads the syntax of F or P, use [effective installation](certified-histories.md#1-install-a-reader-at-each-address). More explicitly, from an integer for an address program one can write down both protected templates, the installed operator, S, and the code Q and P, without running that program. Apply the program recursion theorem to an algorithm with this index parameter, using the side and address as inputs. At §6 the algorithm checks **finite traces** on those terms. It need not decide that an arbitrary search will terminate. Every accepted certificate proves fixedness directly. For example it can include the two arms to a literal common reduct. This avoids assuming that the operator already has the desired count.

The raw prints reduce to B¹⁰[Y], thus are fixed and convertible to x. Opposite front and back expansions at address j give B[V(tⱼ)] = B[U(tⱼ)] by [the link calculation](delayed-register.md#1-no-extra-stage-argument). Each input therefore equals S, including before any separation argument.

Define

    L = min { N + δ(x) over the two instructions at all addresses }.

**Estimate.** With the usual convention for infinity,

    L+5 ≤ ρ ≤ L+10,                   δ(S) = 1+ρ.                       (2)

The upper bound on ρ follows by reduction and old choices. S cannot reach P before its first binder, since the argument I differs from the normal Q. Its old choice returns S, and every raw print can be selected in one field. This gives the exact value at S.

At a finite minimum ρ, a departure in the first ten literal fields would cost at least 1+ρ by reading the chosen new slot. Thus M(t) I has a display of depth ρ−10. Normalize just M(t) to Aᵧ by §3, losing at most three. Advancing two further parallel rounds loses at most two. Indeed project each round across a display by the parallel diamond and finish the exterior. On the terminal the only possible step then is D D, and one canonical opening completes that round. We have δ(Y) ≤ ρ−5. Every one of its N old choices is now forced by the very same 1+ρ argument. This proves the lower bound. It also shows that a default cannot attain finite L.

The ten fields remedy a problem with [my initial threshold](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818250871). With only a bound of five between the decoded minimum and the raw one, a display could already have left through a fresh print during the decoded padding. Including S in the decoded minimum could likewise make it smaller than every N+δ(x).

**Algorithm.** Decide L ≤ m for successive m starting at zero. Stop at the first positive answer or the requested bound. At m try the §4 search at x with budget m−N for all instructions having N ≤ m. This requires just the addresses j ≤ m−10. Every hit proves L ≤ m. If L=m, a minimizing x must succeed by (1) and (2). This gives a total decision for the finite bound, irrespective of choices of comparisons in §4. One may also run the search for all smaller budgets in a single query.

Finally L finite implies P=S. In any display from S every selected payload represents S since all prints do. Conversely if P=S, join S to P and continue to the cofinal openings of §1. This gives a display from S and (2) applies. Thus L is finite precisely on a merger.

## 6. An operator with a conditional count

Here is one concrete schedule for §5. Give every finite certificate an address, and set the back to the default. In addition to a fixedness proof for x require

    x →* E[U],        x →* U,        U →* Z ←* B²[U]                    (3)

where E is a finished field with one designated old position and all remaining slots supplied with proofs of equality to S. U is closed. Obtain such data for any fixed x by joining it with B[x], continuing the latter to a finished field and taking the surviving original slot. Fixedness gives the last comparison.

On the left path U →* Z start with distinct preorder numbers. At a contraction with application word a and binder word b prefix a R[b] to the result and v A[b] at a substituted occurrence with word v. Count all bracketed symbols as well as numbers. Let h ≥ 1 bound the size of each contracted binder word on this finite path. Put

    M = max { r(V) | U →≤2h V },

using individual contractions, where r counts the most right application edges on one downward syntax path. This is a finite computation. Supply a walk on U to depth M. Require a negative §2 root test at each input from zero through M. At each step expose a field with a specified slot equal to x and all others equal to S, with proofs. Pass to its early operand from §4. Check finite traces for all this data. No success of the root test is allowed on this walk. In contrast to §5 the walk takes **one specified slot only**. Allow enclosing names with conversions holding openly.

Put N=j+10+M for valid trials, and j+10 for defaults. Use x on a valid front and S otherwise. All this can be checked against finite syntax. In particular finite traces of weak head mismatches suffice to reject all candidate stops. The negative computation does not use the test L ≤ m to decide its own validity.

**Upper bound.** Any fixed x outside P,S supplies such data. The early operands remain equal to x. Indeed present each new input by the same join procedure, with surrounding names free. None can reach P. Thus x would be released and equal S, a contradiction. This includes divergent spellings. It works also when P=S, since the walk can follow the old position and ignores other payloads equal to S. Hence the count is one if L is finite and two otherwise.

### Why this walk is relevant

Assume for a moment that P and S are distinct. The walk must then detect P on its promise. We give details of the reduction to the [seed argument](seed-recognition.md#3-finding-an-original-edge-within-a-bounded-search), since an upper bound of two alone could be enforced by releasing everything.

At a spelling of P each finished field has exactly one slot equal to P, all others S. Compare with B[P] and retain the old wrappers on both sides. The sole P on the latter side cannot be newly printed on the former. Thus two displays agree on the common part of their routes in any finished join. By §4 with ρ infinite the early operand at that unique slot gives a display one shorter on any positive display. Consequently it suffices to prove δ(U) ≤ M when x=P in (3).

Take a shortest display at U, of finite depth d by confluence with P and the canonical waves of §1. Every display from Z has depth at least d+2 by the two literal layers. Project U →* Z across the chosen display. This forces two successive contractions of the marked D D. If the first survives, the displayed terminal is unchanged. If the second survives, abstract it after the first by a variable z. The expression under the waiting binder with Q supplied reduces to B[z Q]. Join openly and restore D D in the old slot. Either outcome violates the lower bound, also if the second occurrence was under a binder during the projection. More precisely if no second marked contraction occurs the abstraction works on all copies. A second contracted copy has a binder word containing the original right D binder word, since it came from the operator r in the first body. The first contracted word is that of the left D. These residual binder words occur on the supplied path by the ordered history squares. Thus both displayed binder words have size at most h.

Apply [the original operand argument](splitting-heads.md#getting-an-old-operand-edge) to these two binders. It gives U →* V within 2h steps with a display still of depth d whose final right edge in D D is traced intact to V. The additional argument Q is outside the selected application. The argument uses only the two binder words and that the terminal has no other initial redex. A step at a different binder leaves the terminal intact, and unless the immediate operand already has its original edge, fresh numbering after such a step strictly decreases the bracket count.

Append this same display through V to both x paths of (3). Join the results with the [additive labels](gate-intervals.md#1-noncrossing-without-a-normal-form), independently of the preceding words. Extend the common term to canonical waves on the shorter display, reaching at least d+1 layers and literal P. Both selections agree through d+1 by uniqueness. The new D D at the endpoint descends from the marked one in **each** terminal. Here are the details for this last inference.

Use a closed constant for D D, with its sole step to the body containing the same constant. Every reduction lifts. Its sole step commutes with substitution, and parallel development has the usual triangle with this extra case, taking the first step as full development at the constant. In particular canonical waves from either terminal overtake any lifted continuation. In a later literal P the only possible mark is its D D, since there is just one redex. If this P were unmarked for one arm, continue the lifted path to canonical waves from that arm with a deeper marked terminal. The later old slots must agree by uniqueness. But the old closed unmarked P cannot receive a mark from outside its wrapper, a contradiction. For an unmarked P at the root the same argument needs no wrapper.

Now project back from the right D binder of the final self-application. Each marked step takes it back to the previous right D via the second r. Outside steps move the entire closed application. Give width one to the first d+1 wrapper edges to the selected payloads, zero elsewhere. On the shorter display one unit goes on the right edge in D D, on the longer none. This follows because the path back through the marked application goes to the right D itself, and the first d old edges on both displays retain their units. The one extra old edge on the longer display is already outside its terminal. By the intact operand edge at V the widths on the path above that edge in V are identical in the two copies, with total d, translated by one. An interval of width greater than one would cross its translate, impossible by noncrossing. Hence d ≤ r(V) ≤ M. This proves the detection claim **under separation**.

## 7. What must still happen at a merger?

The same walk cannot be justified merely by the absence of roots. If L is finite, choose a minimizing trial. It is nondefault by (2), and

    δ(x) = L−N,                  δ(x)+M+10 ≤ L.

Thus the §4 search finds its display. At every prescription of the first δ(x) levels by nested cuts a shortest display must use existing early operands right through to a root hit. No fresh choice is possible, even taking the projection loss once. In particular taking long closed comparisons no longer entails paying a normalization charge per level. A slot still reducing to M(t) I with M(t) normalizing to the specified guarded program can also be excluded when there is room for its decoding cost and outer padding. For example, from depth h at such an operand first open P once if h=0. Factor to the final application, normalize the two parts, and spend the two decoding rounds. This would give δ(Bᴺ[x]) ≤ max(1,h)+5 for that instruction. A value below L is impossible by (2) and old-slot reading.

The decisive issue is a different choice through an earlier operand of an **already activated** slot. In (3) the chosen walk starts at U and follows specified slots. A display found by the search at x need not give one on that walk within its budget. Even agreement up to a large finite depth cannot replace agreement through the terminal in the interval proof. The [delayed call](delayed-register.md) and [moving stage](earlier-releases.md) use different programs, so neither resolves this schedule.

**Next test.** At the first accepted threshold m=L, the tests on every instruction with N≤m have genuine finite comparisons available, independently of the truth of separation. Can one force a minimizing display into an instruction of strictly smaller N+δ(x) by tracing its first activated departure through these comparisons? A repetition of the same activation must be addressed. In particular the decision at each m supplies no computable upper bound on the first successful m.
