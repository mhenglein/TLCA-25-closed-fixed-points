# A direct proof on the untyped stage

28 December 2026 · [Question and plan](front-plan.md) · [Lean proof](Exterior.md) · [Full result](finite.md) · [Review](../../reviews/commands28/finite.md) · [Replay](finite-replay.md)

The result needed for [finite support](finite.md#5-from-a-bounded-suffix-to-the-whole-result) is now checked on the actual C021 stage. In Depth28.Barrier.Raw, exteriorAll proves Exterior for every set of data c and every F. In particular tightAny gives the tight finite-support theorem at **either** choice of head, with no numerical worker hypothesis. For the unbounded singleton, unboundedRaw needs only Listable and Program. The estimate theorem also takes a bill. The calculations with typed [ranked exteriors](ranks.md) are preserved as the earlier attempt and as finite tests. This proof uses neither their completion claim nor their counts.

## 1. Quantifiers

Use the raw [definitions](../../formal/FrontierResearch/Stages.lean) and [word of rounds](Positive.md). A tight word omits the false letter. Every paid step contributes the true letter and every strict free step contributes nothing. In a strict free step every selected contraction must pass the positive Seal test together with a two-lambda operand. All terms below are finite raw terms, including under binders.

Fix p before the tag, its spelling, the word and the endpoint. We will give a single finite description R of a relation on closed tags and bodies with one free name a. The required implications are

1. R has a Pattern, so at any fixed predecessor only finitely many tag classes can occur, using finite support for its terminal label.
2. Whenever u =β t and the actual item at level zero with payload X(F,u) advances on a tight word of length at most p to z, some further reduct w of z satisfies R(t,w).

The arbitrary continuation is critical. To prove (2), after any prefix of the path we may have an extra ordinary reduction d from that prefix to a term of our chosen form. For the next actual parallel step, apply strip to obtain a step **with the same flag** from the chosen form and a new ordinary reduction from the actual result. Finish the chosen form again. No ordinary completion moves are required on the tagged payload. We need no bound on the number of strict free steps.

## 2. Two literal heads

Write Y = D D with D = λx h.h (x x h). These are the definitions in Stages, including both binders. D is normal and neverD excludes it as a strict free operand. In a round starting at Y either it stays literal or it opens once. In the paid case we may always finish the advance of Y K at K′ (Y K′), where K′ is the parallel result on K. This remains true if Y did not open, since we are free to continue. The K argument is supplied only *after* its parallel step. This is yStep.

The completed head of a stage is Y K i U, waiting for its last operand R. Take

    K = λf x u v. f A(x) B(x) (f C(x) u V(x) v).

The four fields can have arbitrary other free names from the surrounding context. Locally they can depend only on x. In the checked input liftX inserts the other three binders around each such term. The proof of postBody_apply calculates the four successive substitutions, eliminating those insertions without capturing a variable. In particular for every raw R the exact result of one head block on Y K i U R is

    Y K A(i) B(i) ((Y K C(i) U V(i)) R).

This proves the Loops property of all these heads at once. The leading head and the newly pushed head both have the required form with exactly the same K. A full stage is inert, meaning no reduct is an abstraction. Every weak-head trace either stops before using the last argument or continues with the next full stage by a shorter trace. Thus the new cell always has an inert operator. These are finish, Loops.full and Loops.inert.

An arbitrary parallel step on K retains this template. Peel its four lambda constructors. All the applications with operator built on f have variable head and cannot contract. The two local variables u and v stay where they were. On a field, unlift and sliceK reflect a parallel step on the inserted term to one on the original field. First project the underlying ordinary step through the renaming. Then substitute a left inverse of the renaming to recover the same flag, which is justified by Pulse.subst. This proves Core.step including contractions under all the binders.

## 3. A bound on the last argument

Call a term tall by n if it has n successive application nodes on its right edge with inert operators. This persists through every ordinary reduction by projecting to both children. Small(i,R) says that after **every** tight schedule of length h starting at R the result is not tall by i+h+1. A single tight step advances this bound by its fee, zero or one, simply by prepending the step to every further test. Adding an inert cell increases the bound by one.

For the other recursion use the literal template

    J = λg x. L(g,x) (g Q(g,x))

where L is inert at **all** substitutions for g,x. Arbitrary names of the surrounding context are still in scope. This condition excludes a present abstraction at L. It persists under internal parallel steps since substitution preserves ordinary reduction and inertness passes forward. No contraction can take place at the top application in this body. The second application is headed by g. Thus Good.next preserves the template.

At Y J i a strict round leaves the initial Y closed. In a paid round finish the opening as in §2 and the following two supplies. The resulting term is one inert cell with a new Y J′ i′ at its end. At an existing inert cell act on the two children independently. This gives Tape.one. Iterate with the ordinary continuations from §1. After h paid steps starting at Y J i we obtain a continuation to a chain of exactly h inert cells ending in Y J′ i′. The final Y J′ reaches an abstraction, so this is not tall by h+1. Persistence of tall excludes that height already at the actual endpoint. This proves Good.small at bound zero. The statement includes arbitrary work in all index expressions.

Require Core(i,K) to mean precisely the template in §2 together with Small(i,V(x)) for **every** filling of x. The unlift result and substitution of each raw x transport that last condition across one parallel step with the same fee. In particular it holds when the new head supplies the current index.

A Face(i,j) is a stage with Core(i,K) and Small(j,R). After a round of fee c it has a continuation to a Face(i+c,j+2c). One unit comes from the arbitrary parallel step on the old last argument and one from a new inert cell in the paid case. The latter is justified by Loops, even when the new stage holding U is itself complicated. Therefore after r ordinary parallel rounds a Face(i,j) has a continuation whose last operand is not tall by j+2r+1. This is the ceiling used below. It asserts the existence of a suitable continuation, with no exact height claim at the original endpoint.

## 4. Following a single payload

For a predicate L on bodies, Follow records just the path to one L. It has two kinds of node, a stage and a cell of a tail. Its numerical indices are i for the bound on unmarked data, and j for the available number of nodes on the path. At j=0 there are no cases. At j+1 use these alternatives.

* At a stage Y K x U R always require Core(i,K). Either L(U) and Small(i,R) hold or the path continues at R as a cell with allowance j.
* At a cell A B require A inert. Either follow A as a stage with allowance j and require Small(i,B), or continue on B as a cell with allowance j.

These are here, deep, left and right. Induction gives a Face(i,i+j) at every stage with allowance j, and Small(i+j) at each cell with that allowance. In particular at fixed i,j this family of stages has the **uniform** ceiling i+j+2r+1 for r further ordinary rounds. Its Growth property follows from the literal heads of §2. Neither depends on a chosen path from the given predecessor.

Suppose a single parallel step on any L payload produces one with property L′. Then any step of fee c on Follow has a continuation to Follow for L′ with bounds

    i′ = i+c,        j′ = j + (j+1)c.

For a free step there is no change to the path. For a paid step starting at here, finish at the two new stages of §2. Enter their intervening tail on the right, go left into the new stage and use here. Its own unmarked tail is V at the supplied index, precisely where Core gives the required bound. At deep, first apply the induction to the tail using the parallel step on it. Insert the fresh cell in front of that result, going right at the new cell. At a preexisting cell act by induction on its indicated child and use inertness and the unmarked bound on the other child where required. These are all four clauses of Follow.step.

The [plan](front-plan.md) initially suggested adding only two to j for a paid step. That gives insufficient room in the deep clause because the **same parallel round** also advances the selected child. RawTrace records this failed arithmetic. The corrected bound doubles j and adds one for a paid step. Thus one may start at one and use the p-fold iterate of j ↦ 2j+1. This loose bound suffices.

At a prefix with word s use Track for L. This says the wrapped term is a x, with x closed, reached at **exactly that word** from X(F,u) for some u =β t. Project under a and undo its weakening as in §2. This gives Track for the extended word. The transport in §1 and the path bound now give followTrack by induction on actual steps. At the end enlarge the two bounds to p and the p-fold iterate just described. Replace Track by Label F p, since its literal endpoint gives a tight comparison with a reflexive right arm. This is gather.

## 5. Initialization and assembly

Open only the two auxiliary applications below the recursive binders in [Stages](../../formal/FrontierResearch/Stages.lean). In the F head, openA and shrinkA give the K of §2 with fields

    x,      a (E x),      s x,      g (s x).

This calculation is for arbitrary g. In particular a full stage with the original fixF head at any g has an inert reduct by §2 and hence was itself inert by confluence. In the G head use pathB under the binder. Its L at g,x is exactly such a stage with index s x, payload a (E (d x)) and last argument g (s x). Its Q is x. The explicit two substitutions in formB prove stability at all g,x. We therefore have a Good J with G reducing to Y J. Advance G both inside F and in the last argument. Good.small now supplies Small(0) for both the outer tail and the fourth K field at every index. The old payload is still literal. This initializes Follow with i=0, j=1 and empty word, as checked by initial.

For fixed p and j take Contain(F,p,d,j) to be Follow with L = Label F p t and gate targeted at t. Here d selects stage or cell. Induct on j to obtain Pattern simultaneously for both choices of d. At zero use the empty relation. At a stage use Pattern.front with the direct payload and the tail alternatives and the uniform growth and ceiling from §§2–4. A cell uses Pattern.cell for its left and right alternatives. This is pathPattern. Take R to be the **stage** relation with j equal to the chosen iterate from one. The initialization and gather give Complete for this same R, for every allowed u, word and endpoint. This proves exteriorAll.

For the passage from this result to finite support at arbitrary predecessors see Barrier.cutoff, Pattern.finite and Barrier.bottom in [Positive](Positive.md). The bound is used after a continuation here as well. If a predecessor ever reaches a stage under consideration, fix that path of r parallel rounds. A sufficiently long head path from that stage pushes more permanent cells than the uniform ceiling for r rounds. Lift it back to the predecessor with the r rounds preserved. Any further hit would give an r-round advance of a new stage all of whose reducts retain those cells, contradicting the ceiling. Only finitely many earlier weak-head stops remain. At each the two slots have fixed sources. Cell descent needs only the first permanent application, and at the label the smaller paid budget applies. This explains why the path bound in §4 is uniform in the term reached, while no computable bound on the original predecessor's stopping time is claimed.
