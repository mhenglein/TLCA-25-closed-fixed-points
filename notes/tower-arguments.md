# A sharp width bound in terms of supply rank

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827859506) · [Calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827836101) · [Persistent slots](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828096746) · [Active calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828203579) · [Review and checks](../reviews/tower-arguments.md)

One fixed closed input has a single run with **65,536 pairwise inequivalent closed operands** delivered by 65,536 rank-one pops to one rank-six recipient. These deliveries are by result. The same example continues through arbitrarily large rank. The number of different arguments at these recipients grows as a tower of twos with height equal to the rank up to an additive constant. The statement holds for a variant with the first test bigger still. A third version delivers **by both edges** with distinct histories after opening just one earlier allocation.

Let h(0)=1 and h(i+1)=2^h(i). For any fixed finite initial term there is a constant C such that at every pop Z of rank R the total number of its direct suppliers is ≤ h(R+C). In the first example we have unbounded R with at least h(max(0,R−7)) distinct operands. In the larger version use R−6. All selected pops have the same binding as operator source. They are incomparable even when both edge types are followed. There is no change of context from one test to the next.

This rules out using rank as a bound for the [return argument](captured-arguments.md#2-projection-and-an-independent-reconstruction-of-the-return-argument) without more restrictions. **It does not settle the dependence on recursive depth.** The example can run at level zero of an operator with just one fixed class. We also prove a bound of the same scale on actual live **syntax** forced on hypothetical finite examples above one, using [the injection test](primitive-arguments.md). This second result concerns persistent slots in reducts. They need not be executed in the ambient run.

## 1. One exponential per round

Use finite untyped λ-terms and pure β. Equality of classes is never inferred from equality of executions. One parallel round ⇒ can contract any selection of redexes present at the start, contracting inner ones first. Leave new redexes until later. A round may be idle. Write I=λx.x, K=λx y.x, Ω=(λx.x x)(λx.x x). In the notation below all binders are chosen fresh for inserted terms.

    u(f) = λx.f(f x)               d = λf.u(f)
    Tⱼ = uʲ(d)                     0 ≤ j.

Write cⁿ(y) for n iterations of an open unary template c on y. A useful exact rule is

    uʲ(λz.c(z)) x  ⇒  c^(2^j)(y)                 whenever x ⇒ y.          (1)

For j=0 contract just the root and the chosen redexes of x. In the induction step apply (1) first to the inner application with a free variable as operand, then to the outer one **using that reduction as its operand premise**. Both heads really are abstractions before this round. Abstract the variable, then contract on x with the given premise. This is one parallel inference, not sequential evaluation of two copies. It even works when c erases or duplicates its argument. In particular

    Tⱼ d ⇒ T_(2^j)                Tⱼ B ⇒ u^(2^j)(B).

Consider a loop of the following shape, with L the displayed abstraction on s and g. Use l for a template containing the two indicated arguments, with the recursive argument occurring once.

    L = λs g.l(g, s s (g d d))
    Loop(j) = L L (Tⱼ d d).

In round one contract L L, and Tⱼ d inside the argument by (1). In round two contract the new g application, and the new T_(2^j) d by (1). Leave alone the freshly formed L L under g. With j′=2^(2^j) this gives

    Loop(j) ⇒² l(Tⱼ′, Loop(j′)).                                    (2)

Starting at 1, after k+1 pairs the last test has parameter j′=h(2k+2). Starting at 0 gives h(2k+1) instead.

A word is represented by the closed normal form built from I by prefixing bits

    [0,x] = λs.s I x              [1,x] = λs.s K x.

By confluence these forms distinguish the lists, including the empty list. The most recent bit comes first.

## 2. A sequence of calls at one frame

Use the following literal terms.

    E = λq.q (λa t.(λv.t) (Ω a))
    B = λf x k.f [0,x] (f [1,x] k)
    A(e) = λx k.e (λb.b x k)
    l(g,r) = (λe.(g B A(e) I I) r) E.

Use (2) on **just the next r** inside the earlier wrappers. In particular keep every e binder and its entire argument E. For any selected test put j equal to its parameter after the pair of rounds. Write B=λf.c(f). Two rounds by (1) turn the test g B A(e) I I with g=Tⱼ into H_N I I where

    N=2^(2^j),         H₀=A(e),        Hᵢ₊₁=λx k.Hᵢ [0,x] (Hᵢ [1,x] k).

These are templates with e free. The following are **two more rounds**.

    Hᵢ x ⇒ Kᵢ(x)       Kᵢ(x) z ⇒ Cᵢ(x,z′) if z ⇒ z′
    K₀(x) = λk.e (λb.b x k)
    Kᵢ₊₁(x) = λk.Kᵢ([0,x]) (Kᵢ([1,x]) k)
    C₀(x,z) = e (λb.b x z)
    Cᵢ₊₁(x,z) = Cᵢ([0,x], Cᵢ([1,x],z)).

For the first statement apply the induction to both applications of Hᵢ under the binders, then the root rule. Do not contract an application to k created by this. For the second statement the inner Kᵢ calculation supplies the operand premise for the outer one, as in (1). The root rule supplies the final z′. Do this under the e binder with initial x=z=I.

Thus within 2k+6 rounds from Loop(1) we have older, uncontracted tests around

    (λe.C_N(I,I) r) E,             N=h(2k+4).                             (3)

C_N has exactly 2^N=h(2k+5) calls to e, ordered by the successive bit choices, each word of length N once. From Loop(0) the number is h(2k+4). Substituting E reduces every such list to the final I. Each application consumes a pair and uses its second projection, erasing the suspended Ω application. Every older test also reduces to I, by doing the four rounds in its body and this same calculation. These are the syntax facts checked by [Active.singleProgram, continued and the supporting lemmas](../experiments/captured-arguments/forest_lean.py) for the start at 1. We next give the run argument.

### What one projection can delete

Use the [call-by-name machine and graph](captured-arguments.md#1-statement-in-the-undecorated-calculation). Dispatching an application pushes a saved operand, a binder pops it, a variable looks up a saved closure. A pop sends a result edge to the pop of the frame then immediately below it, if consumed. It also sends an insertion edge at each lookup to the pop of the top frame at that lookup, if consumed. Rank is the maximum number of edges in a path to the pop. A pop has rank zero exactly at an adjacent push and pop. Otherwise the last pop returning to the level of its frame, or a lookup there, supplies it.

Here is the precision needed for **one selective parallel round**. Mark the selected redexes statically. Execute the corresponding initial contractions inside out. A single initial contraction deletes, every time this syntax is executed, the adjacent push and pop and all uses of its binding. All other visits match in order with the same heights. This follows by replacing those lookups by entry to the operand closure. Each retained pop keeps its paired push, all its lookups and the same outgoing edges. A deleted adjacent peak consumes its frame immediately, before any body visit. No such frame can remain below a retained event. Every frame pending at a retained dispatch has a corresponding frame at that dispatch in the other run. These are facts about **retained** events in either direction. The [five-step counterexample](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly) still excludes identifying an incoming edge from a matched endpoint.

Each as yet uncontracted marked application still has its original operator binder. The steps already done are strictly below it or disjoint. The remaining marked roots have never been copied, erased, or made by those steps. In the dynamic correspondence, a visit to such an application is precisely a visit to that marked root in the original. Carry the mark as a constant on this node when simulating each earlier step. On that visit its binder follows immediately **already in the original**. This proves that even for nested static selections only original rank-zero pops disappear. Two of these cannot lie on one directed path. Consequently a retained pop of rank r after the round has rank at most r+1 before. No multiplication by the number of static contractions is needed.

Closure readings also transfer. Inline the finite environment at a retained push. Its operand reduces to the corresponding inlined operand after the single contraction. Substitute in the saved syntax and, inductively, in the earlier bindings that it uses. If opening one retained binding, stop the inlining on both sides there with the same fresh name. The eliminated binding cannot be this stop. This gives the open version as well.

### The one recipient and its rank

The older tests place no extra frame under the selected one. To check this, take an older test with E substituted. It reduces to I. Run it on a fresh argument y. The head must reach y with **no** operands, by head factorization and confluence with y. Thus with the next closed tail substituted, entry to that tail has empty stack. Earlier closures are never used from within that closed tail. Even if implemented by passing a larger environment, the unused entries create no insertion edges. The same reasoning takes the program to the next test after any selected finite prefix. In the run before projection the instantiated g can be an expression still awaiting developments, but at each fixed finite stage it reduces to the indicated Tⱼ. Alternatively match all these finite test prefixes by the projections above. The uncontracted e binders in their order distinguish the stages. These are prefixes of a single deterministic run.

Read (3) while keeping its right operand r unforced. The e allocation has rank zero. Push r at height zero. Write Z for its eventual consumer, the binder of the final I. Every call in the displayed list starts with just this frame. Indeed each e lookup under the pair push enters E and the following events occur.

* The q pop has rank 1. Its result edge reaches Z. Its sole lookup, with the selector frame on top, supplies the pair binder b, of rank 2.
* The b pop supplies Z by result. Inside the pair, its second then its first field are pushed. Its only lookup supplies a of rank 3. The a pop supplies t of rank 4 by result. The a binding has no lookup.
* The t pop supplies Z by result. The inner v pop has rank 0, also supplies Z by result and has no use. The t lookup at Z's frame gives its insertion edge there and enters the rest of the list, with just that frame.

This proves the induction on the remaining list, ending with Z at rank 5 **in (3)**. There is no incoming supply from previous tests at this spelling. In the original, unexpanded run the iterator can add other suppliers. For example the direct check at start 0 gives rank 6 for that original Z. All q cones agree in order and incidence, including which of the visits share a recipient. They are incomparable. Their actual closed arguments give different first projections. Apply each pair to K and obtain its normal word. The ignored v pops also deliver to Z pairwise inequivalent closed arguments, now zeros of the form Ω word. Cancellation here uses the fact that Ω has only its unchanged self-step and cannot consume an argument.

Return along the 2k+6 projections. Thus **in the original run** the corresponding Z has

    R ≤ 2k+11,          distinct q operands ≥ h(2k+5)                   (4)

for Loop(1), and use h(2k+4) for Loop(0). All these q pops still have the same e binding as source. The selected e redex, E, and the e-headed calls are left intact throughout. More explicitly, carry their syntax labels through (2) and the later copies of A(e). Each e-headed call originates at its literal occurrence in A(e) and its lookup uses the enclosing retained e allocation. Before any projection that call pushes its pair, looks up e immediately and enters the literal E, giving rank exactly one. No steps inside a pair are needed to keep this property.

There is no need to assume that a continuation generated by a Church iterator cannot put an extra frame below q. At each matching visit all pre-existing pending frames correspond, by the adjacent-peak argument. Thus in the original too there is just Z below q. All specified outgoing edges and their lookups lift, even if other suppliers arrive at Z. Differences between the operand classes also lift by the closure property. This use of a specified **retained sender** is important.

For a version using both kinds of edge put E=I and A(e)=λx k.e k, leaving the rest alone. In (3) the list now consists of right-nested e applications ending at I. Each I call from e supplies Z by result and by its unique lookup. These calls still have rank one and Z has rank 2 at this spelling. Opening just the e allocation in their operands gives all the distinct normal forms eʲ I for 0≤j<2^N up to forward reduction. On closing that one name by Ω instead, the powers are still pairwise different by cancellation, with all positive powers zeros. The true, unedited operands here are all equal to I. In fact every direct insertion supplier of any one Z must have operand convertible to the binder of Z. Start at the corresponding lookup and remove Z's frame and those below it. This weak head prefix exposes that binder.

### Comparing to the general upper bound

For a fixed initial size s put S₀=s and Sᵢ₊₁=2^(Sᵢ). Count one per syntax node. Every one-round target has size at most 2^s. At a contracted root the substituted size is at most the product of the developed body and argument sizes. The application and binder cases follow by addition. As in [the interval estimate](captured-arguments.md#an-upper-bound-for-a-fixed-initial-term), using **all** original redexes removes exactly the rank-zero pops, so every positive rank decreases by one. After R rounds the interval for the specified Z is adjacent. The inside-out schedules used at most 2 S_(R−1) single steps when R≥1. A single step costs a factor at most four in interval length by the local projection, giving

    number of direct suppliers ≤ 2 · 4^(2 S_(R−1)).

Count result suppliers at their pops and insertion suppliers at their lookups inside the interval. Rank zero has no supplier. Taking a fixed c with s≤h(c), the display is ≤ h(R+c+3), for example by 4x+1 ≤ 2^(2^(2^x)) for positive x. This establishes the asserted general bound and shows the selected ranks in (4) are unbounded.

These facts concern a finite closed program which can run as the body of the constant operator λz.Loop(1). This operator has exactly one fixed class. Its input is ignored. No selected call here comes from an unbounded recursive level of that operator.

## 3. Actual positions under arbitrary future reduction

There is a related result at nearly the maximum speed of growth of **syntax**. Put

    fork(x,y) = Ω x y
    B = λf x.fork(f [0,x], f [1,x])
    A = λw.P(w)
    l(g,r) = fork(g B A I, r).

Use any term P(w) with w the only possible free variable. Write Grow(P)=Loop(1) for this choice. The same two ticks (2), the two rounds (1) and just **one** final round at all old x redexes now produce a full binary tree under fork. Its leaves are precisely the literal P(word), including all binders, even for terms that do not normalize. For the last round use induction as for Kᵢ in §2. Here the fork takes the two child results as they are. For k+1 pairs followed by those three rounds we have total cost 2k+5 and leaf count h(2k+5). Taking k=⌊n/2⌋ gives cost at most n+5 and count at least h(n+4).

Each fork can only reduce in its children or take the Ω self-step. The tree is inside a finite nest of such forks. Thus **every further reduct** retains the tree with an actual reduct of the prescribed expression at each corresponding word. Replacing any one leaf alone by a fresh variable makes it needed. The [Lean calculation](../experiments/captured-arguments/forest_lean.py) checks this syntax for arbitrary P and k, including persistence of the tree, the n+5 budget and distinctness of normal words. The last liveness assertion follows from the same fork property.

### One family of solutions with inequivalent arguments

Take F such that Fʲ z needs z at every j≥0. This holds if F has two fixed classes. Use [the literal driver](primitive-arguments.md#3-the-driver-and-its-marked-paths) R(T) with raw tag T, and set

    P(w) = Ω w (R(Ω w)).

The R occurrences are fixed **before** any count assumption. Furthermore, in every reduct of R(Ω w) there is a live actual descendant of its designated Ω w, as can be seen directly. In R(v) with v free, every pending call contains v. Loss of v would lose every pending, so cutting at the largest generation on this path gives a representative of Fʲ z without z. This is impossible. Substitute the closed zero Ω word, carry exactly those descendants by zero projection and use [individual liveness](primitive-arguments.md#2-zero-projection-and-two-streams). Since the word is normal, these descendants are literal Ω word. No assertion that a delayed call survives **as a whole** inside itself is needed.

If F has finite fixed count, all of the R(Ω word) lie in the **same** fixed class. Indeed λt.R(t) has finite image, hence constant image by the [finite-image argument](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear). In the tree the P values themselves are pairwise inequivalent by cancellation of the Ω prefix and comparison of the first fields. So are the arguments Ω word. Nevertheless the recursive solutions in their second fields are β-equal. This separates genuine argument differences from separation of solutions.

### Where this is compulsory

Assume now successful search in [the injection test](primitive-arguments.md#1-statement), automatic for finite fixed count above one. Let H be any closed observer with H(Fʲ z) needing z for every j, X a closed member of every power image, a free variable or a closed zero. There are constants p≥1 and b independent of H,X,m,n such that for m≥p and n≥0

    every reduct of Δ^(b+n)(H(Fᵐ X))

has at least ⌊m/p⌋ disjoint live trees as above, each with at least h(n+4) leaves. Here Δ performs one complete development. Locations need not agree in different reducts. A tree is a subterm in a live slot and the leaves have the stated forward-reduct meanings.

Indeed first reach the disjoint live universal programs of that test at bounded cost. In each print Grow(P) once inside the program's protected Ω slot by a fixed path. Grow(P) is itself a closed zero by (2) and confluence. Run the n+5 calculation in all of them. The enclosing positions are live and cannot use an outer binder of the printed zero. Zero projection keeps at least one individually live copy for each starting slot in every subsequent reduct. Its descendants still have the whole protected tree. The triangle for parallel reduction places the complete development at the claimed cost in this cone. In particular the proof handles arbitrary interleaving of the further reductions with work outside the slots. If Y joins H(Fᵐ X) with cost c on the Y side, the same conclusion holds at Δ^(c+b+n)Y by the parallel rectangle. The cost c on an arbitrary earlier spelling need not be bounded uniformly.

For fixed F, if even one of the required observations cannot support that growth with these origins and rates, the failure case of the injection test gives an explicit embedding of all closed β-classes into the fixed classes of F. Conversely the active result of §2 gives no reason the trees must run at the ambient calculation's actual return. A position surrounded by Ω is an example of exactly that obstruction. [Problem 25](../research/problem.md) is open.
