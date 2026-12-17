# Two addresses suffice, and a test on closed proofs

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817485160) · [Free head](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817529397) · [Closed cut](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817643703) · [Whole field](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817697593) · [Review](../reviews/spine-addresses.md)

A stored field may be presented using **any** open expression for its spine index with even two distinct numerical instances. Every display at a numeral instance can be transferred to an actual output or the old input with a loss of at most six choices after the first. This removes the parameterization problem of [Normal inputs §5](normal-inputs.md#5-normal-programs-and-the-parameter-problem) on that implementation. It allows the expression and its operands to have no normal form.

For actual **closed** proofs we give a different argument (§4). It allows any number of stages and works even without an open presentation. The limitation is where the supplied comparison has already activated a print. We do not know how to handle all such activations. [TLCA 25](../research/problem.md) remains open.

## 1. Notation and statement

Use the [same fields, wrappers and terminal P = Q D](normal-inputs.md#2-three-choices-suffice-at-the-terminal). In particular P has just the initial redex, D is normal with an internal copy of Q, and

    Q = λe.e I e,       D = λi r a.i f f g a t₀ (a (i Q r)) (i g f g a t₀).

A display reduces through finished fields, choosing one wrapper per field, and ends by reduction to P. All reductions are pure β. Put

    s(t) = λh.t h I,       Nⱼ = λh.h I … I       (j+1 arguments),
    V(t) = t I C f g t I.

Use the same form with possibly different C for U. The controllers C and installed generators f,g are closed normal. This is the [implementation](normal-inputs.md#5-normal-programs-and-the-parameter-problem) allowing any program behind its guard.

Suppose A is an open term with closing substitutions yielding two different Nⱼ up to β. Take an arbitrary open equality with x fresh

    W =β λa.H(A,x,G(A)),

using the notation of [Earlier releases §2](earlier-releases.md#2-the-list). For **any** closing substitution giving A =β Nⱼ and x the closed input X, suppose the resulting W has a display with a first choice followed by h more choices. Then X or an installed raw print at some l ≥ j has a display of depth at most h+6.

**Why there is a free head.** A either has a free head or weak-head reduces to an abstraction. Otherwise no substitution can yield a numeral, since the infinite weak head run would never consult a parameter. In the latter case run the body with its argument free. It cannot expose another abstraction. It cannot run forever by the same argument. If the head is that argument then its arity already fixes j. Thus A I reduces to a free parameter with some operands. So does sˡ(A) I for every l. It need not normalize. For example a free parameter could receive a diverging argument discarded on closing.

## 2. Removing boxes once

Recall the [projection](normal-inputs.md#1-a-projection-for-any-literal-target). A box □ is an inert unary constructor. Work freely inside it by internal β. The crossing rule is

    (□ⁱ(λx.a)) b  ↝  □(a[x := □b])           (i ≥ 1).

Erasure drops the boxes. A thinning discards an arbitrary subset of boxes and makes no other changes.

**Terminal lemma.** Start with any boxing of P. Take internal steps, then thin once, then suppose there is an internal normal form. Its erasure has a display of depth at most **six**.

Count supplies of the second argument to the r binder of D along the old route only. The [three-choice analysis](normal-inputs.md#2-three-choices-suffice-at-the-terminal) gives the possible states. A Q with a decorated D as argument can give D I D, then a pending r binder with the second D still as argument. Before that binder fires, the distinguished slot can advance only along I Q r, Q r, r I r. Exterior work never changes this closed calculation after supplying r, or affects the r variable before supply. More precisely keep the whole local application a to the distinguished slot marked, also under a pending binder. Exterior reductions preserve it and carry it into a finished field. The old occurrence is unique in a finished continuation. One can follow a surviving copy backwards if a path is unfinished.

Before thinning there can be at most two supplies. If there are three, then the initial Q and the internal Q both let D take I and the second D. At the second supply the active Q comes from inside D, so the third supply proves that its second occurrence of e passes a D without a new root block. It also proves that the I from the internal Q passes on the next internal Q. Neither the recurring r nor the i at this slot can be blocked. From then on the call repeats with all these edges clear. This reasoning is unchanged if Q r is fired under the waiting binder before r receives D. Any intermediate on this recurring computation still allows arbitrarily many whole old fields. Deleting boxes cannot block those steps. Each further field retains a binder and its old wrapper through internal normalization, so the assumed finite normal form is impossible.

At the cut allow one field for completing a possibly partial call. If no supply can be completed internally, erasure finishes the pending field and, in the case with a pre-fired Q r, at most one more. Otherwise after that supply the internal Q taken from the operator and the D taken from the argument may have **different** decorations because thinning distinguished the copies. They still give a decorated Q D, possibly past the first step if Q r had already fired. In that case r I r receives identical copies of the supplied D, with any outer boxes represented on the e occurrences of Q. An I on the operator can only pass Q or block the application. Thus the original three-choice bound applies after this one field. The total is at most 2+1+3. This proof also works at the end of a displayed prefix whose wrappers persist, adding six to its length.

**Sharpness for this lemma.** Use the negative list and decorated D′ of [Normal inputs §3](normal-inputs.md#3-three-are-necessary), with variable z denoting a box. Its internal Q′ has a box on the second e. Initially normalize Q D′ to two blocked fields around

    (□D′) I (□□D′).

Delete the three indicated boxes, and in the left D′ only erase the box on the second e. The next field now has old Q D′ and we can repeat the initial two fields. The normal form erases to five fields on D I D, with minimum six exactly as in the cited proof. This sharpness statement concerns arbitrary thinning. We do not require that this deletion pattern be forced by a printer.

## 3. How to expose the prefix

Use the [projection through a common reduct](normal-inputs.md#keeping-an-arbitrary-common-reduct) as in [§4 there](normal-inputs.md#4-a-whole-generic-field). Box the closing substitutions at their roots and at every application operator inside them. Project the specialized display over the given open equality. Finish the open forest. This only requires finite exterior front and terminal blocks, carrying the open indices unevaluated. For the open prints expose **just the free head** of the guard. This is possible even after internal reductions in the original print by confluence. Specifically join that print to the reduct

    H C f g t I,       where H is the free head applied to its operands

and t is the address at this occurrence. Reducts of this spine retain the free head, the five operands separately and the normal C,f,g,I. The address t may reduce. Closed instantiation of H still normalizes to I, and the address to its prescribed numeral. All these extra open reductions can be included by the completion lemma.

We now have a boxed instance of the finished forest and a path of **crossings only** to the same term reached by internal steps from the decorated display. A simultaneous crossing may be performed inside first. Crossings can affect only indices and payloads in this finished forest. On erasure the first selected wrapper of the display still coincides with an actual wrapper there by its free local name. In particular an address obtained from A cannot contain that name. For old X the substitution is internally normal so the [earlier argument](normal-inputs.md#4-a-whole-generic-field) suffices. Consider a selected print instead.

**Thinning the print.** After boxed substitution the free head has a box at its root. At some time in the crossing path the application to C has to fire. Otherwise the erased term still has at least five trailing applications. A positive remaining display has an outer binder which persists. At remaining depth zero the erased term is a reduct of Q D, which has at most two trailing applications before its first binder.

Immediately before that crossing the operator is a boxed abstraction whose erasure normalizes to I. Its argument erases to C. Keep one box at the operator root and none inside the operator or the argument. This part now has internal normal form (□I) C. Perform the crossing. By the projection lemma the resulting thinning is internally normalizable with a root box, and its normal form erases to a reduct of I C.

Carry this thinning forward through all crossings inside the prefix. If a crossing has retained an operator box, do it with the retained boxes. Otherwise perform the ordinary β-step. In both cases the result is a thinning of the new expression by compatibility with substitution, and the outer box of the prefix is unaffected. The [stdin test](../experiments/spine-addresses/trace.py) checks this simulation including nested crossings. Internal normalization is preserved and the erasure of its result advances by reduction.

Whenever the next original operand is to be consumed, erase all its boxes at that point. Its erasure has a normal form since it is a reduct of the corresponding closed operand. The prefix still has its root box, so the application normalizes internally by normalizing the two sides separately. Perform the indicated crossing and continue as before. Any suffix never consumed can likewise have its boxes dropped and its operands normalized separately, since the operator spine stays blocked. At the end we have a thinning of the actual matched payload with an internal normal form erasing to a reduct of

    I C f g Nₗ I

for the relevant l. The installed print itself reaches this expression. On the other side this is a thinning after internal reductions of a boxed display of depth h. Apply §2 to conclude. A thinning after duplication cannot in general be imposed uniformly on the earlier copies. That is why we used the two parts of the terminal calculation.

## 4. What can be done on a closed proof?

Return to a concrete closed spelling W. A **pending spine** here means an application with a literal binder at the head and normal head and operands. No restriction is put on its result. In particular the leading identity tests and the untouched arguments of V(Nⱼ) or U(Nⱼ) have this form.

If W reduces to such a spine and admits a positive-depth display, the spine itself has a display at cost at most three extra choices. By [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) take the stop on the head path giving the required number of arguments and the head binder, with components individually reducing to the prescribed ones. The competing first field requires the binder at the root so goes through this stop up to postponement of internal steps. Now normalize all those components at once by [Normal inputs](normal-inputs.md). For depth zero first open P once and take its old slot.

### A closed forest with some activated slots

Suppose W reduces to a specified finished field with its indices normal, and has a display of depth d ≥ 1. Distinguish any of the slots whose specified payloads are pending spines. Leave the other slots unrestricted. Then one can obtain a display of depth at most

    max(d,2)+2

from at least one of the following.

1. A fresh raw print.
2. A specified pending spine.
3. An early operand of an unrestricted slot. This operand is given by the cuts below and reduces to the specified payload.

Permit enclosing names free. Here and in §1 a fresh print may have the iterated successor argument in place of its normal numeral. For the pending spine applications to a raw print, the direction needed is that the print reduces to that spelling.

**Head steps away from the terminal.** If d = 1, extend through one more old slot at P, making depth two. Expose the first binder of W. By head factorization the current display still exists at the same depth. In its body, with just a free, suppose a subterm M not beneath any further binder has no abstraction reduct. Taking its first weak head step preserves the display and depth.

To see this, mark M and follow a reduction to the nested finished display ending at P. M can never supply an outside binder. No substitution enters a surviving copy. For each copy still having the residual of the chosen head step, this step remains the first head step there. Indeed until it is taken, the path down the operator spine to it is unchanged by other internal steps. Move it first by the ordinary residual squares. On the displayed side only those surviving copies need to fire. None can be inside P since the only redex there is the entire P. Nor can the residual be P itself, since then its copy of M would have to be P, which has an abstraction reduct, or contain P along left operator edges. This terminal is a **right** operand of its wrapper. Steps outside the terminal retain the selected wrappers and the same terminal upon exterior completion, with work inside marked payloads left alone.

There is a second permitted operation. At a whole a Y under that first binder, take a weak head step of Y. Mark a Y, which has no abstraction reduct. The same proof applies, since a surviving displayed P struck by this step would have immediate parent a P. At depth at least two the parent uses a different, inner binder. Use this argument for each step in a finite head prefix.

**Making the cuts.** In the supplied reduction take these stops, retaining the residual component reductions to the specified target.

* At a stage take the head stop at six arguments, with operator and arguments reducing separately to the indicated components. Expose the wrapper argument to its rigid head a. Leave the payload at this stop for an unrestricted slot. In a distinguished slot run its payload to the stop for the specified pending spine.
* At a nonempty tail stop at its outer application with operator reducing to the indicated child stage and operand to the remaining tail. Existence of the cut follows by factoring to the given outer application without contracting its root in the remaining path. Continue on both. At a terminal take the four-argument stop.

These are finite operations since recursion is on the given forest. Every subterm receiving the first kind of head step reduces to a stage, a wrapper or a tail, none admitting an abstraction reduct. The second kind occurs at the protected a Y. All these steps preserve the chosen depth. Now normalize the finitely many disjoint components going to the generator heads, their normal prefix arguments and indices and the separate pieces of the pending spines. This leaves exactly the target forest with the indicated early operands at the unrestricted slots. It has a display with at most max(d,2)+3 choices. By [reading the first field](delayed-register.md#3-shortest-depth), the first choice is necessarily one of the listed alternatives. Subtract one to prove the bound. There is no multiplication by the number of stages or by the length of their programs.

**Example of the price cutoff.** If the supplied join goes from the original literal field in r parallel rounds, extend to the r [cofinal waves](proof-order.md#1-the-two-index-schemes), normalizing the numeral at each print's installation and then using full developments in those old payloads. The closed spelling reaches that finished forest by the join. A new slot at j has at most r−j−1 internal rounds if present. After normalizing Nⱼ the front starts with Nⱼ I followed by C f g Nⱼ I. It takes one round to apply Nⱼ and j+1 to remove its j+1 identity operands. Up to and including that point the entire term is a pending spine. All such slots are therefore covered, regardless of the original spelling. The same holds for the back. Slots beyond this test can always be left unrestricted. This example concerns the price from the literal field, not from a prior reduct.

## 5. The next obstruction

The closed argument rules out hiding an unbounded loss in the preparation of a still pending normal spine. The bound for two addresses also rules it out in an arbitrary open stage with that freedom, including presentations not known to have normal forms at free indices. Neither gives such a bound on an **ancestor of an activated slot**. For instance P itself reaches every literal Bⁱ[P], even when that power has minimum i. Thus plugging an unrestricted target in place of its early operand can lose arbitrarily much.

In a repeated proof the early operands may change at every level. Does some shortest display with a large initial margin have to pass through a pending spine or a slot with a uniform open presentation before it can depart from the chosen continuations? A positive result would have to address repeated use of one already activated slot as well as the creation of new ones. The calculations here do not assert that every negative test can safely be installed.
