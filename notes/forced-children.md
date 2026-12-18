# How many immediate children must already be present?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850521598) · [Checks](../reviews/forced-children.md)

Consider the ordinary **single list** with one front and one back program and all outputs representing a fixed default. For finite count, for every positive integer r there must be a **single printed input** whose every sufficiently deep presentation has at least r n − O(1) immediate children at some node at depth n. These children are all at index one in that field, regardless of where the indicated node is in the earlier fields.

The first proof uses only the forward reductions of the raw prints to padded fixed inputs. There is no charge for time taken by a printer and no test of a free controller. The second proof on the one-controller program combines the obstruction with [the closed test](neutral-address.md), and allows arbitrary further reductions of the permitted inputs. Both proofs include nonnormal terms. The original [problem](../research/problem.md) is open.

## 1. Fields and width

Use the [exact single-list syntax](nested-cuts.md#1-the-list-and-the-new-terminal) in pure untyped λβ. Write p=f and q=g for the installed normal generators. With a fresh local a, write

    Gₐ(t) = q p q a t
    Hₐ(t,x,v) = p p q a t (a x) v
    B[x] = λa.Hₐ(t₀,x,Gₐ(t₀)),               F = λx.B[x].

Here t₀ = λh.h I, I = λx.x and t₁ = λh.h I I, using normalized successive spine numerals. At index j the six-step front adds the front print at that index, moving the old wrapper a x into a new first child at j+1. The four-step back expands G at j by appending a last child at j+1 containing the back print. A finished field has literal generators and normalized indices and a finite ordered tree of such stages. Each tail is empty G or a child stage applied to a tail. A slot means one wrapper, its payload x the argument of a. The **width** of this field is the number of children of its root stage. We do not count the root itself, grandchildren or slots inside payloads.

Assume every raw print at its normalized index can reduce to Bᴺ[x] for a specified closed fixed input x, with N ≥ 0. Include all defaults among inputs. All inputs represent the same class S. In particular each raw print represents S. These assumptions hold before separation for the [padded programs](nested-cuts.md#5-a-computable-test-for-the-threshold) with a default back, including the [single controller](protected-evaluations.md#1-the-operator). The unnormalized successor versions can reduce to the normalized ones. Only the actual numerical inputs need have the indicated behavior.

A presentation to depth n+1 reduces the input to a finished field, exposes finished fields in **every** payload with their enclosing names held free, and repeats until it has all the fields at depth n. The initial field is at depth zero. For a closed fixed x put

    wₓ(n) = minimum, over these presentations, of the maximum width at depth n.

This is a well-defined finite integer. By joining to B on a fixed input and retaining the wrappers, every payload of any finished presentation is itself a spelling of a closed fixed term, with enclosing names free. Thus every partial tree can be continued for any finite number of levels. No computability of the minimum is assumed.

Two reading facts will be used in both proofs.

1. At a stage the successive arities on the deterministic head path return to six exactly at whole blocks. Factor to the six-operand stop of a prescribed finished stage, then read its wrapper and its tail independently. A nonempty tail application is permanent because its left stage has no abstraction reduct. At G the four head steps are required before producing a child. Recurse on the smaller parts of the finished target. Old wrappers move separately and persist. Every addition is a reduct of a raw print. This is [the usual reading](delayed-register.md#3-shortest-depth).
2. In any finished continuation, old immediate children stay distinct. No two of them acquire a common immediate parent below the root. A whole front at the root prepends one child, sending the root's previous single wrapper into it. A whole back appends a child. Work in a child stays in that child. These statements follow by the same head stops, including for a reduction with unfinished intermediate blocks.

### What a bounded price can do

Write d(x,y) ≤ l when x reaches a reduct of y in at most l parallel β rounds, with no bound from y. We can first advance x by an arbitrary reduction and retain this inequality by the parallel rectangle. Given such an inequality and a prescribed finished presentation at x, we can therefore continue that presentation by l waves to a reduct of y. Track exactly the fields of the original finite presentation. At each wave within them take one whole front at every current stage and one back at every current terminal. Recurse only into the originally prescribed fields, even if the new prints contain literal fields too. In every other existing payload do just one parallel full development. Normalize the indices and leave newly made prints at their raw values with the resulting numerals. This extends full parallel development. The [parallel triangle](../formal/FrontierResearch/FastestPoint/Development.lean) gives the assertion by induction on l. Specifically a first round can be continued to full development, then to the wave, and the remaining l−1 rounds can be projected over this continuation. Each old field has gained exactly **two** immediate children per wave. No new wrapper introduced at that field in wave j has received more than l−j internal rounds at the endpoint, counting from j=1. One can use the normalized birth numeral as the raw start, by normalizing that index at birth. No controller work is needed at birth.

## 2. An elementary lower bound on a single input

Fix r ≥ 1. We use a tail initialized by G and adding r immediate children at each recursive call. Choose any closed representative S of the default. For a fixed field name put

    Jₐ = Hₐ(t₁,S,Gₐ(t₁)),               L₀ = λa.Gₐ(t₀)
    Φ(L) = λa.Jₐʳ (L a),                 Lᵢ₊₁ = Φ(Lᵢ).

The exponent means nested **left operators** Jₐ, so Jₐ² v = Jₐ (Jₐ v). By a back expansion at zero, Gₐ(t₀) =β Jₐ Gₐ(t₀), since the real back print equals S. Consequently Lᵢ =β L₀ for every i. But each Lᵢ a exposes at least ri children before the terminal in any finished presentation. Apply the first head step before reading its first permanent tail application and repeat. The children themselves have no abstraction reduct.

Set

    D = λd k v a.Hₐ(t₀,d d (Φ(k)) v,k a),          Wᵢ(v) = D D Lᵢ v.

These definitions are literal, including the installed generators inside D. No normality of D is needed. For any closed v there are three weak head steps to

    λa.Hₐ(t₀,Wᵢ₊₁(v),Lᵢ a).

This is convertible to B[Wᵢ(v)]. All Wᵢ(v) are fixed and equal to W₀(v). At any finished reduct of Wᵢ(v) the width is at least ri, and one retained slot contains a reduct of Wᵢ₊₁(v). Every other slot represents S. Indeed use exact weak head factorization to take the three steps first, then read the field, including the ri compulsory children. The old tail, even before the local argument has been supplied, cannot lose one of these children.

**Tag recovery.** If W₀(v) =β W₀(w) outside S, then v =β w. Minimize the size of a common reduct over all starting indices i,j at these tags. At an application, exact weak head factorization leaves the last argument in place up to reduction on both arms. All stops before the field binder still have that last argument. Hence v and w join.

At an abstraction expose both three-step forms first. Each old a W wrapper persists to the common term with only internal reductions of its closed payload. To check persistence before finishing, mark that whole wrapper and lift exterior steps with a fresh name for the payload. Loss of every copy would persist to a finished continuation, impossible by the reading with that fresh name. If there is a common occurrence it gives a strictly smaller joint reduct at the next indices. Otherwise the marks are disjoint since their arguments are closed, excluding another occurrence with free local a. Finish the term. Distinct disjoint wrappers cannot merge, and at least one of each must survive. Each is at an actual slot, since the other components do not use a as an operator, and all payloads here are closed. This gives two slots outside S, contradicting the reading from either side. Compare [the prepared tail](release-balance.md#6-fixed-points-storing-more-children-at-each-return) for the propagation mechanism. This is the [minimal endpoint argument](growing-inputs.md#2-size-and-cancellation) on the single list.

### Minimization without a time allowance on the program

If any W₀(v) equals S, let h be the minimum d(raw,Wᵢ(v)) over all raw prints at normalized indices and i ≥ 0. This finite minimum is attained.

Advance the minimizing raw to its Bᴺ[x] for free. Apply the h waves of §1 to the N literal fields if N>0. Read the resulting term from Wᵢ(v). The selected old slot of Wᵢ(v) cannot coincide with a newly made slot. Otherwise the price of a raw to Wᵢ₊₁(v) would be at most h−1. Hence it must coincide with the prescribed old slot. Continue to depth N, finding

    d(x,W_{i+N}(v)) ≤ h,                                                 (15)

where the increment in this display is the padding N. At the end the original x has received just h rounds. This also holds for N=0. The same reading at the first N levels gives r(i+N−1) ≤ 2h when N>0.

Take **any** presentation of x to depth n+1. Apply h waves using (15). At every depth the W slot must again select an existing slot of the prescribed tree, by minimality and the price h−1 at any new one. It need not select any particular existing slot. At depth n the indicated field therefore started with width at most the maximum of this presentation there, and gained just 2h. Its width now is at least r(i+N+n). It follows that the **same input** satisfies

    wₓ(n) + 2h ≥ r(i+N+n)                     for all n ≥ 0.             (16)

In fact a single path in each prescribed finite presentation has the indicated lower bound at every depth along that path. Only the widths on the last level were bounded above. Earlier levels of the competing presentation may be arbitrarily wide.

The normalized birth convention matters. In each wave expand at the normal index and normalize each newly built index before using it. In both installed programs the normalizing controller and guarded code give the forward decoding also at the normalized index. There is no need to transport a bound back over a numerical normalization.

**Conclusion.** If every printed x has liminf wₓ(n)/n < r, then W₀(v) is outside S for every v. Thus λv.W₀(v) injects the whole closed β quotient into the fixed classes, giving count ℵ₀. In particular a common finite upper bound on these lower limits suffices by taking r larger. For finite count, for **every** r some printed input must satisfy (16). The input and the comparison price can depend on r. An arbitrary return of the form (10) of [the preceding note](neutral-address.md#8-changing-state-at-every-return), now with no hypotheses on the states, forces wₓ(n) = 0 at every n by iteration. Even a different literal exposure at each height through the same x suffices.

## 3. Width before reducing a submitted spelling

Here is a second proof on the [one-controller program](neutral-address.md#2-the-two-tests), using the normal Z and N ≥ 100. Put θ = (λx.x x)(λx.x x). Allow both kinds of witnesses below in the **same** installation.

1. For x use an eligible W(z) as in [the closed-test obstruction](neutral-address.md#5-what-these-programs-cannot-collapse), with W(Z) →* x. Thus W(Z) is fixed and W(θ) begins an infinite history for F(θ).
2. Use any fixed spelling y with y →* x. Test the width of **y**, before these steps.

If for some r ≥ 1 each printed input has such a witness, with liminf wᵧ(n)/n < r in the second case, the full count is ℵ₀. There is no bound on the reductions in either clause. This allows all the changing-state trials (10) of [§8 there](neutral-address.md#8-changing-state-at-every-return) with unrestricted states along with the trials of the first kind.

More precisely at finite count, for every r there must be one input with a depth d ≥ 0 admitting no witness of the first kind and such that **every** fixed ancestor y →* x satisfies

    wᵧ(d+n) ≥ rn                      for all n ≥ 0.                      (17)

We need both a marked comparison and a short terminal for this assertion. A price from x need not lift to an earlier y within the same budget.

### A visible argument in every additional child

Use T(v) from [Protected evaluations §2](protected-evaluations.md#2-two-ways-to-supply-a-controller), with its internal decoding of the installed controller. T(v) reduces to B[T(v)]. For a fresh c the name c persists in every reduct of T(c) because canonical waves end with another T(c). For closed b write v_b = θ b. Application of θ cancels. The answers T(v_b) outside S are pairwise distinct for inequivalent b by the completed-join comparison there. Its hypothesis holds for each such first answer since every raw represents S. Thus if infinitely many [b] have T(v_b) outside S, the full count is already infinite.

Fix any b with T(v_b) =β S. At the free parameter v replace S in Jₐ of §2 by T(v), writing Jₐ(v), and put

    Φᵥ(k) = λa.Jₐ(v)ʳ (k a),       E(k,y) = λa.Hₐ(t₀,y,k a).

We have Φᵥ(k) =β L₀ whenever k =β L₀ and v =β v_b. Use the normal Church code Q of the forward bracket compilation of

    λk v d.E(k, d (Φᵥ(k)) v),

with one tested identity prefix, in exactly the convention of [the two-traversal calls](protected-evaluations.md#2-two-ways-to-supply-a-controller). With J = λx y.x y, I = λx.x, C = λx y v.x v (y v), and K = λx y.x put

    D* = λu q k v.q J I I I (q J C K I k v (u u q)),
    A(k,v) = D* D* Q k v.

D* and Q are closed normal. The opening is

    A(k,v) →* E(k,A(Φᵥ(k),v)).

The outer traversal gives I and the inner one gives the operator just compiled, with d supplied as D* D* Q. A terminal in the proof for b is any literal A(k,v) with k =β L₀ and v =β v_b, allowing enclosing names held free. Each such terminal is fixed since the next parameters are convertible to the same ones, and E(k,y) =β B[y] there. A canonical opening can be completed to a finished field preserving that next call. Join k a to Gₐ(t₀) and finish from Gₐ(t₀). Canonical waves can extend full development by first including a parallel development of k,v. At each subsequent opening the same hypotheses hold. Thus equality to such a terminal always supplies a display to the family.

### Transfer to an earlier spelling

Use h for the minimum display depth over raw prints to this terminal family, with infinity allowed. Here include the unnormalized successor indices as in [the raw minimum argument](protected-evaluations.md#minimum-over-the-raw-prints). When h is finite some printed x has a display of depth d satisfying

    d + N + 5 ≤ h.                                                       (18)

For any chosen presentation to depth d+1 or deeper of any y →* x, the [nested early cut](nested-cuts.md#nesting) to depth d yields a path of d selected **existing** wrappers. At its end an early operand W reduces to a literal terminal and to the prescribed remaining presentation. Use W=y at d=0.

We check the dependencies of these two uses of the earlier proofs.

* In one parallel round the only possible initial opening is D* D*, besides work in k,v. Completing to one field gives the admissible successor. For simultaneous normalization the [three-choice proof](nested-cuts.md#3-the-terminal-in-a-normalization) applies to the two occurrences of u in u u. After the first firing any next self-application is already present under the pending arguments. Each further firing takes its two halves from its right half. As in that proof, internal openings through four generations would leave both recurring operator sites unblocked forever. Otherwise truncate at the first blocked generation, at most three. Use the replacement displayed in §4 below. The suffix u u q rather than u u q k v is intentional. The decoder supplies the two remaining arguments in the prescribed opening. Neither argument enters the recursive halves.
* At a truncation the fresh head at the end has arguments Q and the two supplied terms. Reductions there only change those terms internally. Restore the marks in the open comparison before requiring any comparison to G in a tail. The restored states are convertible to the indicated iterates of Φ, hence to L₀, and the restored last arguments are admissible. We can finish at those tails, leaving the resulting literal terminal intact. In the always-unblocked case a finite internal normal form cannot have a surviving mark. Replacing the generations beyond that finite work gives the same contradiction from a fresh head on the old route as in the cited proof. For that use one may start with the literal unboxed k and its iterates Φᵥⁱ(k) on the canonical side, so all canonical tails there finish with no fresh name.
* In a cut, every application on the spine from D* D* up to this terminal has a binder reduct. Thus no residual head step in a permanently binderless spine can open it. Steps inside k or v keep the terminal in the family. Marked wrapper persistence gives the exact earlier operand when selected, and a first fresh exit at level j ≥ 1 would give a raw display of depth ≤ d+3−j. This is impossible by (18).
* These are exactly the costs for (18). Ten old choices in a minimizing raw are compulsory. Normalizing the printing operator costs at most three and decoding the guarded output costs at most two. All N old choices in the decoded value are also compulsory by the resulting margin. No activation of an unrestricted operand was assumed to have a computable price.

The eligible witnesses cannot supply (18). Apply the [closed-test descent](neutral-address.md#5-what-these-programs-cannot-collapse) with this terminal. At a root hit with one guaranteed open field the first traversal and prefix of the second still force the entire code. The open head checks are those for T in [Protected evaluations §3](protected-evaluations.md#head-tests). Here the intervening k and v binders must both be present for the traversal and its operand spine to be reached. Neither actual argument nor the recursive operand needs a test. The first decoding, even with damaged arguments, produces E with the **closed** f_Z and g_Z at the outer stage. This cannot be an open field. Indeed factor to a finished open comparison at the six-operand stop, where the operator is still f_Z rather than f_z, independently of any behavior of the tail k a. The other parts of the descent use just the two costs verified above. A neutral leaf gives h at most the current depth plus fourteen, contrary to (18).

### Why a later hit forces earlier children

Fix a presentation of y to depth d+n+1. At the W supplied above take the four-operand weak head stop for A(k,v). The actual last operand v′ there reduces to v and so is equal to θ b, a zero. Replace this one operand by a fresh c. The path to the call now gives A(k,c), with k unaffected. The path to the prescribed presentation can take the same head prefix since it exposes a binder. Replay this second path with the replacement. A marked copy cannot provide an operator abstraction. As in [the literal return argument](neutral-address.md#a-literal-return-cannot-follow-a-root-hit), the field exteriors survive unchanged.

Here the last assertion also applies to fields with **many** children. A full stage or terminal and a nonempty tail retain their local field name, which is fresh for v′. Proper prefixes of stages and terminals have an abstraction reduct. Normal components and variable-headed wrappers cannot be reducts of v′. This checks all possible sites, even when the marked operand contains earlier enclosing names. Hence the open marked result is still the same tree of fields to depth n+1 below the cut. Its leaves may have changed.

On the call side the old path at distance j from the first field has a tail Φ_cʲ(k) applied to its field name. It supplies rj different immediate children with payload T(c), followed by k a which can be finished from Gₐ(t₀). Each of these rj children retains a payload with c in every further completion. The old root wrapper too contains a term permanently retaining c. Indeed after one more opening there will be at least r explicitly supplied T(c) children. This uses no assumption on replacing c by an activated controller.

To compare this with the marked presentation, count one group for the root wrapper and one for **all** the wrappers in each immediate child's subtree. In every finished continuation a group with a payload retaining c must come from such a group of the earlier field. Newly added raw prints are closed, and no originally c-free payload can acquire c. Also one earlier group cannot supply two different immediate groups. A root front moves the root's one old wrapper into one new first child. Splittings inside a child stay within that child.

Join at the first field and finish. The wrapper continuing the call must correspond to an existing wrapper of the prescribed presentation since that call retains c. The two payloads thus compare with all enclosing names free. Repeat on that particular path to depth n. There the r n immediate groups on the call side, plus the group of the root wrapper, are still separate after completion. So the prescribed field needs at least r n + 1 groups. Its width is at least r n. Earlier fields may have had any widths and the path found may depend on the prescription. Taking the minimum proves (17) for every fixed ancestor of this one x.

## 4. When there is no raw display

For completeness here is the separation step used to deduce that finite count forces (18). Suppose h is infinite for b. Then A(L₀,v_b) is outside S by cofinality and the back print. If two such calls for b and b′ are equal with T(v_b) =β S =β T(v_b′), then b =β b′.

Complete a join to canonical waves on the second side with d selected fields and a final literal A(k′,v′), where k′ =β L₀ and v′ =β v_b′. Use the [generation replacement](protected-evaluations.md#reading-the-input-of-a-call) on the first side. At each marked firing mark the successor u u even under waiting binders. Choose n larger than d and than all generations reached on this finite arm. Replace the mark of generation g by P_{n−g}, for a fresh e, where

    P₀ = e,           Pᵢ₊₁ = λq k v.q J I I I (q J C K I k v (Pᵢ q)).

Marked contractions become equalities. Other contractions replay. Restoring D* D* for e gives terms convertible to the original ones. The translated first source opens n times to n fields with terminal

    e Q (Φ_{v_b}ⁿ(L₀)) v_b.

On this side all the tails can be finished with no e present and the additional payloads all represent S. On the translated second presentation the d fields remain fields. A marked self-application cannot occur in a normal component, as a wrapper with a variable operator or at an exterior head redex. At the four-binder g the argument is f with six binders, unlike the identical four-binder halves of a mark.

A mark at the last call can occur only on its self-application or inside k′ or v′. Write k*,v* for the latter two arguments after translation. With a root mark of generation g the call can be opened n−g times starting with k*,v*. With no root mark open the unmarked call more than n−d times. In doing this we need **no** regularity of the translated k* or of its applications to field names.

Indeed, compare at each level by finishing a join from the side with the n ordinary fields. On the other side even a stage with an arbitrary tail forwards its old wrapper. The deterministic six-operand stops depend only on its head and the generator parameters. Each new front sends the wrapper into the first child in a permanent application, before the arbitrary tail. Thus it is visible in the ordinary finished target. If this route were to leave the selected path on the ordinary side, restoring the marks would put an actual call of the second class against S. That class equals the first one by hypothesis and is outside S. Hence the selected routes agree for their entire common length. Any different lengths give a fresh rigid head against a binder. Thus there is a root mark and g=d. Comparison at the fresh head gives v_b =β v*. Restoring yields v_b =β v′, hence b =β b′ by cancellation of θ.

It follows that with finitely many fixed classes only finitely many [b] can have T(v_b) outside S, and among the others only finitely many can lack a raw display. Thus (18) is available for each r, even for all but finitely many [b] at that r. This proves the finite-count assertion of §3 and the implication for bounded widths by countability.

## 5. Exact examples, and a diagonal obstruction for histories

**Sharpness.** In §2 choose S to have a literal return S →* B[S]. Then w of Wᵢ(v) at n equals r(i+n) exactly. For the lower bound take the compulsory path. For the upper bound expose the indicated tail fully to its G and use the return of S in every side child. Nothing else has to expand. In §3 if T(v_b) =β S, the call A(L₀,v_b) has w(n) = rn. Its own presentation follows the exact updates with the unused tail still literal. All side children use T(v_b) →* B[T(v_b)]. The lower bound holds at **every** ancestor of this call by the marked argument at depth zero. It needs no price inequality there because the root hit itself is given.

In particular take the one-controller program that approves all finite fixedness proofs at its actual syntax, with a bounded proof check, default back and padding at address j of N = 100+j. The [installation](nested-cuts.md#5-a-computable-test-for-the-threshold) uses program recursion to supply the code, independently of any separation result. Every closed fixed class equals S by the links. Thus even arbitrary exact linear slopes with the stated lower bound on all ancestors can occur in one class of a **single** operator. Finitely many classes do not imply bounded widths.

### An arbitrary computable profile

For a total computable function f on the nonnegative integers there is a sequence of closed terms Xᵢ on the list of §1, with

    Xᵢ =β B[Xᵢ₊₁],                 w_{Xᵢ}(n) = f(i+n).                   (19)

Here assume S has a literal return as in the sharpness example. The definition of w extends to these histories. All choices again admit finite presentations of any prescribed depth. The Xᵢ need not be fixed. Use an ordinary computation R which at Church i reduces to the Church numeral f(i). Write s for successor in the following definition only, and use Jₐ from §2.

    D = λd j a.Hₐ(t₀,d d (s j),R j Jₐ Gₐ(t₀)),        Xᵢ = D D ⌜i⌝.

The first two weak head steps give the indicated field. The canonical tail reduces to f(i) copies of Jₐ before G. Hence the history equations and the upper bound follow as before. For the lower bound permit **any spelling of the input numeral**. The first binder can be exposed by those same head steps. The old slot retains the successor term, and the old tail must be read as a suffix of the finished tail.

Here is why early use of Jₐ and G cannot reduce the required child count. Mark these two arguments and replay the reduction of the old tail with two new free variables h,g instead, skipping internal work. Both terms lack an abstraction reduct. At the finished endpoint the last G, unless covered as a whole by a mark or inside one, cannot contain a mark. All its proper subterms either have an abstraction reduct or normalize. Thus this uncovered G would still have no abstraction reduct and no variable head, whereas the open term has normal form hᶠ⁽ⁱ⁾ g. More explicitly, each unmarked permanent application along the right spine has an operator without an abstraction reduct even after lifting, since a binder would persist on restoring the marks. So an exposed last G there would have to normalize. The first mark covering a whole suffix on this spine has become a variable. The number of right edges to it must equal f(i) by the same permanent applications and the normal form. This forces at least that many children. The comparison also works if the very first mark covers the entire tail, in which case f(i)=0. Continuing in the old slot proves (19).

There is a useful distinction between choosing a history for a given operator and building an operator to absorb it.

* Any **uniformly total computable** family fₑ can be realized simultaneously on a single operator of count one with Xᵢ for every e in its unique fixed class. Keep every back at S and reserve some fronts for the all-fixedness check above. For each e at unbounded addresses j print the syntax of X_{2N+2} from (19) for that e, with the usual padding N = 100+j, against S. These special instructions are unconditional. No evaluation of the history is needed to write its code from the program index. The ten raw outer fields and the extra B at the link give B^{N+11}[X_{2N+2}] =β S, since the default side reduces to a power on S. For each fixed i choose an address with N−9 ≥ i. By (19), Xᵢ =β B^{2N+2−i}[X_{2N+2}] =β S. This now proves actual fixedness for all the special instructions, with no assumption of it in the link itself. The other trials check actual finite proofs. Totality of the given family is used in (19).
* On **every** fixed operator as in the assumption of (19), a different computable profile avoids **every periodic class**, even at the level of arbitrary spellings. Enumerate closed terms with a finite proof of a positive period, with repetitions to make the list infinite. Every such term has presentations through every level by the same field reading on its cycle. For n, find one presentation through depth n+1 of each of the first n terms. Take f(n) greater than all widths at depth n in those finite presentations and greater than f(n−1) when defined. If X₀ had a positive period, its own literal spelling would be listed and eventually its width would contradict (19). If some Xᵢ had a positive period, so would X₀ by the history equations. If Xᵢ =β Xⱼ for i<j, then Xⱼ would have period j−i, also impossible.

There is no contradiction. The second profile depends on the installed operator. A uniform enumeration of all total computable profiles is impossible by the same diagonal argument. The distinction already appears for programs whose full fixed count is one.

### A closed family with no overlap, even for a singleton fixed set

The diagonal can be made with gaps f(n+1)−f(n) tending to infinity. Add a carried last argument v to (19), replacing the half by

    D = λd j v a.Hₐ(t₀,d d (s j) v,R j Jₐ Gₐ(t₀)).

Write Xᵢ(v) for D D ⌜i⌝ v. The profiles are unchanged. No Xᵢ(v) is periodic by the same diagonal, for **any** closed v. Allow also a term reducing to the numeral i in the index position. Suppose Xᵢ(v) =β Xⱼ(u). Take the finite price h on the first arm. Prescribe the canonical minimum-width presentation on that arm for each n separately and take h waves. The mandatory path on the second side stays in the old slots of the first. Indeed every departure would compare a nonperiodic class with S. Thus

    f(j+n) ≤ f(i+n) + 2h           for every n.

The other orientation gives the reverse with another constant, so i = j. A smallest common reduct over index spellings and offsets gives v =β u by the last-operand argument of §2. On entering a field, marks from the two old choices must coincide because they are not in S. This proves disjointness. Moreover B is injective here. Join two fields and retain the old slots. If they differ in position both old values equal S, and otherwise they match. Thus one can extend the family in the other direction by applying F, still with no overlap among different integer positions or parameters on closed classes.

This conclusion uses just the printed default hypotheses and a literal return for S. In contrast, the [general history construction](binder-return.md#3-a-single-family-of-complete-histories) uses two given different fixed classes and gives further avoidance properties. Here we get no new fixed class from the diagonal. In fact every point of the diagonal has been proved **not** to be fixed.

**Next question.** If another fixed class exists besides S, can its unprinted route be used to force a return without making the profile grow along that route? The width tests rule out using only the witnesses of §3. The example at count one shows why excluding all positive slopes, or inferring a common width bound merely from finite count, cannot answer the question.
