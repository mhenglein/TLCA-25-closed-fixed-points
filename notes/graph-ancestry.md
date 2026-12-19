# What a successful graph judgment has to expose

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869405067) · [First reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869452780) · [Revised core](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869588571) · [Checks](../reviews/graph-ancestry.md)

Use [Graph list](graph-list.md) for the one-list candidate. All terms are finite, modulo pure β, with no normalization assumption. There is a finite way of reading a **positive** judgment at α, even on a term with no fixedness proof. On a spelling of a fixed point the reading picks an actual route to the protected P. Its number of traversals of a wrapper gives the display depth to within one. Completing all the other arguments can take arbitrarily long.

A second graph gives a uniform bound on the number of additional parallel rounds needed to expose a path. Before the first decoder hit, this forces every sufficiently short path to follow the original input through each layer of a given comparison. The question is whether one can continue indefinitely along the old input. The first-hit problem and [TLCA 25](../research/problem.md) are **open**.

## 1. A finite reading on arbitrary terms

Use exactly the graph, letters and assignment ρ of [Graph list §§3,6](graph-list.md#3-a-finite-positive-test). The distinguished variable a has assignment A and other variables have the empty assignment. In particular α=[A]b, v=[∅]v, S and P are closed, and f,D,Q are normal. Here are four judgments defined by **finite** trees. Each reduction in them can have length zero.

* Read M at α by reading M a at b.
* Read T at b by reaching P a, or by reaching a D L and reading L at v.
* Read W at w by reaching a M and reading M at α.
* Read L at v by choosing n ≥ 0 fresh distinct variables z₁,…,zₙ other than a and a reduction

      L z₁ … zₙ →* f f q R t W V N₁ … Nₖ           (k ≥ 0).

  Choose **one** of W at w, V at v, or, if k > 0, N₁ at v. The unchosen operands and q,R,t are unrestricted.

A reading at one of these four tokens exists exactly when the token belongs to the interpretation at ρ in the full graph. In particular no hypothesis on the raw outputs or equality of the two proposed fixed points is required.

### From readings to judgments

Induct on the finite tree. At v the alternatives use ℓ₂,ℓ₃,ℓ₁ respectively in the order given, with the first extra operand feeding h in the last case. Any remaining operands preserve v via its empty domain. Pull back through the reduction by soundness. Each added fresh variable has empty interpretation. Thus v at its application gives [∅]v=v at the preceding term. At w and b use the variable a and the positive tests of D and P.

For α this first gives b at M a. If M has a binder reduct, monotonicity in its argument gives [A]b at that binder and hence at M. Otherwise no step uses the outer application. A reduction to P a already gives M →* P. A reduction to a D L would give L literally a and the required v reading of a is impossible. This argument never uses η.

### From judgments to readings

Every reading is preserved under backward reduction and under simultaneous substitutions fixing a. For substitution rename the auxiliary z variables fresh for all the inserted terms in this finite proof. In particular

    L has a v reading   iff   L X has a v reading for every X.          (1)

When n>0 substitute X for z₁, retaining the other variables fresh. At n=0 append X to the suffix. For the converse use a single fresh X and prepend it to the witness list.

Use the predicates of [Graph list §6](graph-list.md#6-completeness-for-this-equation), replacing the side conditions there as follows. Membership at ρ is always required. At α,b,w,v require the corresponding reading. At o require a reduction to a. Keep the rows for the three ℓ tokens and p₀, the other atoms and all ordinary arrows. The definitions are well founded for the same reason as there. They are closed under backward reduction, which suffices in the proof by substitution. On the exact normal tests they are just membership.

The arrow equations hold. For v use (1). An A realizer must reduce to a, and a realizes A by the w and b rules. Thus testing on the actual a suffices at α. An L realizer must reduce to f. The three ℓ tests for f follow by the respective choices in the v rule, appending a fresh variable if necessary. Consequently L is realized by f. Finally {p₀,d} forces a reduction to D and C forces a reduction to Q. The actual D realizes {p₀,d} since D D Q realizes α by the P a stop. For application at any of these domains reduce the supplied operand to its required normal form and use backward closure. This verifies both directions at each exceptional arrow.

Apply the same induction on membership as in the cited proof. The binder case uses only expansion of the application of an abstraction to a qualifying term. The identity substitution realizes ρ since a realizes A and all other assignments are empty. This proves the assertion also for open syntax.

## 2. The actual choices in a fixed spelling

Use now [Meeting prefix §1](meeting-prefix.md#1-a-tag-with-a-known-origin). In particular the raw prints represent fixed inputs. A spelling is equal to a closed fixed point with all ambient variables held free. A display chooses a wrapper in a finished field, iterates inside the payload and ends at literal P. Count choices for its depth. Assume M is a spelling.

**Projection.** If a reading at α has d traversals of the w rule, there is a display at M with depth d or d+1. Conversely a display of depth d gives a reading with d traversals.

Here the w rule enters the payload. The intermediate choices through the first child or through a suffix cost no depth. Two issues matter in the forward implication.

**Separate the variables.** The formal a supplied when entering a new α test can coincide with an old name in the payload. Lift to a new variable u mapping to a. More generally lift each finite reduction across a possibly noninjective renaming of free variables. Such renamings create no redexes and the same positions work one step at a time. Rename binders and auxiliary variables fresh. The lifted M u is equal to u D applied to a stage by the fixed equation. Hence any lift of the head a in a D L must be u by variable-head cancellation. In the terminal case a lift of P a is P r at a free variable r. Opening P forces r=u by the same cancellation. If the application to u was never used, M reaches P. Otherwise replay under the binder that accepted u. This leaves λu.P u at the terminal, which reaches a field with old payload P by opening P once. That is the only extra choice. In the nonterminal case the application must have been used since a variable cannot supply the stage. This exposes the binder of a field with its head u and tag D.

**Complete only off the chosen path.** Compare a stage or tail to a finished one at its index, allowing all its payloads to be fixed spellings. All these expressions are zeros, meaning they have no abstraction reduct. In the v reading the appended fresh variables stay as final operands. They cannot occupy part of the six-argument stage since a shorter prefix has an abstraction reduct. Strip them off. If N₁ is chosen it cannot be a stripped variable, since a variable cannot have a v reading.

Complete a join on the finished side to a finished forest. Use the [six-stop proof](graph-list.md#5-recognizing-a-stage-against-arbitrary-arguments). Against a finished stage there are no actual extra operands. Against a tail there is exactly one, the remaining tail, since a nonempty tail is a stage applied to a tail and the empty terminal can be opened once. At a bare six-argument stage the surviving q,R,t reduce to their prescribed values at the join. The old W reduces to a wrapper and V to a finished tail. For clarity, after j front steps the tail before internal work consists of j child stages applied successively around V. Each stage is a zero, so peel the j applications against proper target children. The innermost carries W and the remaining suffix comes from V. Induct on target size there. The argument applies to arbitrary W,V.

Thus complete the unselected slots independently, keeping the selected one. If W was selected, its reading reaches a wrapper, and its lifted head must be u by confluence with the recovered wrapper. Its payload is again a spelling. If V or the extra operand was selected, use the recovered comparison with a finished tail for the next v rule. No step in this argument assumes that an old slot has the class of the default. This gives the forward projection by induction. In reverse use each literal finished field at the variable a. Take the w choice at the chosen node, descend through V to a first child or through the extra tail operand to skip a sibling. The terminal P gives the stop directly.

**Limit.** For arbitrary closed q consider

    M_q = λa.a D (f f q a t₀ (a P) (g f g a t₀)).

This has the same immediate one-choice reading for every q. If q reduces to g it spells P, but finishing its root requires q →* g by persistence in every front block. A total computable bound from these readings alone on the promised completions would decide halting by bounded reduction, taking q to return g just on halting and otherwise to have no binder reduct. Here the bound would have to be total on the syntactic readings, correct whenever the spelling promise holds. An actual conversion witness to the fixed spelling can be used to search for the completions.

## 3. Removing an artificial delay

The full graph of §1 solves a qualitative question. For costs the cycle v=[∅]v has a drawback. One can hide a selected stage L behind (λx₁ … xₙ.L) I … I with n unused binders. The cost in parallel rounds before reaching L can be arbitrarily large at level zero, by the pending binders. Use the following second graph for **the same** lambda terms.

Take v as a fresh atom and put y=[∅]v and h=[{v}]v. Replace the stage and wrapper codes in [Graph list §3](graph-list.md#3-a-finite-positive-test) by

    L = {d_f, ℓ₁, ℓ₂, ℓ₃},
    ℓ₁ = [L][∅][∅][∅][∅][∅]h,
    ℓ₂ = [L][∅][∅][∅][{w}][∅]y,
    ℓ₃ = [L][∅][∅][∅][∅][{v}]y,
    A  = {o, u_w, u_b},      u_w = [{α}]w,     u_b = [{d}][{y}]b,
    α  = [A]b.

Use the same three exact tests. Again choose C including d_Q in the old free completion before adjoining p₀=[{p₀,d}][C]α. The positive proof is unchanged. In the check of ℓ₂ the inner call gives y, application to the trailing argument gives v, and the outer call gives y. At ℓ₃ the inner call gives h, which uses v from the trailing argument. The three exact normal forms and P are thus tested in the new finite core. There are no result cycles. The safe-set proof of [Graph list §4](graph-list.md#4-an-exact-calculation-below-the-first-decoder-hit) still works. Now both y and v are dangerous, and h is safe. The index proof simplifies, since no output path reaches length k+c at level k for core size c. All such late indices have empty interpretations.

### A syntactic condition

Colour some ambient **variable names** by giving them the assignment A. Other free variables have empty assignment. For the following finite grammar use u for **any** A name, stars for arbitrary operands and W,V,N for arbitrary operands with the indicated selection. These are literal forms with no β steps.

| Token | Permitted forms |
| --- | --- |
| α | P, or λu.T with u given A and T at b |
| b | P u, or u D Z with Z at y |
| w | u X with X at α |
| y | λz.T with z assigned ∅ and T at v, or f f ∗ ∗ ∗ W V with W at w or V at v |
| v | f f ∗ ∗ ∗ W V N with W at w or V at v or N at v |

In a choice row only one indicated operand is required. Each form has its token at level zero by structural induction, including the two different ways of using the last argument at v. Call this condition a **path** and let t(M) be the least number of parallel rounds from M to such a path at α, with ∞ for absence. Write r(M) for the least level for α in this second graph, and use the same assignment in both tests.

**Uniform bound.** There is a computable constant K depending only on the core and the fixed syntax, with

    r(M) ≤ t(M) ≤ r(M) + K.                                            (2)

The first inequality follows by the [clock theorem](graph-list.md#1-levels-and-parallel-reduction). For the second it suffices to prove a uniform bound at level zero, applying that theorem first. Sections 4–6 prove it. In particular the right side of (2) makes no reference to the size of M, the number of wrappers on a path or any normalization of the unselected arguments.

A path is a reading of §1 after identifying all A names with a and supplying the extra variable for a y binder when needed. Use fresh names and then identify in the reading, avoiding capture. In particular on fixed spellings the projection in §2 applies. In reverse every display can be reduced to the grammar. Use the old terminal literally, keep all traversed fields and choose each distinguished wrapper in the finished finite forests. A child is visited by the v clause and one skips it by the last operand of that same clause. This also explains why no test of the arbitrary q in §2 is needed.

## 4. A bounded development of a proof

One difficulty is that a single untyped operand can be required at many tokens. Separate derivations might contract different redexes, or preserve a stop on one copy while another uses it. We first make these copies independently reducible. We will need to recover **ordinary** reductions starting from the very same term.

For a code t=[E]s of the finite core, retain its result and the whole domain E with these exceptions.

| Code t | Retained domain | How to read a dropped use |
| --- | --- | --- |
| α | {o} | read o as u_w or u_b |
| each ℓ | {d_f} | read d_f as the particular ℓⱼ required |
| p₀ | {d} | read d as p₀ |

The graph of dependencies via results and retained domains is now acyclic. The rows break all cycles of the starting graph, the intermediate free extension only refers backwards, and the last row breaks the single new cycle. Give atoms height zero, and give a code one plus the largest height of its result and retained domain members. Let H be the maximum.

For this proof calculus allow a unary proof node at each reading in the last column. Its visible conclusion has the indicated dropped type. It keeps the derivation of the retained marker inside, without changing the term. We call such a node a **stop**. This use is internal to the proof. There is no claim that d alone implies p₀ on arbitrary assignments. A binder of type t assigns the retained domain to its variable. At every original variable use of a dropped type insert the specified stop over the retained variable proof. At an application keep one proof for each retained demand. For ambient A variables use just o and the corresponding stops. Thus every original derivation gives such a tree by recursion, including under arbitrary binders.

### Independent copies

Fix a finite set of colours containing distinct colours (t,e) for every retained e of every code t, and one spare colour. A variable occurrence chooses a colour of its binder. An application now has one operator and a tuple of operands indexed by all colours. A redex substitutes the operand of colour i at each occurrence of its bound variable marked i. Keep capture avoidance, including the colour of every free reference, and reduce in every context. Use the ordinary inside-first parallel rule with all operand premises. A term is coherent when, recursively, the operands at each application erase to identical ordinary syntax after forgetting colours. Erasure is then unambiguous.

At a binder of type t give each variable use its colour (t,e) for the type e actually used, under a stop if necessary. At an application with function code t give the proof for e to copy (t,e). If there are retained demands, fill all other copies by the same proved operand as one specified demand, choosing d_Q when t=[C]α. At empty domains fill with copies of the literal operand with arbitrary variable colours. Leave these ignored copies inactive. On a singleton demand use the same proof in every copy. Every copy carrying a proof stays active. At the outset the syntax is coherent and erases to the original term.

**Reduction of an active cut.** Contract an application whose immediate operator proof ends in a binder, using the same coloured substitution on proofs and terms. At each retained variable leaf the selected operand has exactly the demanded proof. At a stop substitute in its marker proof and retain the stop. At ignored copies use ordinary coloured substitution on the syntax alone. The proof still types its term with these rules. In particular colours referencing any still pending binder are unchanged. Fillers at a singleton, or at unused colours for [C]α, stay copies of the designated proof when identical copies are developed in the same way.

In one round develop **all** current active cuts, inside first. A syntactic redex whose operator proof ends in a stop is left at the application root. Work inside the stop's marker proof as usual. Every new active cut has smaller height than some old active cut, measuring a cut by its function code. Indeed a changed root at an operator can come from contraction returning a binder, at the old result type, or substitution at a retained variable, at a retained domain type. If the operator was an application that remains an application or a stop that remains a stop, there is no new cut there. A cut inside a copied or substituted proof was either developed already in this round or newly created by the same two rules. More explicitly, substitution into a developed body can create a new cut across a variable boundary only at an application with that variable itself as operator proof. All inserted proofs have already been developed. Thus after at most H parallel rounds, including idling, no active cut remains.

### What the endpoint says

Read a proof of α from the top, starting with only the ambient o marks. On the selected path the only additional contexts will be the same marks at α binders and empty assignments at y binders. In an application spine follow the operator proof backwards. It must end at a variable or a stop since an active binder there would give a cut.

The d,d_f,d_Q marker proofs have literal normal syntax throughout all copies when invoked in these contexts. In fact in their subtrees the only possible variable heads supplying the required markers are the occurrence chains of the normal test itself. No stop type ends in a normal marker, no ambient o can give one, and the binder's private token excludes a shorter spine at an arrow target. Induct down the normal test as in [Graph list §2](graph-list.md#2-exact-tests-for-normal-forms). Every child demand of a head occurrence is singleton, hence checked on all copies. The variable colours of any of the three normal forms are (t,e) with t the corresponding **normal test binder type**. An o proof likewise ends at an A name. These conclusions would fail under arbitrary additional assignments.

Read the possible heads for the five grammar rows.

* A binder at α or y gives precisely the body condition. A variable supplying u_w or u_b through a stop gives the respective applications of an A name. Each operand tested there has a singleton demand.
* A stop at an ℓ gives the literal f. To finish at y or v it must take f at d_f and then the remaining arguments of the corresponding row. The domains selecting W,V or N are singletons, so all copies have the required path. The syntax can differ at the ignored positions.
* A stop at p₀ gives D, takes D, then takes Q at d_Q. This gives the α terminal or, with a last operand marked o, the b terminal. Here we require Q only in the d_Q copy and the unused colours of its application. Other proofs from C can ignore parts of that operand. Crucially **every colour of the q binder anywhere in the first D** is unused there. Its binder type from the d test ends at a fresh marker and differs from [C]α. This includes the occurrences inside the recursive argument.

There is no other source for these result tokens. In particular there is no result loop at v. We have proved a coloured form of the grammar, with precisely the stated exception for Q.

## 5. Recovering the terminal

Write ★ for full development in either syntax. In the coloured syntax, as usual,

    X ⇒ Y    implies    Y ⇒ X★.

The parallel substitution proof uses one pair of related operands for each colour. On a contracted root apply it to the developed body. At an uncontracted original redex use the root rule on the next step instead. The variable, binder and nonredex cases use the induction hypotheses componentwise. Applying the implication twice shows that ★ preserves a parallel step. Thus for h parallel rounds from X to Y,

    Y ⇒ʰ X after h full developments.                                   (3)

Induct on h by peeling the first round, then apply its triangle after h−1 developments. Full development of coherent syntax is coherent and erases to ordinary full development, by the substitution rule. Apply (3) to §4 with h=H. Write E for the endpoint of the proof reduction and U for the coherent H-fold full development. We have E ⇒ᴴ U. We need the erasure of U to reach a path at bounded cost. We cannot simply identify independent copies in E.

### Why the D terminal can be repaired

First consider a terminal P or P u in E at a position that stays intact apart from reductions inside. Assume its endpoint after at most H coloured rounds is coherent. We can replace the possibly faulty Q copies by copies of the exact one without changing the ordinary erasure of that endpoint.

Until q is supplied, its operand tuple can reduce internally. In D D only the head redex can start activity. After it fires, reductions under the waiting binder may copy or erase occurrences of the original q. They cannot change a reference to that binder to a new colour. This holds also when the next D D is opened in advance under it. Thus only the exact normal copies of Q can ever be supplied. If the binder is still waiting at the endpoint, coherence requires every Q copy there to erase to Q since a designated normal one stayed unchanged. The same reasoning applies if even the first D D has not fired. Replace the unused histories by idle exact copies in these cases.

The repaired source is coherent with erasure P or P u. Every coherent endpoint of a finite reduction from a coherent term has β-equivalent ordinary erasure. To see this, allow intermediate applications at which all operands recursively denote the same **β-class**, taking application in the quotient. This property and this denotation are preserved by one coloured β contraction. Indeed the possible substituted operands at each occurrence are interchangeable by congruence. This is proved by induction on the body, renaming binders fresh. Congruence gives preservation at every exterior step, and a parallel round is a finite reduction. On coherent terms the denotation is the class of the erasure.

There is consequently a computable bound J for restoring a grammar path at every such terminal. Enumerate the finitely many coherent colourings of P and P u on this palette, then their reducts through H parallel rounds and retain coherent endpoints. For their erasures the preceding argument gives conversion to the ordinary terminal. The [canonical openings](meeting-prefix.md#1-a-tag-with-a-known-origin) overtake every finite reduction from P, including with the final application to a variable. Hence every retained erasure has a reduct satisfying the respective α or b row, with a literal old P under any opened fields. Search for these paths and bound the parallel costs by their finite maximum. Only one free name u is needed, since we can rename it throughout. This argument is uniform in the original M. It makes no estimate of the time needed to compute J.

## 6. Recovering the other nodes

The outer binders and variable heads in the coloured grammar persist. A selected f f has a six-argument stage with optional seventh argument. It can open before the comparison reaches U. We give the details of why the selected payload survives with a bounded cost to finish **all** these openings.

Mark a six-argument stage and its distinguished input, either W or V. Allow a final operand N for a tail, possibly the distinguished one instead. In reading a coloured application of a selected operand all its copies satisfy the condition, independently. A heading f f has normal f on both sides in all copies. After its contraction, before supplying q,R,t,w′,v′, its body has the shape

    f f ∗ ∗ ∗ ∗ ((f f ∗ ∗ ∗ w′ ∗) v′)

with the five binders waiting for their operands. The stars can be arbitrary and are not inspected. Here w′,v′ denote the last two bound variables, and this shape holds in **every** copy at the indicated positions. The selected W now goes to the inner stage's W, or the selected V goes to the last argument of the new tail. The extra N outside the old six operands stays outside it.

For precision allow a pending block of the last j binders, 1 ≤ j ≤ 5, applied to j tuples of operands. Its body is already a stage with a distinguished path as above. A still pending selected variable is a placeholder, in a whole operand position on this path, with the selected term held in each copy of the corresponding outside argument. A placeholder can stand for another pending placeholder. Move through the block by reading through the body to the placeholder and then to the selected argument. In the initial body just displayed there is such a position for w′ in the child and v′ as the remaining tail. If neither is selected, no path inside the body is required beyond recognizing a stage. These conventions include the following rules.

1. A step in a star requires no change. Work inside a selected payload preserves the fact that it comes from that payload by internal reduction. A pending placeholder cannot start a redex because it is a variable occupying the **entire** selected position.
2. A further contraction of a marked f f creates another block exactly as displayed, including under pending binders. It carries the same selection or placeholder to the indicated new position. Each copied selection continues to have all the required colours. For an unselected stage with a selected trailing argument it suffices to retain the stage at its root.
3. Consuming one of the pending binders just substitutes its supplied argument. At a selected placeholder any colour chosen gives a selected term. At an unselected position the term is unrestricted. Earlier selections and the bodies of later blocks are preserved, by capture avoidance. When the last pending binder is consumed the body already has the stage shape. No step can apply a completed six-argument stage to its extra operand at the root. The stage is always an application with at least one operand outstanding at a binder, or a full stage with f at the head.

These rules are an induction on the actual contractions, working inside first in each parallel round. They describe the selected positions even if work proceeds under every pending binder. They also explain why a selected embedded P or P u needs the terminal calculation only with H rounds. Such a term is never used as an operator by these exterior rules. At any one surviving copy the internal steps came from at most one internal parallel step per round. Substitution for a surrounding stage variable acts on a placeholder or an unused slot. The selected terminals already present in the original operands have no free occurrence of those variables.

At U erase colours. The same marked structure can be read in ordinary syntax. At each application choose a copy displaying the selected role, since all the erasures there agree exactly. In particular every surviving terminal subterm being read has a coherent endpoint. Pending blocks can be cleared in **five** ordinary parallel rounds. In each round consume the next pending binder at every block, inside first. Blocks under other blocks already have their operands present and also lose one binder. Substitution leaves the remaining blocks as whole configurations and introduces no new block to be paid for. Leave newly exposed f f applications alone. In the same way one can first finish pending blocks on either side of a selected placeholder and then substitute. This does not add their lengths. After five rounds all stages now on the paths have full literal heads and the designated payloads or tails in the required positions.

Finally restore the terminals by §5. There is no nesting of selected terminal repairs since the grammar stops at each such position. They can all be made in J rounds. This proves (2) with K=H+5+J, using H ordinary rounds at the start to reach the erasure of U from the initial term.

## 7. Before the first decoder hit

Let R be the minimum level over the two decoder terms M(tᵢ) I at all literal indices in §3, with value ∞ if none hit. At any k < R the interpretation of B at that level returns α exactly on inputs already containing α. This is the calculation at the start of §3. All statements below involving finite budgets work also when R is infinite.

For a closed fixed spelling X let D(X,k) be the least number of w traversals on any grammar path at any reduct within k parallel rounds, or ∞. The grammar at a given expression is decidable by descent and each bounded search is finite. There is no demand to finish an off-path term. For all n≥0,

    D(Bⁿ[X],k) = n + D(X,k)                      when k < R.            (4)

More precisely **every** such path from Bⁿ[X] traverses the n old wrappers in order and continues on an actual k-round reduct of X. One can compute that restriction at no extra charge.

For one layer take a path at the endpoint T. The outer binder, head and tag persist. Mark X as a whole inside the rigid old wrapper a X. Exterior contractions cannot use X as an operator, and each surviving copy in a parallel step descends from a single copy by at most one internal round. Replacing its marked occurrences by a fresh z lifts the reduction to B[z] in the same budget. If a path avoids the old payload it still works after that replacement. Here are details of this assertion. Inside the field the head stage and all tails on the selected path are zeros. At the grammar's literal full arities they expose real entries, by the six-stop factorization of §2, also at a child reached by expansion. Every reached wrapper has its own closed payload, coming from the old one or from a raw birth. All the other exposed tags and generators are normal. A surviving marked payload cannot lie in a normal subterm since X admits no normal form. Indeed a normal form would have to be obtainable from B[X], whose stage is a zero with perpetual head contractions. A marked occurrence in the closed terminal P cannot have its rigid parent a inside that terminal. The only way the path can require it is by actually entering its wrapper. Stars are unrestricted. These observations also follow by tracking the chosen slot in the completed forest, with the old wrapper moved whole by each front.

But a path for the lifted endpoint gives α there at level zero, hence α at B[z] by level k by the clock theorem, contrary to (3) of [Graph list](graph-list.md#4-an-exact-calculation-below-the-first-decoder-hit) with z assigned ∅. Thus the selected payload comes from X. Its remaining path works in the empty ambient assignment since that payload is closed. This proves the restriction, and induction handles n layers. Conversely use the literal old wrappers and perform any path of X inside them.

### A family of simultaneous restrictions

For any fixed comparison

    X ⇒ᵃ Z ⇐ᶜ B[X]

and all n one has a comparison X ⇒ⁿᵃ Zₙ ⇐ⁿᶜ Bⁿ[X] by the parallel diamond and substitution in a context. One can instead use **any** given comparison with Bⁿ[X] with prices aₙ,cₙ on X and Bⁿ[X] respectively. Write Xⱼ for j full developments of X. Then

    aₙ ≤ j,     cₙ+j+k < R      imply      D(Xⱼ,k) ≥ n + D(X,cₙ+j+k).   (5)

In fact pad the first arm to j. By the ordinary triangle (3) we have Zₙ ⇒ʲ Xⱼ. Hence any path at the left budget has exactly the old ancestry of (4) on the Bⁿ[X] arm in the indicated budget. This works **simultaneously** for every comparison satisfying the two inequalities. The restricted reductions of X may differ from one comparison to the next. In particular if the two price bounds on a comparison to Bⁿ[X] are given by any search, (5) can be used without knowing which reduction the search finds.

Suppose a first hit exists with the [delays of Graph list §7](graph-list.md#a-necessary-condition-on-a-first-hit), rebuilding the constants from §3 here. Its input X at the minimizing address has r=r(X) ≤ R−h, where h is the assigned number of full wrappers E. Take j≥r. Then Xⱼ has α at the core and D(Xⱼ,K) is **finite** by (2). Thus **every** successful path at budget K on that one term has the specified old ancestry for all n with aₙ≤j and cₙ<h−(j−r)−K. For example take j=r+m a and h>m(a+c)+K to force the first m old selections. This is a test at uniformly bounded additional cost on the developed term. The development index r itself is unknown. The display depth of a successful path need not be bounded by K.

### Why the repeated demand by itself is insufficient

Even at level zero with both comparison arms of cost one, the length of the old prefix in (5) need not be bounded. Here is a control. It is conditional just on the existence of a decoder hit representing S, available for instance with the [one unfiltered seed](graph-list.md#8-a-control-for-using-8-locally). Take a schedule in which the one-argument answer

    Θ = L L,                   L = λl.B[l l]

is identified with S. This can be ensured by also linking Θ to S with a positive proof Θ → B[Θ]. Use serial guards J of arbitrary prescribed minimum length on **all** decoders as in [Graph list §1](graph-list.md#1-levels-and-parallel-reduction), including the seed. Choose each length greater than the final core size plus a proposed bound p, computed before running the controller. Thus p < R < ∞. The unfiltered power of P forces S =β P and r(Θ) is finite.

Let Bᵢ be i complete developments of the open B layer on a variable. The old hole remains once, protected by the rigid wrapper. A complete development of Bᵢ[Y] is Bᵢ₊₁[Y★]. For a sufficiently large l let Z be l developments of Θ. It has α at level zero. Developing the one-round equation l times gives Z ⇒ Bₗ[Z]. For l≥2 put

    W = B₁[B₂[…Bₗ₋₁[Z]…]].

This W still has α at level zero by (1) of [Graph list](graph-list.md#3-a-finite-positive-test) and forward persistence inside every open layer. It has a comparison to B[W] in one round on each arm. Advance just Z on the left and every surrounding layer once, keeping Z still, on the right. Thus (5) forces at least n old choices on every K-round path at Wₙ whenever 2n+K<R. To prescribe n one needs p ≥ 2n+K, where K must itself be computed before choosing the delays. This is possible by §5 since the finite terminal enumeration uses only the installed syntax. This argument makes no uniform size claim about W or its comparison, and the seed fails the full approval rule.

Consequently an unrestricted proof still has to use a feature common to **all** permitted sources of α. Neither a core hit nor the two initial prices exclude the long prefix forced at a first hit. A further question is whether the finite readings can be carried through a cycle of actual authorized decoders with a strict loss somewhere, without charging again for an entire comparison at every visit.
