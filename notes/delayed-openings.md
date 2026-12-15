# Can a fixedness proof delay an answer indefinitely?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7746278034) · [Terminal word](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7746453576) · [Obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7746599628) · [Itineraries](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7746790560) · [Checks](../reviews/delayed-openings.md)

We test a proposed attack on the two-solution candidates in [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150). The attack would encode a stopping problem into solutions with **explicit finite proofs of fixedness**. An exhaustive finite list gives a partial computable classifier, by comparing the input against the list in parallel. Such an encoding would rule out that list.

Use the open problem in [§33 of the coupled construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cc679a99962b4c97c72a9224f852c05c855596fd/notes/overnight-coupled-r2.md#33-a-decision-problem-with-just-two-free-variables). Given T with only f,x free and a proof in pure λβ of

    T(f x) = f T(x),                                                       (1)

where T(s) substitutes s for x, decide whether T normalizes. At **any** closed F fixing P, substitution gives the fixed point T[F/f,P/x]. In the normalizing case it gives P. For the candidate of §33 the reverse implication is argued there by a protected reduction. Our results about (1) require none of that construction. An undecidability proof would exclude finite count there if that reverse implication holds. The [later §51](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7745644961) uses a different operator with a fresh argument at each level. We do not assume the same implication for that version.

* A proof bounds the **last** segment of a terminating computation. It gives exact relations between successive segments. These decide (1) under the finite graph condition of §3, even on some proofs with ambiguous copies and arbitrary delays before leaving a cycle.
* An infinite periodic schedule of visits can itself be checked in finite time, even if the environments grow and all ordinary runs have arbitrarily long chains of aliases. This needs no equation.
* At the level of the word relations alone, even a prefix code with blocks of length at most two can encode the halting problem. The simulation does **not** give terms satisfying (1). Its particular schedules cannot implement the claimed unbounded computation in the actual machine.

The proofs are ordinary. Neither the full decision problem nor the [fixed-point count](../research/questions/Q001.md) is resolved.

## 1. The end of a normalizing computation

If T has head x it reduces to x alone by (1). Indeed f x cannot supply a binder, and any further operands would give too many arguments of f. A head computation must terminate since T(f x) has a head and replacing x by f x cannot enable a redex. A binder is impossible. The remaining case is a free f with exactly one argument. By cancellation at f this argument again satisfies (1). Thus either T normalizes to fⁿ x for n ≥ 0, or the successive unary f outputs continue forever. In either case observe by weak head reduction, descending into the operand at each output.

Exclude the immediate answer x. Effectively take paths

    A : T →* f U,                B : T →* U[f x/x].                       (2)

Indeed a join in (1) has form f V, and the path from T(f x) lifts to T since no redex uses the inserted block. The lifted endpoint is f U since a bare x would give the excluded answer. Hence V is U[f x/x] literally. There is no need to decide any infinite computation to get (2).

Use the [closure machine](pointed-tests.md#1-the-cost-of-an-observation) with one letter for each node of the original syntax. A **segment** starts with empty stack at the root or just after a descent. Visit an application to push its operand closure and enter its operator, visit a binder to pop and extend its environment, visit a bound variable to enter its binding, or visit f or x to display it. At f the sole pending operand is entered with an empty stack. Count even a lookup that just leads to another lookup.

A given reduction expands each visit to a nonempty word of original positions by the [inverse visit rule](diagonal-choices.md#4-from-a-fixedness-proof-to-linear-equations). In one β-step keep the surviving letter. Prepend the old bound variable at the root of each replaced occurrence. At the root of the result prepend the old application and binder before all of this. The push and pop were adjacent, and each copied operand was entered through just the lookup at that occurrence. Visits elsewhere are unchanged including those resumed later in a captured environment. This proves the rule segment by segment. Compose along the given reductions.

Define two word maps a,b from letters of U to words of T, extending by concatenation. Use A below the initial f for a. Write p for the expansions of the initial application and f under A, in order. For b use B on the corresponding positions. At a free occurrence j of x in U, take for b(j) the concatenated expansions of the inserted application and f. Save the expansion of its final x separately as rⱼ.

If T normalizes to fⁿ x, let w₁,…,wₙ be the segment words of U ending at its n−1 f outputs and its final x at position j. Then

    b(w₁) = p,      b(wᵢ₊₁) = a(wᵢ) for 1 ≤ i < n,       a(wₙ) = rⱼ.       (3)

In the infinite case the first two equations hold forever, with only f outputs. These are two readings of the **same** T trace. In U[f x/x] the only change upon reaching x is an application followed by f with a single pending x. The latter is the whole last segment. This proves the terminal constraint, including when n = 1. In particular the last T segment is bounded even with arbitrary copying in B. It ends at the same source occurrence of x in both readings.

## 2. Checking a proposed infinite schedule

We can drop all bound-variable lookup letters in the T words, retaining **positions** of all other visits. Use a shortened machine that follows a bare bound variable at the time of storing a closure, returning its stored value directly. Do the same on entering a bound variable. Environment entries are thus never bare bound variables. The omitted chains are finite since bindings refer only to earlier closures. Induction on visits shows that all the remaining dispatches are exactly the retained word, including their original addresses. This observation allows unbounded alias chains while checking a finite repeating pattern.

**Decision.** Given any finite prefix of complete segments followed by a prescribed nonempty block of complete segments to repeat forever, we can check whether that is the actual trace. In the shortened case a visit position tells us the syntax at that visit, including whether its immediate children require chasing a variable. The result holds also for the original machine.

Read the prefix directly. At the block boundary a closure is a finite tree. Its node gives a syntax position, and its children are stored closures for the lexically enclosing binders in fixed order. Use the full environment, including unused entries. For the long machine a child can itself be a bare bound variable with its own environment. During the block we can work symbolically, starting with one unknown tree.

* At a dispatch check the indicated root position. This determines the arity. At a push or pop create the prescribed trees from positions and projections to environment entries. Check that the prescribed stack operations are defined. At a lookup take the designated child. At an output check the stack length and descend. In the shortened machine the syntax of an immediate variable tells us when to project instead of creating a node. All projections must be defined.
* Thus success requires a finite list of tests on the incoming tree. Each test requires a given address to exist and to have a specified label, or just to exist. The outgoing tree is built using finitely many constructors and subtrees at specified incoming addresses. Include the existence checks for all projections actually performed, including into discarded data. Contradictions at literal constructors fail immediately.

Pull a test on the outgoing tree backwards through this expression. Following its address gives a literal answer or another single test on the incoming tree, by concatenating the remainder to a projection address. For existence alone stop with success at an indicated constructor. Projections in that constructor are already guarded.

Start with the required tests, checking each against the **actual initial tree at the block boundary**. Add their pullbacks until a failure or closure. If the schedule were infinite, every required test would hold at every boundary. So would each pullback. Conversely, on closure the accumulated tests hold initially and imply their own truth at the next boundary, including successful execution of the block. Induction proves the infinite run. The search terminates. A new address not present in the finite initial tree would already fail, and on its addresses there are only finitely many possible tests.

This is a test for an entire infinite computation. Repeating the same letter sequence twice would not suffice.

## 3. Deciding the promise on finite graphs

If a(j) = φ(b(j)) at every U letter j for one word substitution φ, the successive T segments are p, φ(p), … through the first containing a free x. Iterate the **set of letters** by union of their images until x occurs or a set repeats. This tolerates erasing images. Before shortening we can test existence of φ by bounding the lengths of images of letters used by b by the longest a(j). It would also suffice to have this rule in a finite monoid of word values from which presence of x can be read.

Here is a different test that allows ambiguity. Use either the original T words or their shortened versions. Apply lookup deletion **after** computing a,b,p and r in §1. Keep all U letters throughout. Allow as potential U segments words of nondisplay positions followed by one free f or x position. Any sound regular restriction containing all actual U segments can be used. For example, a push enters its specified operator and a pop enters its body.

1. Supply positive integer prices for retained T positions. On potential U segments w ending in f, require cost(a(w)) ≥ cost(b(w)). Check for negative paths to acceptance in a finite automaton with letters weighted by the differences, allowing repetitions of negative cycles.
2. Bound cost(b(w)) for potential terminal segments w ending in x at j and satisfying a(w) = rⱼ. Take a common upper bound L. For each j intersect the inverse image of that singleton word under a with the regular restrictions and the specified ending. Take b images and unite. Test this regular language for finiteness and take the maximum cost if finite, zero if empty. With unshortened words a bound always exists by nonerasure. With shortened words this test can fail.
3. On T words of cost at most L draw edges b(w) → a(w) for potential w ending in f. The edge test is intersection of regular inverse images, even for erasing maps. Keep vertices reachable from p. At each strongly connected component with a cycle require that its internal edges form just a directed cycle, or use the alternative below. Ignore parallel edges and allow exits.

**Theorem.** With these checks one can decide normalization under (1). If a run ends, the T segments through the last f have cost at most L by (3), including the final f by condition 2. No inequality on the transition to x is needed. Exceeding L at an f proves infinity. An infinite run never exceeding L gives an infinite path in this finite graph. It eventually stays in one component, so with the simple cycle check the actual words must be ultimately periodic. Test proposed repetitions by §2 while running to x or a cost violation. Every individual segment up to termination is computable by the promise. The algorithm thus terminates. It gives a computable bound on the number of outputs in finite runs with these certificates. Stopping at the first repeated word would be unsound, since the path may leave a cycle after many turns.

### A check allowing branching

For each candidate T segment u use §2 for just this one segment, with its position tests and outgoing expression. Discard segments with immediate contradictions. For an incoming subtree projected from address p′ and installed at address q in the outgoing expression, record |p′|−|q|. Give every edge leaving u the maximum of these values, or zero if there are no projections. A sufficient alternative in condition 3 is that **no internal cycle has positive weight**.

Indeed start with the tests of all candidate words in this component. Pull back through any sequence of its internal transitions, in reverse order. For a test at any vertex include the pullback through each possible preceding segment. A literal answer needs no further work. A new test obtained via a projection changes its address length by the indicated difference. Hence every generated test has bounded length by deleting nonpositive cycles from the walk for an upper bound. There are only finitely many tests.

During a run staying in the component, record at each boundary the truth of the accumulated tests for the current vertex. Include at **every** vertex the original tests for **all** candidate words in the component. They determine the next word on this run when pulled back through the current segment. Indeed only one such word can pass as each prescribes an entire segment and the machine is deterministic. The test values at that next vertex are also determined by the current record, by closure. Consequently the words are ultimately periodic by finite determinism. The computation in the theorem needs no advance knowledge that the path stays there.

**Example of an itinerary.** Put Q(t) = λh.h I t and

    C(x) = V V x,       V = λs t.Q(s s (f t)),
    T(x) = D D C(x),    D = λr t.f(r r Q(t)).

This is the register example of [§33](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cc679a99962b4c97c72a9224f852c05c855596fd/notes/overnight-coupled-r2.md#33-a-decision-problem-with-just-two-free-variables). A in (2) unfolds D twice, giving U = D D Q(C(x)). B unfolds C instead. The outer computation never demands the register. After two outputs the shortened itinerary repeats in one layer at the right-hand D. The longer machine has a growing chain of lookups for the r in the argument of r r. Section 2 checks the periodic continuation without having to bound the actual lookup counts.

## 4. A stopping problem on abstract words

Consider (3) with p, r and the letter images given as **words alone**, one terminal letter x on the U side and one display letter f apart from x. Let the b images be a prefix code. Decode the current word uniquely to w and continue with a(w). The promise is that the process continues forever with f segments or ends by a legal x segment giving exactly r. Deciding which is impossible, even with the following restrictions.

* All letter images have length one or two.
* A lookup expands to one or two lookups. A push expands to a push, possibly preceded by one lookup. Other than terminal x and these cases letters are unchanged.
* Every segment in either alphabet has one push followed by one pop at the start. After that it has only lookups and a final push and f, or just the lookups and a final x. Even exact stack balance and the small bound on pops do not suffice as word conditions.

Use the halting problem of a deterministic tape machine with a tape infinite to the right. Storing the two half tapes on interleaved cells simulates a two-way tape with a permanent first-cell flag, finite control and extra moves. A halting test would allow the program on a program code to loop when the coded program would halt on its own code and halt otherwise. Applying this to its own code gives the contradiction. Require the head to return to the first cell before entering a stationary halt state. Use moving instructions only during simulation, replacing a stay by going right and back through an auxiliary state.

Write the T word as a fixed push-pop prefix followed by

    L   c₁ … cₙ   R   f.

L and the cells are lookup letters. R is a push letter. Cells carry tape symbols and at just one cell the head with the finite state. Include an extra bit for whether this instruction has been executed. L, cells and R carry a common phase 0,1,2,3, initially 0. Start with an even positive n and at least two spare blanks to the right of the head and input. For each block below introduce a separate U letter with the old block as b image and the new block as a image. Its type is the last type of that block. The fixed push-pop prefix and f have their own unchanged letters, distinct from the tape letters.

* Phase 0 reads L alone, cells in adjacent pairs starting at the first cell, then R. Phase 1 reads L paired with the first cell, pairs starting at the second cell, and a last cell with R. In both phases allow R alone and a cell with R at the end. R begins a singleton, while a cell always begins a pair in these phases.
* A pair executes a move just when the unspent head and its destination occur together. Update the written cell, move the head and mark it spent. Otherwise copy. There is no move past the left end. Every adjacency occurs at one offset, so the two passes perform just one move before halt. A newly halted head stays halted. Use the cleanup rule below when the left pair in phase 1 contains the halted head.
* In phases 2 and 3 read each letter separately and add one blank before R, using a two-letter image for R. Reset the spent bit by phase 0. All four passes advance the phase of all affected letters modulo four. Normal operation restores even length at phase 0 and never runs out of right-hand cells.
* On a left halt in phase 1 replace L by E, leaving the first cell in place without the head. In every phase E with one cell gives E alone at the next phase. Read the rest by the ordinary rules, allowing odd length and no head. The optional singleton R and last-cell rule ensure the parse. Cleanup consumes four cells per four passes and adds just two. Eventually E meets R. Give this pair a push letter as its decoding, with a image the special push H. The final f is still copied. No other rule produces H.
* Give the unique terminal x letter b image H f and a image the terminal T letter x. The last T word r is the unchanged push-pop prefix followed by x.

The rule set is finite, with one rule per old block. The first symbol determines its length, so decoding is prefix-free. A nonhalting machine gives an infinite legal sequence and a halt gives exactly the indicated terminal. This proves the word claim. The lengths are sharp for a common upper bound, since at length one a fixed initial length allows just finitely many words.

Here the constant prefix and types are only word constraints. In fact there is a direct reason these schedules cannot be the literal T traces. Different R positions followed immediately by the **same** f position cannot occur in a syntax tree. After a push one enters the operator child, whose parent is unique. The simulation uses different R positions in successive phases. Moreover the proposed simulation has at most one pop per layer. For actual solutions of (1) that bound is covered by the stronger rank test of [§37](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cc679a99962b4c97c72a9224f852c05c855596fd/notes/overnight-coupled-r2.md#37-decidability-when-only-one-large-rank-is-needed-per-layer).

**Limit.** A genuine lifting would have to encode the changing states using environments of actual programs. Conversely, bounding the last segment puts no immediate bound on earlier segments that can grow and then shrink. Can genuine proofs of (1) delay the final x beyond any computable bound from the proof? We have neither an encoding nor a general algorithm. Stop the word approach at this point. [Q001](../research/questions/Q001.md) remains open.
