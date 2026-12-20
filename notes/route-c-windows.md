# A finite recursive solver forced outside each finite list

[Route C #151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7895506753)
· [Problem](../research/problem.md) · Ordinary proof in finite λβ

There is a closed four-argument D with F x = D(x,x,x,x) such that
both statements hold.

* For each finite m ≥ 2 a subset A of closed β-classes contains
  exactly m fixed classes, including two named terminals. A is closed
  under D and solves every finite system of recursive D assignments
  with parameters in A.
* **No algorithm can always select such solutions in A**, even for
  finite machines with just those two exits. More strongly, give any
  algorithm solving the systems below, requiring only that each start
  agree on the empty list with some machine term. We can make its
  starts yield an effective sequence of different F-fixed classes.
  No machine codes need be returned.

The machine promise matters. For arbitrary solutions we prove that
the start is fixed on halting instances and has no repeated forward
iterate on all others. Choosing within A on these systems requires
and suffices to decide halting. The general escape argument still
requires the machine promise. Here F has infinitely
many fixed classes, and no computable path keeps a leaf change alive.

## The guarded operation

Use [the finite graph construction](route-c-colours.md) over letters
(background bit, marker bit). Replace the Church pair of children by
a four-tuple and the two nonempty Scott constructors by four. As there,

    D((xᵢ)ᵢ) = λs.⟨G(i:s)(xᵢ(i:s))⟩ᵢ.

Words are in chronological order, lists newest first. A word is live
if it occurs in a two-sided sequence of the closed shift space K
defined below. Enumerate all other words. Scanning the newest r
letters, G rejects to λx.I if it sees a factor enumerated by step r,
before examining the rest. At nil without rejection return I.

We recall exactly which properties we need. Each state q of the
universal computable graph has finite, effectively bounded reachable
set and a closed term X_q = D((X_{q·i})ᵢ). Any finite block with edges
to itself or existing states is available. For absorbing [j] write
Vⱼ = X_[j]. Every live projection from X_q nil along w gives
X_{q·w} s_w. At a nonlive prefix all sufficiently deep expanded calls
are erased, even over a variable initial tail.

For any finite word u that is live,

    X_q s_u = X_r s_u  ⇒  ∃d ∀v of length d with uv live, q·v = r·v.  (1)

Indeed the [cut proof](route-c-colours.md#exact-equality-on-these-states)
starts with the normal list s_u in place of nil. All four successor
calls are guarded by the variable i in the normal half R. At a marked
step replace the four new calls by cuts of one smaller height. On
live continuations all guards pass. A cut of height zero exposes the
fresh head with its state code, while positive height exposes a tuple.
Thus heights agree on these branches and the normal codes agree at
the common final depth. In particular V₀ s_u differs from V₁ s_u.
For u empty, agreement of states at a common depth on live words
also implies X_q = X_r by erasing nonlive prefixes as above.

## A background with a finite test but no computable ray

Number programs on natural numbers starting at 1. Choose bits bᵢ
different from program i on i whenever that computation returns a
bit. For each i ≥ 1 substitute for a single bit a the block

    μᵢ(a) = 0^{i!(1+bᵢ)} 1^{i!(1+a)}.

Require a two-sided background track at level n to be a concatenation
of μ₁…μₙ(a) blocks, μₙ applied first, with arbitrary origin.
Let H be the intersection of the level conditions, allowing any
consistent sequence of choices. Call the stage-n approximation Hₙ.
Take the union over length-n directive strings respecting n steps of
each of the first n simulations. Each piece is compact by choosing
a two-sided source and one of finitely many offsets inside its central
block. These nonempty unions decrease since another substitution
just concatenates previous blocks. For a point in all Hₙ, the viable
prefixes form an infinite finitely branching tree, giving one compatible
directive. Membership of a length-l word in the **stage** language is
decidable by enumerating l+2 consecutive blocks and offsets.
Compactness thus enumerates nonoccurrence in H by finite failures.
No decision of membership in the limit is used.

At each level the bounded alternating runs give infinitely many
1-to-0 boundaries on every right ray. Start at the first such boundary.
The zero length determines the directive bit and each following
one length determines the corresponding source letter. This recovers
a suffix of the next source ray at each level, so a computable ray
would compute the forbidden diagonal sequence.

Let B interleave a track from H with arbitrary bits, either phase.
Take an n-state deterministic automaton with absorbing acceptance.
If every sufficiently long B-word is accepted, some B-word of length

    L(n) = 2n ∏_{i=1}^n (4 i!)

is accepted. Feed each H letter paired in time with a following
free-track zero. Each of the two level-(n−1) blocks now acts by a
map on n states. The n!-th and (2n!)-th powers of any such map agree,
by the tail and cycle bounds. For the fixed directive take maps U,V for
paired level-(n−1) blocks 0,1 (at level zero use single paired letters).
Every nth block runs U to power n!(1+bₙ) then V to power n! or 2n!.
Thus a **single** boundary map applies regardless of the source.
Start an H sequence at such a boundary and take n blocks. If still
unaccepted, the boundary orbit has repeated and can never accept.
This contradicts the hypothesis. Extend the accepted prefix to L(n).
Only existence at that length follows. We cannot select a live word
by assuming that a finite test for nonoccurrence has already finished.

## Two exits

Take K = B × M. A marker track in M has at most three ones. Each
distance between successive ones has unique form (2j+1)2ᵉ with
j,e ≥ 0. Allow it precisely when program e of a separate numbering
of nullary programs never halts. Violations are enumerable. As for H,
finite window failure enumerates the full complement of the language.

A nonempty forward-invariant subset determined by finitely many
coordinates is all of K. Its closure contains a point with blank
markers by shifting to the right along a sequence. On the blank slice
[vary the free track](route-c-colours.md#a-language-with-a-free-track)
outside the window, then shift an even distance past it. This gives
one H track with every opposite track. Choose that opposite track in
H, vary the first and shift again. Since the shift maps H onto H
this covers that whole phase, and one further shift covers the other.
Any other point looks blank in the given window sufficiently far in its past. Shift forward. Thus the
[finite recursion proof](route-c-colours.md#restrict-the-fixed-count-and-solve-all-finite-recursions)
applies verbatim with four edges. Coincidence of sections and entry
in a successor-closed set still have this window property. Redirect
the finitely many new sections after their common memory depth.
The one-step lag catches up on the next letter. This gives A using
only machine terms. As before, changing one terminal leaf in a finite
tree survives exactly at live words, so there is no computable ray
of changes.

Given e and m ≥ 1, run a finite machine on the marker bits. Stop at
the first completed pattern

    1 0^{gⱼ−1} 1,       gⱼ = (2j+1)2ᵉ,       0 ≤ j ≤ m.

Return V₀ for j = m and V₁ for j < m. Use one row per string of at
most gₘ bits, initially empty. Test only patterns ending at the new
bit, then keep the latest gₘ bits or all if shorter. Each unfinished state has the
equation prescribing D of its four successors. Denote its initial
answer by U. The literal state graph gives one effective solver.

**For every choice of closed solutions, F U = U iff e halts.**
Compare U with F U, which skips the first letter. After gₘ+1
letters the trees agree except possibly on words starting with a
pattern. Indeed the two runs see identical later hits and otherwise
have the same memory. Expand terminal exits on both sides by their
own equations. If e halts, exceptional prefixes are nonlive. Expand
both trees sufficiently farther to erase them. This is also valid
at arbitrary unfinished states used as leaves since each has its
equation and every start has an abstraction reduct.

If e never halts choose a live word beginning with three ones at
successive distances g₀,gₘ and zeros elsewhere on that track.
Use any background. Project from nil down to the last one. U gives
V₁ at this list, F U gives V₀. This contradicts (1) if they agree.
Indeed for 0 ≤ i < j put j−1 blank markers before these three ones.
Fⁱ U starts reading no later than the first one. Fʲ U starts just
after it. The opposite exits prove Fⁱ U ≠ Fʲ U, so even eventual
periodicity fails.

## Force a new solution

Fix any finite list of state terms X_r. Take m at least one and
at least the size of each reachable state set on that list. Suppose
the solver returns U with U nil = X_q nil. Find one such q by proof
search in parallel over all codes. No test of uniqueness is needed.

Build a deterministic finite automaton on the **background alone**.
Run q and all r on the supplied letters with blank markers. Accept
on the first equality of q's current state to any corresponding list
state, including at the start. Equality here is literal code equality,
and persists. Use an absorbing accepting state. Let n count states.

* If U nil equals a listed X_r nil, (1) gives acceptance on every
  sufficiently long live blank prefix. Some live background word of
  length L(n) therefore accepts.
* If e never halts, **no** live blank prefix accepts. Suppose one
  did, with agreement at r. Choose one infinite background extension.
  After this prefix put a first marker at any of the m+1 positions
  sⱼ = 2^(e+1) j. Read through position sₘ, numbering from zero. Two choices sᵢ < sⱼ give the
  same state, since both runs began this suffix inside the reachable set of r.
  Put the next one at sᵢ + gₘ, strictly later than sₘ, in both
  words. The distances are gₘ and g_{m−j+i}. Both words are live
  and have a common infinite continuation with blank markers.
  They give opposite exits, including if the common state was
  already absorbing. We need no section or fixedness assumption on r.
  Along either word w through that second one, projection from nil gives X_{q·w} s_w = Vₖ s_w for its exit k.
  By (1) the common state must eventually become [k] along the chosen
  continuation. It cannot become two different absorbing states.

Use the numerical recursion theorem to make a nullary program e
run the solver on (e,m), find q, and compute this automaton. Halt
once **every accepted word of length L(n)** has been enumerated as
absent from B. The test is finite apart from waiting on the negative
language enumeration, and the solver is total by hypothesis. If e
never halts, the second bullet forces termination. So it halts.
The first bullet now excludes the entire list and the halting
equivalence makes U fixed. Add q to the list and repeat. Different
values on nil suffice for different closed answers.

This also excludes a selector from A even if only its starting
answer is required to belong to A. More generally suppose a solver
has only finitely many fixed starts, **all** admitting machine
readings on nil. Then for some m at least one nonhalting input
has no such reading. Indeed take their
representatives as the list. A reading at the diagonal input would
give the same contradiction as before, so the search there fails
and the program never halts.

## Exact cost of staying in A on these systems

Allow any oracle choosing solutions in A, returning ordinary syntax.
One call at (e,1) decides whether e halts. Use all m₀ allowed
terminals as the comparison list, where m₀ is the chosen fixed count
in A. Each has just one state. Find q by search as above. In parallel
simulate e and enumerate absent background words. A halt implies
U equals a listed terminal, preventing the test at L(n) from
certifying absence of all accepted words. Nontermination guarantees
this certificate. The two replies therefore decide halting.

Conversely one halting query suffices to return **all rows** in A.
In the nonhalting case the literal machine is good. A section avoiding
the terminals cannot pass a live pattern from any starting row, as
every row stops no later than its completion. Such patterns occur in
K, and any section meeting an absorbing terminal is constant there
by the window property.

In the halting case expand each row for gₘ+1 steps, retaining exits
and putting V₀ at every unfinished leaf. These finite trees lie in A.
To check an equation compare with one extra step. The only possible
change is a first hit at that extra step, necessarily using just the
new letters, independently of the initial memory. Its word is
nonlive. Expanding farther erases every such change by the guard.
This works for the rows with partially filled initial memories too.
No claim about the cost for arbitrary assignment systems is needed.

## A solver outside the promise

Even the very same equations have a computable solver with **no**
machine reading on nil at any start. This shows the representation
assumption needs a separate proof for any proposed solver.

Encode the finite rows by normal numerals q. Use a closed program
H taking a recursive function h and a row q and returning D of the
four prescribed operands. For an unfinished successor j use h j.
For an exit use literal V₀ or V₁. Case selection by the row numeral
can be completed before reducing the chosen operands. Choose a
closed normal Q with Q I reducing to H by the guarded translation.
Use

    R′ = λr i q.i Q i (r r i) q,       U_q = R′ R′ I q.

R′ is normal and different from the universal graph half R. Indeed
its body has only two arguments after i Q i, whereas R has four.
Each opening reduces to D of the specified calls. The canonical
trees at nil again extend successive full developments. At every
passing leaf keep R′ R′ for an unfinished row and R R for a terminal,
with normal numerals and lists. Complete one unfolding per leaf,
normalizing dispatch before entering any new call.

If U_start nil agreed with X_q nil, continue their join to one such
tree on the new side. Mark R R on the universal side and cut as in
(1). Choose a live path with blank markers. No exit occurs there.
Its leaf has just the R′ R′ redex, so cannot contain a mark. It
remains closed after cutting, whereas along the same path to the
cut depth the universal side gives a fresh variable head. This is
impossible by confluence.

## Checks and limit

[Tests](../experiments/route-c/windows.py) check the block powers,
decoding at shifted origins, first-window timing, forward shifts,
truncations and pairs of marker starts in small ranges. The factorial matters.
On three states a transposition distinguishes powers three and six.
A single constant exit also fails, since a constant assignment solves
every row. These checks do not decide liveness.

The unrestricted problem still asks what can force escape for
arbitrary closed F. In particular the argument needs a finite state
comparison at the empty list and a surviving projection on live
words. Neither follows from the two fixed equations alone.
