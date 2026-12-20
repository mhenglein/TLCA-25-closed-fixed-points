# Finite recursive systems can miss infinitely many fixed points

[Route C #151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7895234371)
· [Problem](../research/problem.md) · Ordinary argument in finite λβ, no η.

**Result.** There is one closed binary operation D, using each input
once, with the following property for every finite m ≥ 2. Among the
actual closed β-classes there is a set A containing exactly m fixed
classes of F x = D(x,x). It is closed under D. Every finite system
of simultaneous assignments (one per unknown) built from D and
variables with parameters in A has a solution in A.

In addition, between two of the m points we can split the difference
by changing one actual D argument at a time. Every resulting finite
tree lies on a complete backwards F-history of closed terms. Yet no
computable infinite path keeps a difference at every depth.

**Limit.** F itself has infinitely many fixed classes. This rules out
an inference from existence of finite recursive solutions and these
history tests alone. A particular λ-program for choosing solutions
could leave A. Closure under arbitrary λ-contexts is not assumed.

## A language with a free track

Let K₀ consist of all two-sided bit sequences avoiding the following
words. For each program e ≥ 0 forbid its first e+6 outputs on inputs
0 through e+5 if all return bits. Dovetail. By the
[word count](route-c-elimination.md#defeating-computable-choices)
there are at least (3/2)ⁿ avoiding words of length n. Centering and
compactness give a member of K₀. No member has a computable right ray.

Take K to be all interleavings where either track (even or odd)
lies in K₀ and the other is arbitrary. The left shift S maps K onto
itself. K is closed. Call words appearing in K live. Enumerate the
nonlive words W by failure to extend at a finite stage to a finite
surrounding window with at least one track avoiding all prohibitions
seen so far. Compactness ensures completeness. An infinite path with
all prefixes live extends to K, hence cannot be computable.

A nonempty subset of K determined by a finite window and closed
under forward shift is all of K. Indeed choose a member with first
track x in K₀, shifting once if necessary. Change the other track
arbitrarily outside the window. Shift by 2r beyond the window.
Membership now holds for (Sʳx,z) for **every** second track z, since
its new window was free. Take any z in K₀, vary the first track
outside the window and shift another 2r. This gives every first track
paired with Sʳz. As Sʳ maps K₀ onto itself, one more shift covers the
other component too.

## One closed operation and a supply of states

Use the [Scott list guard](route-c-elimination.md) G for W, newest
bit first. At r bits read, reject with λx.I if the chronological
bits contain a factor enumerated by stage r. Otherwise read the
next constructor, returning I at nil. Here I = λx.x. Use Church pairs.

    D(x₀,x₁) = λs.⟨G(0:s)(x₀(0:s)), G(1:s)(x₁(1:s))⟩.

Guards pass on finite live words from nil. Below a nonlive prefix w,
at any depth N at least its length and enumeration stage, the last
guard rejects even over an unknown initial tail s. Expand inside
earlier guards before evaluating them. All depth-N calls below w
can thus be erased under the state binder.

Use a single computable graph of states with transitions δ₀,δ₁.
Include absorbing terminals [t] coded by ⟨0,t⟩ for every Church
numeral t. All other codes are ⟨n,I⟩ for positive n encoding a
finite block and a row in it. Blocks may reference local rows,
terminals or rows of strictly smaller block codes. Use arbitrary
padding to allow every finite extension over existing blocks.
Default invalid references to [0]. Each state reaches finitely many
others. Write ⌜q⌝ for the normal code and q·w for following word w.

Represent the total transitions on codes by closed programs, testing
the first field first so δⱼ⟨0,t⟩ = ⟨0,t⟩ even for open t. Choose
closed normal Q,Q₀,Q₁ giving D,δ₀,δ₁ respectively when applied to I.
For any program replace every application U V recursively by
h U′ V′ and abstract the fresh h. Put

    R = λr i n. i Q i (r r i (i Q₀ i n)) (r r i (i Q₁ i n))
    B = R R                  X_q = B I ⌜q⌝
    V(t) = B I ⟨0,t⟩.

R is normal. Unfolding gives X_q = D(X_{q·0},X_{q·1}) and
V(t) = F V(t) openly. Thus inspecting a state-dependent tag can
be delayed inside the recursion.

## Exact equality on these states

    X_p = X_q  iff  ∃d ∀ live w of length d, p·w = q·w.       (1)

For sufficiency expand both trees to depth N ≥ max(1,d) beyond
the enumeration times for the finitely many nonlive d-prefixes.
Erase below them as above. Elsewhere the states agree. Both trees
expose their own λs binder, so no η step is needed.

Conversely start at X_p nil. At depth k take its canonical tree
of nested Church pairs with rejected children I and passing leaves

    B I ⌜p·w⌝ s_w

where s_w is the normal reversed list. At depth zero take the
initial application. Pair heads are variables, the indices and lists
are normal, and dispatch is still behind r r. The only redexes
in this tree are the displayed B's. One
complete development contracts them. Continue to the next tree by
reducing the dispatch, indices, lists and guards, leaving the fresh
B's untouched. By [monotonicity and cofinality](route-c-clocks.md#comparing-two-rates)
the k-th complete development reaches this k-th tree. Thus if
X_p = X_q, take a join after applying to nil and extend it to such
a p-tree. Fix a path there from X_q nil.

Mark its initial B at generation 0. At a marked contraction mark
the two new r r instances at the next generation. Other steps
copy or erase marks by substitution. They cannot enter a marked
B because R is closed normal, nor use B as an abstraction. Choose
N ≥ k at least every generation reached, including erased ones.
Replace generation g by C_{N−g} for fresh z, with

    C₀     = λi n.z n
    C_{j+1} = λi n.i Q i (Cⱼ i (i Q₀ i n)) (Cⱼ i (i Q₁ i n)).

A marked step becomes literal equality. Every other step replays
by capture-free substitution. The replaced endpoint therefore
equals C_N I ⌜q⌝ nil openly. Every remaining mark must be at a B
leaf since there are no other redexes.

At positive remaining height a projection selects a child, passes
its guard on a live prefix and decreases the height by one. At zero
it exposes z applied to the state code and list. No equivalence of
B and a cut is used. Project along any live w of length k. Its leaf
must be marked.
Otherwise it is closed, whereas the other side projects along
any live continuation to depth N to a free head z with two
arguments. A closed term cannot reduce to that head. If its mark
is g we have

    C_{N−g} I ⌜p·w⌝ s_w = C_{N−k} I ⌜q·w⌝ s_w.

Follow a live continuation for the shorter remaining height. Unequal
heights would equate a free head to a pair abstraction, impossible
by confluence. Thus g = k. Projecting every live extension to depth
N now equates normal state codes as first arguments of z. This proves
(1), and already separates all the ambient terminals.

## Restrict the fixed count and solve all finite recursions

For a finite successor-closed graph Q call h : K → Q a section if
it depends only on the last d past bits for some d ≥ 0 and

    h(Sx) = h(x)·x₀.                                           (2)

Two sections agreeing somewhere agree everywhere by the window
property applied to their coincidence set. Thus there are at most
|Q| sections, by evaluation at one x. Likewise a section meeting a
successor-closed subset stays there everywhere.

Allow terminals [0],…,[m−1]. Call Q good if every section is constant
at an allowed terminal. Finite unions of good graphs are good. Take
A to consist of X_q for q in any good graph. A contains the allowed
terminals and adding one predecessor of two old states preserves
goodness, since S is onto. Hence D preserves A.

If F X_q = X_q, compare q with a fresh predecessor having both edges
to q. By (1), for some d ≥ 1 and all live length-d words w,

    q·w = q·(w without its first bit).

Thus h(x) obtained by running q on the last d−1 past bits satisfies
(2). In a good graph it is a constant allowed terminal, so (1) gives
X_q equal to that terminal's term. This proves the exact count in A.
General rows need only solve their own equations.

Flatten the proposed finite assignments by adding variables for
subexpressions. Resolve aliases by substitution, assigning V(0) to
pure alias cycles and unconstrained variables. Take a good old graph
containing representatives of all parameters and allowed terminals.
Adjoin a fresh row per remaining variable with its two specified
successors. This provisional graph need not be good.

List all its sections avoiding the old graph. Use a common memory
length d ≥ 1 for their finite tables. This is existential, with no
algorithm needed for deciding liveness. Build a **different** fresh
block. Start each new row with an empty register. On each bit follow
the provisional edge and append the bit, keeping the last d bits.
On entering the old graph discard the register permanently. Otherwise
redirect to [0] permanently if the register is a full live word u
and the new row equals h(u) for a listed table. Keep reachable states.

This block with the old graph is good. A section avoiding the old
graph would project to one of the listed sections, since it never
redirects. Iterating (2) from d steps earlier forces its register
to be the actual last d bits. It would therefore have redirected.

Assign each variable its empty-register start. To check its equation
compare that run to a fresh predecessor routing the first bit to the
prescribed successor with empty register if new. On a live word of
length d+1 the underlying runs agree until redirection. At step d
only the first can redirect. If it does, choose a two-sided extension
of the word. The witnessing section follows the very next edge by
(2), still outside the old graph. The second run must therefore
redirect at step d+1. Otherwise both have identical registers then
or are already in the same old state. Apply (1). Thus **every**
assignment holds simultaneously.

## Actual changes of argument on histories

For a table c of labels 0,1 on length-n words form the full D-tree
Tₙ(c) with leaves V(c(w)). Change one leaf at a time from the constant
0 table to the constant 1 table. An edge splits into two such edges
at the next depth by V(t) = D(V(t),V(t)). By (1) applied to the
finite predecessor trees a change at w survives exactly when w is
live. In particular there are surviving changes at every depth but
no computable branch through them.

For r ≥ 0 let uᵣ(s) be the newest r bits in chronological order,
using Scott selectors with default 0 at nil. These are finite tuples
of expressions, so uᵣ₊₁(i:s) = uᵣ(s)i openly. Put

    Yᵣ = λs.T_{n−r}(v ↦ c(uᵣ(s)v)) s                 (r ≤ n)
    Yᵣ = λs.V(c(first n bits of uᵣ(s))) s            (r ≥ n).

Use the lookup expression **inside** V, without evaluating s first.
Y₀ = Tₙ(c) since that tree has an abstraction reduct. For r < n,
expanding the top D gives F Yᵣ₊₁ = Yᵣ by the selector identity.
For r ≥ n expand V at the open tag. The newest extra bit drops out
of the first n, giving the same equation. These computable histories
are in the ambient calculus. They need not lie in A.

Indeed D(V(0),V(1)) has no predecessor F X_q among **any** machine
states. By (1) q·v would have to equal [i] whenever iv is live at
one sufficiently large length. Choose v with both prefixes possible
by putting the initial bit on the free track.

[Finite tests](../experiments/route-c/colours.py) check the reset on
all 256 two-row systems over two terminals on the full shift, compare
with an independent pair test, and catch the failure of one-bit
memory on a four-row system. They also check addresses and a finite
cut with two β reducers. The infinite language and (1) use the
ordinary proof above. The remaining question is how to force a
solution outside a proposed list using a specific λ-construction
from the two points.
