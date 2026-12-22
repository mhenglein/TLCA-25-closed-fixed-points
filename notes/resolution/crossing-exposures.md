# Which meetings are necessary for repeated advances?

22 December 2026. #150. Base bf0e638bf6434318a83a132e26835630d4ca658c.
Use [the inspecting counter](checked-index.md) and
[the path marks](closed-sources.md). The closed-subterm argument
does not apply when the reductions move from a subterm into its
environment. In actual repeated comparisons digits can be supplied
through a sequence of different substitutions. Test whether letting
the moving terms be completely unrestricted, but requiring no
coincidences with the exposures, can do this. A failed
separation by a missing test on **all** proofs may also defeat
coverage, as in [the injection](charge-obstruction.md), so do not
assume this restriction will cover all unwanted fixed points.

## Setting and test

Through a term X mark out two finite paths

    a : X →* E[U],                   b : X →* U.

The exterior E contains an inspecting counter in a fixed position
and the hole is a persistently protected occurrence inside its
payload. More precisely, every reduction from E[U] can be read as
steps in the displayed U and steps outside it. An outside step
preserves the occurrence exactly once, does not substitute into U,
and commutes with a reduction inside U. Work can continue under
binders. Assume the unique schedule and archived copy of
[the counter calculation](closed-sources.md#inspecting-a-clean-path)
with all its steps outside U. Use the same class of exteriors after
arbitrary reductions. One may start anywhere in a block.

For example take M(0,U) itself with N(w) replaced by λc.c w.
One may also add a fixed binder and a variable head above M. The
calculation uses no reductions at the hole boundary. The original
N(w) = λa.w(s a) would **not** justify this condition for general
U placed directly at w. The statement below concerns the specified
path decomposition. It does not assert such a decomposition for
all presentations of all the earlier operators.

Use pure residuals. Define

    q₀ = id_X,       q_{i+1} = b ; (qᵢ / a)|U,       Xᵢ = target(qᵢ).

Here p / r means project p after doing r. The paths are increasing
by prefix. Indeed projecting a concatenation first projects the
prefix, then the remaining steps across the other residual. The
restrictions to U concatenate. At each cut there is therefore

    aᵢ = a / qᵢ : Xᵢ →* Eᵢ[X_{i+1}].

Write rᵢ(t) for the tail after qᵢ of q_{i+t}. Projecting this tail
across aᵢ and restricting to X_{i+1} gives r_{i+1}(t). All of this
can equally be read as a strip of residual squares with those
specified tails. One may choose orders of disjoint developments
consistently, retaining all marks.

Call a cut i separate when in **each** rectangle of aᵢ against
rᵢ(t), t finite, no step of the former meets a step of the latter
at the very same redex. Use ordinary step rectangles with all
surviving copies, or the inside-first development rectangles with
no intersection of the two selections of old redexes in any cell.
Mere nesting is allowed, as are duplication, substitution, erasure,
and coinitial steps on different copies of the same family. If the
orders are specified by the strip, it suffices to check these orders.

## A bound independent of the number of cuts

Suppose first every cut i ≥ k is separate. If the numbers of head
steps in qᵢ / a are unbounded, every block index nᵢ at Eᵢ satisfies

    3nᵢ + 1 ≤ height(Xₖ)      for all i ≥ k.                           (1)

Thus unbounded advances are impossible. In particular unbounded
advances would require actual meetings at arbitrarily late cuts.

Give every node of Xₖ a clean bit. At cut i perform aᵢ with **all**
its steps marked. They put a mark on the result root and every
inserted root, retaining old application and variable marks there,
even if the contracted binder was clean. Continue with the induced
marks on the subterm X_{i+1}. By the run bound of closed-sources.md
the maximum length of a run of clean nodes anywhere in each new
term, including the exterior, is at most height(Xₖ).

All rᵢ(t) are clean from Xᵢ with those marks. A clean step requires
a clean binder and transports the application and variable marks
without supplying any new marks. This assertion starts at k.
Project rᵢ(t) across aᵢ. A residual keeps its binder mark. Even
an insertion at the root of a redex marks the whole application,
not the binder inside it. In a strict overlap the labels given
to corresponding contractions are the same in either order,
and marks at a substitution compose by union as before. In a
coincident cell the instructions might disagree, which is exactly
the excluded case. Thus all steps out of the endpoint of aᵢ
are clean. Restricting to the selected subterm proves the assertion
at the next cut. This argument need not preserve any one choice
of marks on Xᵢ along all paths out of X.

At Eᵢ these same clean projections must advance the external clock
arbitrarily far as t increases, since qᵢ is a fixed finite prefix.
In particular they inspect the entire archived numeral. All its
3nᵢ+1 specified nodes were clean. This proves (1).

In fact if **every** cut from zero is separate we have an
effective finite bound without the unboundedness assumption.
Let n₀ be the start block and let j be the first block at or
after n₀ with 3j+1 > height(X). If no endpoint ever reaches j
the desired bound is immediate. Otherwise take the first cut i
to reach or pass j. At each extension by one cut the advance is
at most B, the number of parallel rounds of b, because the tails
at t=1 are projections and restrictions of b. Thus nᵢ ≤ j+B.
No later endpoint can complete block nᵢ+1, by the same inspection
proof. A loose bound on total head steps is

    Σ_{n=n₀}^{j+B+1} (8+6n).

The same argument restarts from any certified final stretch of
separate cuts with its actual initial term. The assumption in the
finite bound can be weakened to separation only for the finite
rectangles used up to a putative overrun.

## A finite sufficient certificate

Guess one bit at every node of X. A contraction now takes its own
bit from its binder, supplying that bit to inserted roots and result
by union with the same old marks as above. Require the following.

* All steps of a have bit one, and all steps of b have bit zero.
* On the literal common U, the bits reached along b are at most
  the bits reached in the selected slot along a, node by node.

These conditions on a supplied diagram are decidable by exhaustive
search. They suffice for separation of all cuts. By induction qᵢ
uses only bit-zero steps. Its projection over a still uses only
bit-zero steps, since both paths start with the very same marking
and each residual keeps its binder bit. The step rule is monotone
in all starting marks, so the restriction from the more marked U
also uses only zero steps when starting with the marks along b.
This proves the induction. In every required rectangle all
residuals of a have bit one and those of qᵢ have bit zero, so
coincidence is impossible. The previous proof then starts again
at an entirely clean X for the run estimate.

No premise imposes a bound on the number, sizes, or scopes of
subterms entered on a tail.
For example take I = λx.x and V = λv c.M(0,v v (c I)),
using the rigid N from the example. Set d = λl.l l I, c₀ = d d
and X = V V c₀. Take a to be the two V supplies, and b the step
c₀ → c₀ I. Mark only the first binder of the first V. This marks
the second supply via its result. On U the comparison holds since
the b endpoint has no marks. The qᵢ are unbounded in length even
though the counter does not move. The certificate involves no
search through this unbounded sequence.

## The coincidence condition does not follow from the recurrence

For a test use pairs ⟨x,y⟩ = λp.p x y, and set

    P(x,y) = ⟨I,⟨x,y⟩⟩          d = λl.⟨I I,⟨l l,l l⟩⟩
    c = d d                      d' = λl.P(l l,l l)       c' = d' d'
    V = λv w.M(0,v v P(w,w))     X = V V c.

Let p take c to c' by the I I step in each d. Let b work in c
by the opening d d, reducing the first I I to I, then performing
p in the first child. Thus U = V V P(c',c). Let a take the two
controller steps and then p in the first child. This is a genuine
comparison with the indicated old U.

Write uᵢ for the restriction of qᵢ at c. With u₀ empty, u_{i+1}
begins with the indicated work of b, and continues in the first
child with uᵢ / p, in the second with uᵢ. In particular at the
end of uᵢ there is an untouched c at the end of the rightmost
branch of length i. The next tail u_{i+1} after uᵢ opens that
c and takes the I I step on top. But aᵢ has p / uᵢ inside
the first child of its controller result. This path still
contains both I I steps at the rightmost c. Indeed p through
an opening retains the two steps in the copy on the right, and
the opening and cleaning of the other branches leaves that copy
alone. The I I in the left d of this c is precisely the one
met by the new tail after its opening. Thus **every cut** has a
coincidence, even in the part retained for the next comparison.
This conclusion uses the ordered choices specified here. It cannot
be dismissed by erasing the entire exterior or by dropping an
arbitrary finite beginning.

In this example the clock still does not advance, and changing
to c' throughout gives a different comparison without these
meetings. The example refutes eventual separation of the given
infinite strip, not existence of a better presentation. The
remaining question is whether unbounded advances can force meetings
that cannot be removed even by changing the presentation, and if
so whether those meetings can actually sustain a computation of
the counter at the designated position. Neither a filter on all
fixed classes nor a solution of the counting problem follows.

## Focused check

Lean 4.33.1 on the named base in formal/, lake env lean --stdin
with external Bit.lean SHA-256
c82eedd1149d0ce3be4c111de97dae251a531803b054bb5fff687e4e19d18905.
Marks.contractSub checks the labelled substitution exchange for
a contraction with arbitrary application and binder bits, under
all substitutions including ones into open terms with binders.
It reports propext and Quot.sound. Combined with Marks.main in
closed-sources.md this tests the two local marking calculations.
The strip argument, counter interpretation and examples are ordinary
arguments only.
