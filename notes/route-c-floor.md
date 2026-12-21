# Where the minimum can occur after a large height loss

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7898646617) · [Controls](../experiments/route-c/floor_test.py) · [Problem](../research/problem.md).

**Result.** If the serial list merges P with S, one fixed approved
comparison loses unbounded height on actual displays. This comparison
can be written without a merger witness. Even restricting the final
height to be strictly below the raw minimum does not suffice if we
may choose the comparison after the merger. Neither example can supply
the minimizing instruction with the guards below. We give an exclusion
at **every** later choice of such an instruction. These are conditional
ordinary arguments. Separation remains open.

## A bound from any other print

Use the [serial program](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/route-discrepancy.md#4-a-signed-test-at-actual-positions)
with all finite negative trials. Write p for the eventual height of the
first r of r r inside tag D on a display. Start each source at zero.
The height is the maximum bracket nesting depth. At a contraction prefix the
application word and R[b] to the result, and the variable word and
A[b] at each insertion, with b the binder word. Let τ be the minimum
p over all actual raw prints and displays. Assume P =β S, so τ is
finite. A minimizing print with least display depth decodes some
approved x at address i with a display r satisfying

    p_x(r) + Hᵢ + 3 ≤ τ.                                                (1)

This is (8) of the linked argument, with serial guard length Hᵢ.
Transport along specified reductions preserves displays in both
directions. After a finite number of choices in finished fields
one can restart in the selected payload. In either operation going
forward and restarting at zero cannot raise p. Indeed the original
labels at the new start were nonnegative and the eventual reading
ignores any finite prefix.

Take **any** payload V thus reached from (x,r), including x itself.
Allow free enclosing names. On another raw print expose any finite
number of finished choices and take payload W. Suppose

    V →* Z ←* W.

Let c count the maximum label at Z from the raw side, retaining
inherited labels throughout. Then

    τ ≤ p_x(r) + c,             hence c ≥ Hᵢ + 3.                        (2)

To see this, transport the remaining display to Z. Lift it on the
other arm and prepend the raw choices. The reading there is at most
the zero-start reading on Z plus c, since the maximum updates commute
with adding c everywhere. No bound on the arm from V is needed.
This applies also at the literal terminal and after further openings.
In particular, any family of calls on which every display eventually
enters such a V with c ≤ Hᵢ+2 is excluded, even if there is no
uniform bound on when it enters.

**Excluding all previous inputs.** Choose Hᵢ above the actual prices
on the auxiliary print paths of its right arm. In addition, fix any
total computable budget b(i). For each earlier address on both sides
use one actual raw spelling and a finite decoding to Bˡ[T]. Follow
the l old choices to T and include all reductions of T through b(i)
individual steps. Choose Hᵢ above all the resulting site heights.
This is a total guard computation by strong induction on the address.
The installed syntax is available from the proposed program index
without evaluating it. Having computed earlier outputs, search by
finite reductions for each of their specified literal decodings.
The earlier program computations terminate by induction, so these
searches halt. Neither side at i needs to execute the other at i.
This changes no acceptance test. In particular the positive links
and coverage in [Meeting prefix §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md)
continue to give at most two classes. Take an exhaustive schedule
with repeated trials and default fronts at infinitely many addresses.

Now no V on a minimizing input route can reduce even to a b(i)-step
reduct of **any** earlier decoded input T. In particular the bound
uses no common address for the two sides of a comparison. We do not
know that a minimizing path must ever encounter such a spelling.

## Testing the bound on displays

For any front address j decoding to B^lⱼ[T], keep that exact closed
T. It may be the default S. Write Cⱼ[u,v] for the j+1 fronts down
the old choice of B[v], with the last new print replaced by u. Keep
all other prints unchanged. Write ⟨u,v⟩ = λk.k u v with fresh k.

With a fresh name d, form T[d] by recursively wrapping **each** node
in d applied to it, including variable and binder nodes. Thus an
application gives d (u[d] v[d]). This expression is an ordinary
subterm of an input. It need not be a normal printer template.
For I the identity set

    G = λg d.⟨T[d], g g (d I)⟩,     z = G G I,     J(t) = ⟨T,t⟩.

There is an opening z →* J(z) by the two heads, stripping the guards
on T and reducing I I. No redex of T itself need be fired.

Use the two controllers of [the direction test](route-c-directions.md),
now with this register. With π₁,π₂ the projections and Ω the usual
self-loop, first submit

    Y(t) = V V t Ω,     V = λy t h.Cⱼ[B^lⱼ[π₁ t], y y (π₂ t) h]

at t = z. Open the field and project to T and z. The other arm
decodes j. Its old restriction is identity. At an approval address
m for Y(z), form a second submission

    X(t) = R R t Ω,     R = λs t h.Cₘ[B^lₘ[Y(t)], s s J(t) h]

at t = z. Take the three heads on the input side. The right arm
decodes m and opens the old register once. Both end with old
payload X(J(z)). As in the direction test, commuting the opening
through a controller acts on both copies. Under J it opens the
innermost z. The early old calls always keep Ω last until the
binder, so cannot reach D D Q. This supplies both negative trials
through every required finite horizon. Choose m > j and an approval
address for X(z) above m, using the repeated schedule.

Take **any** display s of T. At X(z) take the m exit and its old
padding, k old Y choices, then the j exit, its old padding and
s after projecting to T. Call this display r(k). Write L for
inserting the indicated choice of X by transporting along the old
restriction and pulling back along the three heads.

At Lⁿr(k) the selected register is Jⁿ(z) at the m exit. This is the
same substitution square as before. Pair projection passes the
chosen component, and register openings in discarded entries can
be omitted. If n ≤ k, the chosen T comes after k−n tail moves in z.
Each I I puts both R and A around the old operator binder word.
Each stripping I u does the same at u. Thus **every site** of T
contains every direction of length k−n+1. This property persists
on all surviving and inserted sites under further reductions since
each inherits an entire word. It holds in particular at the eventual
tag of s. If n > k the selected T is literal. Its proper interiors
start at zero. Extra labels at the whole root affect only the whole
root after any reduction, by induction, and cannot affect an interior
tag. Consequently

    p_X(r(k)) ≥ k+1,        p_X(Lⁿr(k)) = p_T(s) for every n > k.         (3)

For j a default front, a merger gives a display of S by cofinal
openings of P, so (3) holds for a comparison fixed in advance.
Alternatively take j to be a minimizing front and s as in (1).
Then the final value in (3) is strictly below τ. This second
choice depends on the merger. Neither inference asserts one exists.

## Why neither controller can minimize

Every display from X(z) eventually leaves its indicated old route.
Apart from other raw prints it reaches Y(Jⁿ(z)) for some n, or
departs in the intervening literal layers to a raw. The old Y route
there is the transported excluded old route of Y(z), since the
register openings commute with projection. Thus the next departure
either enters another raw or reaches T. This argument applies to
all displays by transport, independently of (3). For a raw use
c = 0 in (2). For T use the decoding at j. With the increasing
addresses and guards above, (2) excludes both controllers.

The missing implication is therefore about the **absolute** height
of the destination compared with τ−Hᵢ−3. Bounding the difference
over shifts on all displays would itself imply separation, even
if tested only on the default construction here.

Run `python3.12 -B experiments/route-c/floor_test.py`. A two-slot
stub omits padding and the list. It checks all-site inheritance
through offset five, both ordered substitutions on proper interiors,
and root isolation on single reductions against a named reducer.
The arithmetic controls distinguish the two bounds. They neither
assume nor test an actual merger.
