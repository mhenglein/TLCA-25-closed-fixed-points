# Signed positions and the cost of repeating a comparison

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7901017428) · [Control](../experiments/route-c/slot_order.py) · [Problem](../research/problem.md)

For the [serial candidate](route-c-perfect.md), a finite β loop at P
moving its canonical route has infinite order. Its powers give displays
of **bounded depth but linearly growing minimum comparison cost**.
The earlier [finite budget result](route-c-fibres.md) gave no rate.
The action on one field is determined exactly below. It is already
maximal at the default T even before separation. The control realizes
the same action at a known merger. Q001 remains open.

## One field has two kinds of depth

Use the ordinary [field and route results](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/release-balance.md#1-the-terms-and-the-paths)
with the back of [the modified list](route-c-perfect.md). P opens to
B[P]. All raw payloads represent T. A route chooses one wrapper in
each successive field. Inside **one** field its stages form another
tree. A front at a stage replaces its token with a new print and
moves the old token into a new first child. A back appends a child
with a new print. Entries in the following words index stages inside
a field, not successive fields.

Start at B[x]. At each stage after m fronts and b backs, assign

    root token     −m
    children       1−m, …, 0, …, b     (the interval 1−m through b).

Descend by child digits and finish with the root digit at the chosen
stage. Pad with infinitely many zeros. A front preserves the displaced
token's digit and adds a trailing zero. All other old digits persist.
Every eventually zero word is obtained, by exposing its desired
children and then the final root or child. Two simultaneous tokens
differ. Any two finite block histories can be continued to the same
counts by taking maxima recursively at corresponding signed nodes.

This gives exactly the choices, including arbitrary reductions.
Use [sorting with additive labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/return-across-prints.md#why-the-raw-source-is-well-defined)
to finish, factor into blocks and delay index work. The original
token's first child position fixes m, taking zero at the root.
Repeat on the child stages. Thus equal labelled completions give
the same count reading. In a common completion equal words select
the same token. The zero word carries x. If the last nonzero digit
is at i (starting at zero), its sign selects the front (−) or back
(+) raw at stage depth i, regardless of its magnitude.

## Exact action

Any finite β comparison B[x] = B[y] acts on choices by

    w′ᵢ = wᵢ + c(w₀ … wᵢ₋₁),

where c is integer valued and nonzero at only finitely many prefixes.
Indeed join the zigzag by residual squares, which preserve the given
transport, and finish the common exterior. At each matched physical
stage use left front count minus right front count. The child numbers
and the root formula give precisely this translation. Further identical
blocks on both sides extend it by zero. In particular the position
and signed size of the first difference of any two words are invariant.
A finite table can still move infinitely many words.

Except at the finitely many tokens already in this join, corresponding
choices have identical tail transport in their raw coordinates. They
are born in common further blocks. First normalize the exterior indices
on the common term. In reading either arm from literal raw syntax,
index work can be taken in those copies. Its two readings agree by
labelled confluence to the normal numeral. There is no restriction
on how the original finitely many payloads were joined.

At B[T] **every** finite table occurs. To translate by one at a
given prefix, expose that stage identically on both sides, leaving
it childless. Take one front opposite one back there. Normalize the
indices and join corresponding payloads independently, possible
because all represent T. This changes just that prefix. Reverse for
minus one. Compose, installing deeper shifts first so the earlier
digits are still the input digits at each installation. At B[P] the
same holds on merger. Without merger exactly the tables fixing the
zero word occur. A moved zero would join P to a raw payload. Conversely
a table fixing zero vanishes at all zero prefixes, so each elementary
move is away from the unique P token.

## Powers of one specified loop

Let o be the all-old route of P. Let h be transport along any finite
β zigzag P = P with h(o) ≠ o. Such a loop exists precisely on merger
by the preceding result and the prescribed opening. Strip the first
j shared field choices of o and h(o). At each step use the opening
on both sides and restrict the finished join at the matched old
token. The two paths there start at P and reach the very same payload,
so the restriction is again a specified loop at P. Prefix preservation
makes the restriction of a power the power of the restriction.

In the next field let i be the first digit moved on zero, by c ≠ 0.
For every n ≥ 1 the choice of hⁿ(o) there has i initial zeros and
digit nc. In particular no two powers give the same route. After
finitely many steps the suffix following that digit is constant,
since the orbit leaves every exceptional prefix below i. Also the
last nonzero position and sign stabilize. The choices eventually avoid
all exceptional tokens of the one fixed join. Thus in one and the same
raw spelling the remaining route is constant. It has a finite display
by [display transport](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/release-balance.md#1-the-terms-and-the-paths)
and restriction inside the chosen wrappers. Prepending j old openings
and one field exhibiting the desired word now gives a uniform depth
bound. The block counts in that field may grow.

Write q(r) for the minimum k in a join P →* Z ⇐ᵏ P transporting o
on the right to r on the left, with parallel β rounds on the right.
Take L individual steps for j+1 prescribed nested openings. Then

    n |c|  ≤  q(hⁿ(o))  ≤  n K,

where K counts right rounds in any one join realizing h. The upper
bound follows by composing joins and projecting the bounded arms.

For the lower bound use **any** witness of cost k. Project those L
openings across its unbounded left path. This gives a path from
Bʲ⁺¹[P] to a join reached from the right P in at most N = k+L
rounds. Complete the right path to N [full waves](route-c-fibres.md#a-fixed-budget-gives-finitely-many-routes),
preserving transport. At each wave open the current old P once,
and in existing fields perform one front and back at each existing
stage, developing payloads and normalizing indices. This extends
full development since P has just its initial redex.

The first j matched old tokens allow restriction on the left down
to the literal last B[P]. In the right field the selected old token
follows zero digits. At each stage along it there are equally many
fronts and backs, say t of each with t ≤ N. Thus its position is
the centre child t among 2t children, or the root when t = 0.
Reading the **same** physical path from the left assigns digit t−m
with 0 ≤ m ≤ 2t. Past the terminal stage the digits are zero.
This gives |nc| ≤ k+L so far.

**Remove the overhead.** The witness itself induces a loop g with
g(o) = hⁿ(o). Its first changed digit is the same i, now with shift
nc. Its s-th power need not agree with hⁿˢ elsewhere, but it moves
this digit by snc after the same j fields. Composing the witness
costs at most sk on the right. Apply the preceding estimate to get
s n |c| ≤ sk+L for every positive s. Hence n |c| ≤ k. In particular
the bound on any first displacement is independent of both depths.

## Falsification control

At free p,q put A = λl v.B[l l v]. Use raw front t I A A K and
back t I A A I, with I identity and K first projection. Install the
generators as usual. Both X = A A K and Y = A A I open in two steps
to their own fields. A back on B[X] and front on B[Y] give identical
fields after release, with X at root and Y in the child. This is a
known merger with the full shift action. It omits the negative test.

Run `python3.12 -B experiments/route-c/slot_order.py`. Two reducers
replay that join. The discrete check covers 3,840 schedules of five
blocks up to identical intermediate states, 13,840 ordered same-shape
joins and 4,800 orbit positions. It does not check arbitrary β paths.
To exclude merger one still needs a constraint from the approvals,
for instance sublinear right cost for powers of some moving loop.
