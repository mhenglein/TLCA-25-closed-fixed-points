# What repeated comparisons actually cost

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7901230681) · [Tests](../experiments/route-c/shift_rate.py) · [Problem](../research/problem.md)

**Stop the proposed sublinear test.** For the [serial list](route-c-perfect.md),
even on an actual approval with a displayed route, the asymptotic
cost of moving that route repeatedly is determined by its first
displacement. The additive bound may depend on the approval. The
same rates occur with the [unfiltered merger](route-c-slot-order.md#falsification-control).
This ordinary argument does not show that the serial list merges.

## The rate for a whole field

Use [signed slots](route-c-slot-order.md#exact-action). A comparison
B[x] →* Z ←* B[x] acts **right to left** on the first choice by
a table g. At input prefix u it adds c(u) to the next integer digit.
Only finitely many entries are nonzero. The empty prefix is allowed.
Take x = P or T and any realizable table. Define

    D(c) = max(c, −2c),       R(g) = max { D(c(u)) | g(u) = u }.

The empty maximum is zero. For n ≥ 1 let Q(n) be the least number
of right parallel rounds realizing the entire table gⁿ, allowing
unlimited left work. Then for some finite C independent of n,

    n R(g) ≤ Q(n) ≤ n R(g) + C.                                      (1)

For example a shift by 7 under a fixed child and a shift by −5
under another fixed child give rate 10. A shift by 1000 below either
moving digit can affect C but contributes zero to the rate.

## Two rounds at once

The literal front starts f f g a t w v. Its body after all six
heads has another such stage and a new first child. The terminal
starts g f g a t and after four heads appends a child followed
by another such terminal. Both generators are normal.

From a finished field with normalized exterior indices take **two**
successive full developments, then finish only the started exterior
blocks and normalize exterior indices. At each stage this adds at
most two fronts and one back, including stages born during the pair.

Indeed the first development starts just f f and g f outside old
payloads. In the front body after substituting p = f, the next
stage and its child both have f f, so the second development can
start both. The terminal body after p = f has a child with f f,
but the continuing terminal starts with the still bound q in
q f q a t. Substitution of g for q first becomes possible in the
second development. Thus no next back can start in it. The new
child terminals in both bodies also have head q. Finish the remaining
supplies from outside in. These pass the old wrapper and tail once,
and do not contract a newly available block. Work inside prints stays
inside their wrappers. This is the [wave argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/repeated-residuals.md#3-two-ways-to-finish-a-field)
with the second development taken before completing the first wave.

For any right arm of k rounds use ⌈k/2⌉ such pairs. The parallel
triangle extends its first two rounds to the prescribed pair.
Project the rest across this extension, retaining their round bound,
and repeat. Pad a last odd round by an idle round. Continue the
left arm to this same endpoint. The squares preserve transport.
At any matched stage the shift is right fronts minus left fronts.
It is also left backs minus right backs by equal child counts.
Thus D of each shift is ≤ 2⌈k/2⌉. This covers all nonzero entries
since common further expansions add zero shifts.

At a fixed prefix the shift in gⁿ is n c(u). Compose the same
witness s times using residual squares, with right cost at most sk.
Then sn R(g) ≤ sk+1 for every s, proving the lower bound.

## Building many copies in parallel

At one stage m fronts take **m+5** rounds for m positive. Fire
f f in the continuing stage successively under the waiting binders.
After each first supply the next f f is already there. Then supply
all q binders in a single inside-first parallel development, all a
in the next, then t, w and v in three more. Each inner application
already has the required argument even when it is an outer variable.
Substitution gives the serial result. For b positive backs use **2b+2**
rounds. Supply p and q successively down the continuing terminal
under the waiting a,t binders. Finish all a and then all t together.
The front expansion and work in the original terminal are disjoint,
with the latter passed once into the resulting tail.

Here is how to realize the table without paying separately for each
of its entries. The prefixes fixed by g down to a first nonzero
shift use only boundedly many relevant children. Expose these
identically on the two sides. At each first moving digit with
shift c ≠ 0 use the following counts, with a fixed margin M.

    right fronts = M + max(nc,0)       left fronts = M + max(−nc,0)
    right backs  = M + max(−nc,0)      left backs  = M + max(nc,0)

These stages lie in disjoint subtrees. The right cost so far is at
most n R(g) plus a constant. Zero shifts off this finite part
need no separate installation.

To check the margin let A bound absolute digits in the finite
support and let B be the sum of absolute shifts. Below a first
movement, each prefix visits each support entry at most once,
since its moving digit advances by c. Thus every deeper digit
changes by at most B over any number of iterations. For any deeper
entry contributing to gⁿ, the original moving digit is a−jc for
some |a| ≤ A and 0 ≤ j < n. This lies in the right child interval
above with M > A+1. All subsequent relevant input digits have
absolute value ≤ A+B. At boundedly many further depths, expose
these children in every affected subtree, using the same count
formula with the actual deeper net shift and margin > A+B+1.
All these counts are bounded. At each depth the work is parallel.
This realizes the table, including all zeros outside the support.

Normalize the indices and join corresponding payloads independently.
At the bounded stage depths only finitely many pairs of spellings
occur, using normalized indices before generating prints. Each pair
represents T, except possibly the two matched old P tokens when
P differs from T. In that case the zero word must be fixed. Hence
a fixed bound on right work suffices simultaneously. This proves (1).

## Following an actual display

Let h be a loop at P moving its all-old route o. At the first
different field, let c be the first nonzero digit of h(o). Write
q for minimum right rounds transporting o to a specified route.
Then

    n D(c) ≤ q(hⁿ(o)) ≤ n D(c) + O(1).                               (2)

For the lower bound project the fixed number of prescribed openings
through the differing field as in [the original bound](route-c-slot-order.md#powers-of-one-specified-loop).
Use the paired waves **in that field**. In detail, open through the
same depth on both sources before comparing, by projecting the left
opening path across the left arm. Its residual adds at most its
length to right cost. Now project the enlarged right arm across
the right opening path, keeping this bound. Apply paired waves
simultaneously in the opened fields on the right. The old payloads
are permanent, so the developments on inner fields take place
independently. Restrict down the shared old tokens on both sides. The displacement nc is bounded
as above. Power each competing witness itself to remove the constant.

For the upper bound the [orbit calculation](route-c-slot-order.md#powers-of-one-specified-loop)
gives, for all large n, one word with initial zeros, digit nc,
a fixed suffix and a fixed displayed continuation in the same raw
spelling. Expose the common zero path identically. Use the counts
above at the moving digit to send the right zero to nc on the left.
At each remaining nonzero suffix digit use the analogous bounded
shift along that path. At its end join P to the chosen raw with
the required continuation by [realizing its display](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/route-discrepancy.md#1-which-comparisons).
The merger follows already from movement. All other joins cost a
bounded amount in parallel as in (1).

Finally take any approved x with a display r. Use one fixed join
from P carrying o to r. Conjugate any loop at x moving r by that
join. The minimum right cost from P to the successive images of r
differs from (2) by at most a constant, by composing with the join
in either direction. In particular the negative trial's prefix map
L has Lr ≠ r. Realizing both displays gives a loop taking r to Lr.
Equation (2) concerns powers of this loop, **not** iterates of L,
which adds a field. The remaining question is about the transfers
through approvals themselves. The sublinear prediction for these
loops fails in both directions of motion.

Run `python3.12 -B experiments/route-c/shift_rate.py`. Two reducers
check 16 pipelines through eight blocks. The finite check covers
731 tables through 12 powers. It checks the support bounds, not the
infinite argument or the approval programs.
