# Escape from the minimum despite exact continuation charts

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7909963027) · [Test](../experiments/route-c/escape.py) · [Problem](../research/problem.md)

**Countermodel to a depth argument.** One repeated instruction, one
padding and five exit letters suffice for a nonrepeating itinerary
from a global minimum. Every display admits the [whole subtree](route-c-late.md)
with **zero** error and [exact late agreement](route-c-tail-agreement.md).
Even with unbounded signed letters there are finitely many low states
at each bound. This repairs the failed [periodic model](route-c-itinerary.md).
Here the actual exit letters themselves are not eventually periodic.

This is an abstract tree. It tests the numerical consequences of
[the new estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7909735335)
at the supplied block and the later exit. It supplies no β arms,
binder histories, right depths of actual terms or negative certificates.
There is just one raw destination. Q001 stays open.

## Routes and the old choice

Routes are streams of integer pairs, displayed iff eventually zero.
Write o for all zeros, |s| for one past the last nonzero (zero at o),
e=(1,0). Count positions from zero. Use

    N=96,  M=N+10=106,  K=148,  L=K+2+M=256,  D=12L,  h=D+M.

Here M counts literal layers, K controls the split. Neither denotes a
trial bound. Each nonzero choice consumes its letter and goes to raw
R, the M-pad over X. A zero consumes one pad layer, or loops at P or
the default S, leaving the tail alone. Exclude o at S. At X a zero
consumes the letter then applies this one fixed bijection V to the tail.

* If the first K letters are zero, add e at position K.
* If the first nonzero is at K−1 and is enabled, apply C below to
  the suffix after it. Enabled means (1,b) with 0 ≤ b ≤ 4.
* Otherwise do nothing.

These cases are invariant in both directions. Each changed letter is
translated by a function of earlier letters. Hence common prefixes and
signed differences at the first split are preserved. The next exit at
X is within |s|+K+1 old choices on any displayed s. A nonzero within
the first K advances until exit. Otherwise the only way to keep this
window empty is to cancel the added e with another literal −e.
So the infinite old route at X is not displayed.

### Two writes after a recognized prefix

Define c(1)=1. For powers p of two from 2 onwards set c(p)=2 and
c(3p/2)=3. Elsewhere c=4. In the suffix after the enabled letter use
cells i=1,2,… at distances iL from it. Read one of these prefixes.

* For n=0 require cell 1 zero.
* For n≥1 require cells 1 through n+1 to be (0,c(n)),…,(0,c(2n)).

The tests are disjoint. In [n,2n] there are at least two marks of
colour below 4. For n≥2 use the next power and the intervening
halfway mark on either side as appropriate. The first mark's colour
times its distance to the second gives its absolute index, even at
1. Its cell number therefore determines n. Only a finite prefix
needs to be read on a displayed input.

On a hit add c(2n+j) to the second component of cell n+1+j for
j=1,2, **only if** every earlier letter of the original suffix has
first component zero and second component of absolute value ≤4.
On a miss do nothing. Invert from left to right with the restored
prefix. No write can change the recognizing prefix. In either
direction |s| changes by at most 3L, since for n positive the last
recognizing cell is nonzero. No write goes past a nonzero first
component. In particular these maps fix all further letters beyond
a gap of more than 3L zeros. This last assertion means a gap from
the end of the earlier finite data, measured from the enabled letter
if those data are empty.

## Depth on every displayed input

Use state letters also for depth functions. Put P(o)=0, X(o)=D and
f(o)=D−K−1 for an auxiliary function f. Use the ordinary charge 1
at every pad, S and nonempty P step. Thus R(o)=h and for z nonzero

    P(0ʲ z u) = S(0ʲ z u) = j+1+R(u).

Set f(−e u)=1+f(u), and f=P on other nonempty streams. Set

    X(0^(K+1) u) = K+1+f(u).

For X(0ʲ z u) with j ≤ K and z nonzero use P unless z is enabled.
For enabled z let v=u at j=K and v=C⁻¹u otherwise. Write

    Gₑ(o)=D−K−1,     Gₑ(v)=P(v) for v≠o,     G_z(v)=R(v) for z≠e.
    X(0ʲ z u) = j+1 + floor((j G_z(v) + (K−j) R(u))/K).               (1)

Do not evaluate terms with zero coefficient. This terminates by the
number of nonzero first components, then remaining length, expanding
a pad or P directly to the next suffix. A call of C⁻¹ spends an
enabled letter and changes no first component.

All X prices are ≥ D and raw prices ≥ h by induction. In (1)
interpolate between K+1+G_z(v) and 1+R(u). At j=K the second endpoint
can be ignored. Equality at X requires o or j≥K−1 in (1), since
(1+M)·2/K > 1. In the long zero case f(u)>f(o) for u≠o.
Thus every minimum follows even a supplied block of K−1 choices,
then splits before its depth. The default minimum is 1+h.

For any of X,R,f and nonempty P, depth on s is between

    |s|+D−K−1−3L     and     |s|+h+3L.                                 (2)

Follow either branch of each average, writing it as a floor of a
convex combination of integer totals. Projection to either extreme
bounds the result without rounding loss. Each consumed letter costs
one. Padding on the empty suffix contributes at most h including X.
Only the **last** nonzero first component can change total length
on this calculation. Earlier changes end at or before the next such
component, which stays nonzero. The last change costs at most 3L.

Consequently for every old step at X

    |X(0s) − 1 − X(Vs)| ≤ 32.                                           (3)

Indeed at j=1,…,K adjacent instances of (1) use the same endpoints
G_z(v),R(Cv). By (2) their difference is ≤ M+K+1+9L, giving a rounded
increment ≤ 32. At a translation after K zeros write s=0ᴷ u.
For u beginning with −e use f(−e w)=1+f(w). For u beginning with
zero but nonempty use f(0w)=1+P(w) and the j=K case with z=e.
Any other first letter translates to a nonzero different from e,
costing the ordinary price. At o both depths are D. These cases
also explain the special cancellation clause in f.

Thus the two directed depth allowances can both be 32, with N ≥ 2·32.
At the common child on an old step use max(X(Vs),X(0s)−1), charging
one for the enclosing field. The other children use ordinary prices.
This gives the two nonnegative increases bounded by 32 on the entire
tree. No contraction implementing this maximum is asserted.

## All continuations and low visits

At depth j ≥ d(s) take the literal first j data letters of s and
append any continuation u. This is the chart. For u≠o displayed the
new depth is exactly j+P(u). Indeed by (2) there is a gap of over
7L after the original data. In computing the new price, writes
before the last original nonzero first component cannot pass it.
The last such operation can extend the original data by at most 3L
and cannot reach u, since recognition needs consecutive occupied
cells, apart from the bounded n=0 test. After this, on **each**
branch there are enough zeros to consume any pad, take K+1 zeros at
X and use f=P on the next zero. P charges all leading zeros. Earlier
charges add exactly the number of letters consumed, so all averages
give the same answer. At o of P the assertion holds directly.

Thus every departure at i≥d(s) costs at least i+1+h, with equality
available in every other child. The charts work on all streams as
prefix bijections. On an old step the late suffix is literally
unchanged by V and its inverse by the gap. This proves exact chart
agreement through any chain whenever the cuts are late at each
step. It includes the maximum threshold of the linked result by (3).
The model does not permit the earlier logarithmic drift.

For the [low visit test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/return-across-prints.md#4-counting-bounded-visits),
suppose a displayed X stream of depth d has a component of absolute
value > 8+4d at position i. Then i<d by (2). In the price calculation
this letter forces an ordinary exit with raw suffix untouched on
every branch. Each previous inverse changes it by at most four, and
none can write beyond it, even testing the restored earlier letters.
Thus d=i+1+R(suffix). The actual route also consumes it as a nonzero
exit with exactly this suffix. From R the next completed pad reaches
X at depth ≤ R(suffix)−M by unit charges, even if restarted. So a
smaller N+depth occurs within i+1 transfers. A low state therefore
has bounded digits and bounded support, giving an effective finite
count at each bound.

## The escaping sequence

Start at X on o. Each visit takes K+1 old choices, exits, then
takes M zeros. At visit n≥1 the only possible nonzero letters are at
positions K+1+iL. Cell i=0 has second component zero for n=1 and
c(n−1) subsequently. Cells 1 through n+1 carry c(n),…,c(2n).
All first components are zero. Indeed the first old step adds e at
the future exit. The next applies C, writing c(2n+1),c(2n+2), also
at n=0. All remaining old steps simply shift. Consuming L letters
moves old cell 1 to cell 0. This proves the description by induction.

For n≥1 the depth is h+K+2+(n+1)L by the long zero clause and the
ordinary charges on letters with zero first component. The first
rise is 768 and every later rise 256. The exit letters do not become
periodic since marks occur infinitely often with unbounded gaps.
Even the largest required increase from early alternative depth
d−K−2 to raw depth d′+M is 1024, below 32(K+1). The numerical
right-depth inequality can allow it with a single late endpoint
bound 1024. The small block test alone gives no such upper bound
at this later split. Whether **actual repeated squares** can implement
this dependence on a growing prefix is left open.

Run `python3.12 -B experiments/route-c/escape.py`. The control omitting
inverse transport in (1) breaks (3) already at 0ᴷ e o. Tests cover
prefix recognition, cancellations, large letters, late changes and
24 transfers against the direct formula. They do not model residuals.
