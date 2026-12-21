# A fixed β comparison doubles the excess over the decoded length

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7910551144) · [Checks](../experiments/route-c/doubling.py) · [Problem](../research/problem.md)

Use the unchanged [tagged single list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
with all negative trials. There is one closed input x with this property.
Take **any** address j approving x, with ℓ literal fields in its decoded
front including the initial ten. There is another valid negative trial
Qⱼ for the very same x. Its comparison followed through the actual raw
front j and its decoder sends routes at x by

    rₙ  ↦  r_(2n−ℓ)       after n indicated choices, for 2n ≥ ℓ.        (1)

The rₙ are distinct. On a merger they can all be displayed with least
depth 3n plus one constant. Without assuming merger there is also a
version on infinite routes with no display.

Thus **if the comparison can be chosen afresh at the decoded input**,
one fixed choice Qⱼ gives both a cycle and a nonperiodic escape, using
ordinary β paths. This tests the same question as the
[abstract tree](route-c-escape.md) but with growing runs of indicated
choices. Under the [prescribed rule](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/return-across-prints.md#2-getting-back-to-a-specified-raw-print)
the arriving address j dictates the next comparison. We give arbitrarily
long finite growing runs under that rule below. The construction does
not supply an infinite prescribed displayed itinerary or settle Q001.

## The same register at two levels

Write B[y] for one literal field. Write C(u,v) for B[v] after one
front at the root, replacing its new print by u. Use the actual
successor index, or normalize it on both sides. The root wrapper
contains u and its first child contains v. Call the latter choice old.
Use Ω=(λx.x x)(λx.x x) and put

    R = λr y h.C(y, r r B²[y] h),           X(y) = R R y Ω,
    T = X(S),                               x = X(T).

Three heads give X(y) →* C(y,X(B²[y])). In particular T is fixed.
On B[T] take a front, join its print with S and in the old T open
the register S twice. This works since every raw print represents S
by the positive links of the list. The old restriction operates
only on the register. This is a negative trial, so T =β S.
By congruence x =β T. The same trial shape works on x using a join
of T with B²[T] inside the old call. Thus x has an approval before
any use of (1).

Here and below the negative check uses the [controller argument](route-c-directions.md#three-submissions-in-order).
More explicitly, on the X arm take the three heads first, allow more
exterior blocks carrying the old slot, and reduce only the argument
inside its recursive call. On the other arm the old restriction also
works only inside this argument. In each repeated square an earlier
argument reduction projects into the two copies after the heads,
inside B² in the recursive copy. Join the argument paths there by
labelled confluence. Work on the other copy, and additional exterior
blocks, leaves this wrapper whole. Thus the same form suffices
inductively. At the early cuts retain the recursive call with any
pending argument work in the remaining path. The carried wrapper
is the one already present at the three heads. At all such calls
the last Ω cannot reach the normal final Q of P before the field
binder, which subsequently persists. This supplies every finite
negative walk demanded after computing the bound. The argument
does not require the register to have a normal form.

## Two transports

Use the [labelled transport rules](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/meeting-prefix.md#2-finite-data-and-repeated-choices).
An equality below specifies a zigzag. Replace it by a join via
residual squares with the same transport. At a paired wrapper one
can prescribe the two payload paths independently of all other
wrappers. Write p for choosing old in a literal B, o for choosing
old at the three heads of X and e for taking its root payload.
These are local choices, not a single coordinate system on classes.

Choose a route v at S and conversions S to Bᵐ[S] sending v to pᵐv.
For the unconditional version take the infinite old route of S
and its usual openings. It cannot be displayed since each such
choice costs one display level. On merger take any fixed conversion
S to P, pull back its canonical route to v, open P m times, then
reverse the conversion at the terminal. This v is displayed by
transport. Only m=4 and m=2ℓ will be needed.

1. From B²[T] to T use two layers. On T open twice down the old
   choices, reaching X(B⁴[S]). On B²[T] take one front per layer
   to match those fields. Join the side payloads, all equal to S.
   In the bottom T=X(S) use the chosen m=4 conversion inside X.
   Thus the two p choices become two o choices, and at the bottom
   the change is solely S to B⁴[S] inside the register.
2. From T to B^ℓ[x] use ℓ layers in the opposite direction. Opening
   T ℓ times yields X(B^(2ℓ)[S]). Match o to p as above and change
   B^(2ℓ)[S] to T inside the last X. For this change first reverse
   the m=2ℓ conversion, then send v on S to e v on T. Indeed open
   S once and take a back, leaving S in the root. Open T by its
   heads. The two roots have the same literal payload S, left
   untouched. The two child payloads are equal to S and can be joined.

At every use the arm under X acts inside its argument only. In
particular, applying it before unveiling b old choices has the same
effect on the next exit as applying it under the 2b accumulated B
layers there. This is substitution through the heads, with the
unselected copies independent. It does not identify arbitrary paths
on equal terms.

## Installing the two arms of Qⱼ

At x take the three heads. At B[x] take a front. Match the old
X(B²[T]) to X(T) by transport 1 inside X. At the other wrapper
we want T facing the raw front at **j**, not necessarily zero.

Initially T faces front zero. To advance from i to i+1, take a front
at that wrapper's stage on both sides. In the new first child take
a back on the T side and a front opposite it. Now T faces front
i+1, while the displaced front i faces back i+1. Join those two
prints independently. The identical fresh root prints match. Keep
the original old choice intact, even when it moves to a later child.
This finite construction retains the actual birth and path of j.

Decode that print to B^ℓ[x] and use transport 2 to join it with T.
Reading the transfer backwards over the print arm and then through
its prescribed decoding cancels that very decoding. Hence the
transport on T is exactly 2. This completes one fixed pair of
arms, independent of all run lengths. Its old restrictions still
have the negative form above. It uses j only **after** j is known.

## Read the two counters

At x use the routes

    A(a,b) = oᵃ e p^(2a) oᵇ e p^(2b) v,             rₙ = A(n,0).

These are literal openings of the two X calls. Their prefixes are
distinct at the first differing exit. For a displayed v their least
depth is 3(a+b)+2+d(v). Indeed the three heads can be taken first
in a positive display by weak head exchange. The preceding stops
cannot give literal P. Each designated wrapper exists there, so
[early descent](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/return-across-prints.md#two-projection-details)
removes one choice without loss on the specified route, as does each
literal p. The converse prepends those exposures. This also excludes
a display if v has none.

* If a>0, take one indicated choice. There are a−1 more before the
  first exit. In its 2a layers the first 2(a−1) are unaffected.
  Transport 1 turns the remaining two into o o. Under the b further
  old choices its register change adds four p choices at v.
  The result is A(a−1,b+2).
* At A(0,b) take the front. For b≥ℓ, transport 2 makes the first ℓ
  inner o choices the exact decoded layers. In the remaining b−ℓ
  choices, the register change replaces p^(2ℓ)v by e v after the
  unchanged 2(b−ℓ) layers. Finishing the decoder visit leaves A(b−ℓ,0).

This proves (1). At n=ℓ the route returns. At n>ℓ the excess n−ℓ
doubles indefinitely if Qⱼ is used again. The growth does not require
a new comparison on each repetition.

**What holds with the stored comparisons.** Start with j₀ approving
x. Having jᵢ, take a later address jᵢ₊₁ approving x with Q at jᵢ
as its submitted comparison. Exhaustive scheduling with repetitions
suffices. For any finite length start at its last address with n
larger than all the decoded lengths in the chain. Each actual
transfer to the preceding address strictly increases n. This gives
arbitrarily long finite growing runs, displayed on merger. There is
no infinite decreasing sequence of these addresses. In particular
a proof of separation by bounding all runs independently of their
starting address and depth would itself need to rule out the merger.
Nothing above installs Qⱼ at its own target j.

Run `python3.12 -B experiments/route-c/doubling.py`. Two reducers
check controller heads and copying, and opposite blocks through
address five with dummy prints. At each new child the matching
back has the **next** index, so the two dummy prints must be reduced
separately. A word check independently tests the counter formulas,
including equality at the padding boundary. The checks omit the
installed printer, the negative walk and the merger hypothesis.
