# Can an outside operator keep an internal finite fixed set?

20 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7890046492)
· [Problem](../research/problem.md) · [Controls](../experiments/route-c/algebra.py)

**Ordinary claim.** Every nonempty numbered set with computably enumerable
equality and a total computable binary operation respecting equality embeds
in closed λβ with **ordinary application**. We can choose the embedding E
so that for *any* closed H, if even one E(i) is H-periodic, then

* H is constant on closed inputs and has exactly one periodic class, or
* a closed program injects all closed β-classes into the fixed classes of H.

The same alternative holds when H E(i) = E(j), with no return required.
Thus one can represent an internal operation fixing exactly n elements
(take the product ij = j on n elements). No replacement of
the operator can retain even one encoded solution at a finite count > 1.
This includes the internal λ-algebra of [§3 of Portfolio transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5ae8d8eafbba3331dc4e87191660d9aa61ee1917/notes/portfolio-transfer.md#3-exact-count-for-words).
That note handled words in the encoded operators. Here the outside
operator need not respect the representation at any other point.

## A normal implementation

Use the product of [Portfolio transfer §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5ae8d8eafbba3331dc4e87191660d9aa61ee1917/notes/portfolio-transfer.md#1-representing-a-binary-operation)
with the normal simultaneous generators of [Printed answers §§2–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5ae8d8eafbba3331dc4e87191660d9aa61ee1917/notes/printed-answers.md#2-syntax-and-realization).
All equations mean β alone. With Church pairs, distinct closed normal
tags a,c and a Church numeral n̄, write

    A(n) = ⟨n̄,a⟩,      C(p,q) = ⟨⟨p,q⟩,c⟩,      d(n) = J(A(n)),
    T(p) = w D p,      E(n) = T(d(n)).

D stands for five separate variables w f₀ f₁ g₀ g₁. Install the closed
tuple D* of the following five abstractions simultaneously. For r = 0,1
put b = 1−r. The index successor is s(k) = λu v.u(k u v). Use fresh binders.

    J(M) = λh.f₀ D h 0̄ (h M) (g₀ D h 0̄)
    w* = λD p x.w D (J(C(p,x)))
    fᵣ* = λD h k y z.fᵣ D h k (h Pᵣ) ((f_b D h s(k) y (g_b D h s(k))) z)
    gᵣ* = λD h k.(f_b D h s(k) (h Qᵣ) (g_b D h s(k))) (gᵣ D h k).

At even k print A(i),A(j) for equal names. At odd k print
C(d(i),T(d(j))),A(l) for products ij = l in the numbered set.
Use a total schedule of bounded trials, repeating every certified link
unboundedly with a fixed valid default of each type. Pᵣ,Qᵣ have these
literal forms, only the numeral fields requiring computations. Guard
every application in a numeral computation by k I I as in the cited
construction. At a numeral all those fields normalize to the prescribed
numerals. With k,D free the templates are normal, including nested J,T.
No occurrence of the closed tuple is required in its own definition.

After installation write Hₖ(M,V) = fᵣ* D* h k̄ (h M) V and Gₖ = gᵣ* D* h k̄
at parity r, and Bₖ(M) = Hₖ(M,Gₖ). At level k a forest is Hₖ(M,V),
where the tail V ends in Gₖ preceded by zero or more level k+1 forests
applied right-associatively. Its binder is h. The blocks are

    Hₖ(M,V) →* Hₖ(Pᵣ,Bₖ₊₁(M) V),         Gₖ →* Bₖ₊₁(Qᵣ) Gₖ,
    T(p) →* λx.T(J(C(p,x))).

Here print indices refer to the old level. The first two blocks realize
each link at that level by expanding opposite ends, and equality moves
back one level by expanding both fronts. Thus E respects equal names
and E(i) E(j) = E(l).

We use three finite comparison facts. Sizes count all syntax nodes.

1. Use the [unfinished forest comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5ae8d8eafbba3331dc4e87191660d9aa61ee1917/notes/printed-answers.md#3-balancing-an-unfinished-comparison)
   with raw print descriptions at all closed index spellings convertible to
   their numeral. Give the two prints at level k the same weight cₖ.
   The score is the sum of payload weights minus cₖ for each child added
   at a level k tail, over all levels. At a join of two forests at the
   same level scores agree if every payload comparison at a **smaller**
   join respects weights. No prior coherence on β-classes is required.

   Here is the induction on join size for open inputs. Compare fronts
   and tails separately, allowing fresh terminal variables of score zero.
   Each complete block preserves score. By head factorization the front
   stops have the same remaining arity, cycling from nine to one
   (five environment arguments plus h,k,y,z). At arity ≥ 2 compare the
   final wrapper and tail separately. The wrapper head h is rigid.
   At arity one compare the tails, then open the common operator binder
   at a fresh z. On each side its body comes from the first expansion
   above with z for V. Its score is precisely the old payload weight,
   since the new print offsets the new child. Apply induction at the
   strictly smaller body. Local h,z are fresh for all external names.

   At tails a variable only meets itself and two bases have score zero.
   Two applied children split componentwise since a front cannot reach
   a binder. Against an applied child a base must finish its seven steps
   (D,h,k), since earlier its immediate operator still reaches a binder.
   Split the result in the same way and subtract the common offset.
   All splits use proper subterms of the join.
2. A join of T(p),T(q) gives a smaller join of p,q, including for open
   states. At an application the last arguments still meet, by
   [head factorization](../research/claims/C019.md). At a binder
   compare the two bodies in the third block and induct on join size.
   The resulting smaller comparison of J labels forces a smaller join
   of C(p,x),C(q,x). Otherwise give only the first payload weight one.
   Neither payload can meet a print since x is fresh. Strip the pairs.
3. In a reduction of a forest to another finished forest every old
   payload has a reduct at a payload position. Indeed factor at the
   head. A finished front with nine arguments needs whole front blocks,
   each passing the old wrapper once. Compare the final wrapper and
   recurse into the tail. At an applied child the operator can never
   reach a binder so the two parts reduce separately. The base tail
   carries no old payload. This is the [finished forest argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5ae8d8eafbba3331dc4e87191660d9aa61ee1917/notes/finite-without-return.md#reading-a-finished-forest)
   with the above arities.

For reflection compare two d labels at unequal names with least join
size. Give each A and C print the basis vector of its answer in the
numbered set. A comparisons agree by normalization. A and C cannot
meet. A C comparison recovers smaller joins at both d fields, using
fact 2 at the second. These are d labels with numeral computations,
so minimize from the outset over all numeral spellings reducing to the
required numerals. Compatibility gives equal weights, contradicting
fact 1. Fact 2 now gives reflection for E.

## Reading every supplied argument

A **state** is a finished level-zero forest under its h binder. Its
payloads at every depth are A(n) or C(p,q) with p another state.
For now q may be arbitrary, avoiding the local h. All trees are finite.
A **display** is a variable, an abstraction over a display, or T(p)
where all second entries q throughout p are themselves displays.
A state so restricted is clean.

Every reduct of E(n) can continue to a display. One simultaneous step
on such a display advances every old T, front and base tail, also
advancing all old children, then normalizes the new indices and numeral
fields. This extends a complete development, since the only redexes
outside the children are the first generator applications. The new
prints are clean. Iterating overtakes every finite reduction by the
[parallel triangle](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5ae8d8eafbba3331dc4e87191660d9aa61ee1917/notes/finite-without-return.md#cofinal-finite-forests).
This also works for T of any clean state.

Consider a closed S of form

    λx₁…xᵣ.T(pᵣ),       pᵢ has a payload C(pᵢ₋₁,xᵢ) for each i > 0.       (*)

Find the indicated payload by following tail children in that state's
forest. Other second entries can be arbitrary. This includes T of a
state with r = 0.
After any supply of arguments S still exposes arbitrarily many binders.

**Prefix test.** No S applied to any arguments equals w* D*. Otherwise
supply a fresh z, then as many further fresh variables as needed to
consume the remaining binders in (*). On the left we get T of a state.
On the right we get T(z) with one wrapping p ↦ J(C(p,x)) for each
further variable x. Cancel T. No state equals z, by the binder. At each
wrapping the new C cannot meet a print since x is free. It cannot
meet a state payload since its first entry cannot equal any state by
induction. Score one on that C and zero elsewhere proves the exclusion.
This also excludes all shorter prefixes of w* D* by supplying the
omitted environment.

If S A₁…Aₖ **reduces to** a display, each Aᵢ reduces to a **proper
subdisplay**. Strip the target's initial binders by applying fresh
variables. The target cannot end in a variable. We now have a reduction
to a literal T(p). Every external argument must have been consumed
on the head path. Otherwise the operator of the last application
reduces to w* D*, violating the prefix test. Thus at least r arguments
were supplied, counting the fresh ones. After consuming them the head
path is at T of the state in (*) with the substitutions and a new
wrapping per excess argument. To reach the target application the
last state must reduce to p, as in fact 2. In detail, with N arguments
including the fresh variables, the state after the head steps has a
chain of payloads C(p′ᵢ₋₁,Aᵢ) for i = N,…,1. For i ≤ r take the
indicated payloads after substitution. For i > r take the new roots.
Starting at i = N, fact 3 gives a payload reduct in the target state.
It must be C(p″,q), with p′ᵢ₋₁ reducing to p″ and Aᵢ reducing to q,
by stripping the rigid pairs. Continue with the reduction to p″.
Each q lies strictly inside the target. The fresh variables used to
open its binders were chosen away from all original arguments.

## Recovering an open expression

If B(S) reduces to a display, B(v) with v free reduces to a display
allowing the extra form v D₁…Dₖ with children in the extended grammar.
It uses no extra free names apart from v and the target's free names.

Mark the input S. On outside steps copy, substitute or erase as usual.
Inside a mark ignore reductions. When a mark supplies a binder, absorb
the application, saving its argument with all marks restored. Thus
each surviving mark reads v A₁(v)…Aₖ(v) and its actual content is a
reduct of S A₁(S)…Aₖ(S). Later outside substitutions act on the saved
arguments too. This follows by substitution stability of reduction.
Restoration gives a reduct of B(v).

Each surviving mark must occupy a subdisplay. Indeed the only other
positions capable of unbounded binder exposure are prefixes of T,
already excluded. Generator and numeral interiors are normal. A front
or base prefix can be supplied its omitted arguments to give permanent
head divergence, and a tail application already diverges. Pairs,
their tags and variable spines have only finite binder depth.
For each mark use the preceding paragraph on supplied arguments,
then induct on **target size** for each Aᵢ(v) at its proper subdisplay.
Those reductions on saved arguments may be chosen anew. What decreased
is the target size, never necessarily the size of a saved argument.
If a mark was erased there is no obligation at that site. If all marks
were erased the restoration contains no v. We impose no affine use.
Fresh local binders cannot be captured since the actual Aᵢ(S) did
not have those names free. This proves the assertion, including the
free-name restriction.

Now suppose Hᵐ E(n) = E(n), m > 0. Take B(v) = Hᵐ v. Join at E(n)
and continue to a display. In restoring B, a mark covering the root
or a suffix under just the leading binders gives a head normal form
λx⃗.v U₁…Uₖ. Then H v itself has this kind of head normal form.
Indeed a bound head would persist under substitution for v, and an
infinite head run never reaching v would persist too. Every closed
Z with Z = λx.Z is H-fixed. For instance take Z(t) = N N t with
N = λu b x.u u b. At a least join for inequivalent parameters, an
application still compares t,u and a binder gives a smaller join of
the same terms. So this family is injective.

Otherwise B(v) has form (*) on every filling. In the target display
each leading binder came from a T block. Its indicated C persists by
fact 3, and restoration cannot disturb that chain since marks inside
states occur only within second entries and cannot cover a variable.
In particular the literal form (*) for B(Hᵐ⁻¹ E(n)) is a closed S
equal to Hᵐ⁻¹ E(n). Apply the open recovery **again**, this time to
H v at S, since H S = E(n). For H E(i) = E(j) simply use S = E(i)
and join at E(j) from the start. The same head case works. Otherwise we
have H v equal openly to a finite expression λx⃗.T(p) in the extended
grammar. With no v this is constant. It remains to handle any occurrence
of v there.

## Tags at arbitrary argument lists

Let K bound the arity of every v call, including nested calls. Expand
the final outer T by its block until the expression L(v) has more than
K leading binders. This adds no v calls and loses none. Put

    R = λu b.L(u u b),      Y(t) = R R (Ω t),      Ω = (λx.x x)(λx.x x).

Then Y(t) = L(Y(t)) = H(Y(t)). For inequivalent closed t,u compare two
display languages. On the left allow extra calls Y(t) D₁…Dₖ, k ≤ K,
recursively on left displays. On the right do the same with Y(u).
Colour a left display or state red if its description contains a call.
The right has no red. Include all raw prints as plain descriptions on
both sides, allowing their numeral fields convertible to the specified
numerals. Substitution of displays for free variables preserves this
grammar by structural induction. At an ordinary variable it inserts a
whole display. In a call it acts separately on the arguments without
changing the head or adding arguments. In a state it acts inside C
entries. There is no production applying a general display to another
one. Thus even nested substitutions preserve the bound K.

Writing L(v) = λx₁…xᵣ.T(p(v)), the first 2+k head steps on a call are

    R R (Ω t) D₁…Dₖ →* λxₖ₊₁…xᵣ.T(p(Y(t))[Dᵢ/xᵢ]ᵢ₌₁…ₖ).

Here r > K. These steps enter no child. The resulting syntax contains
a Y(t) call since substitution for the xᵢ cannot remove a call already
in p. We use this particular head prefix by factorization, without
asserting that arbitrary reductions stay in the grammar.

Minimize common reduct size over a red left display against any right
display, or a red left state against any right state.

* For states give weight one to red C payloads on the left, zero
  elsewhere. Prints have weight zero. A conflicting C comparison at
  smaller size would give a smaller conflict in an entry by stripping
  pairs. Plain payloads on the left can equally be read on the right.
  Fact 1 contradicts the positive score.
* A binder endpoint of displays allows stripping one common binder.
  A call first consumes its external arguments by head factorization,
  leaving the indicated initial binders of L. A T first opens by its
  block. In all cases the resulting bodies give a smaller conflict.
  Variables alone cannot give a conflict.
* At an application endpoint two T sources give a smaller state
  comparison by fact 2. A call with no arguments still ends in Ω t
  or Ω u up to reduction. These cannot meet each other by cancellation
  at Ω, nor a state or display, each a variable or admitting a binder.
  A call with arguments must still retain its last operand because
  consuming it exposes a literal binder. Two such calls thus give a
  smaller conflict at their operators. Against T the call's operator
  would equal w* D*. It equals (*) with some arguments, by unfolding
  Y once. Indeed L's designated chain persists after filling v in the
  other second entries. The prefix test excludes this case.

This proves the injection for the original H. In the constant case
every periodic point equals the one output, which is itself fixed.

**Scope.** A finite counterexample must have every periodic class
outside these codes. Even representing the entire closed term algebra
does not put an arbitrary original fixed point there while preserving
the global count. That transfer, or an argument independent of the
display hypothesis, remains open.

Run `python3.12 -B experiments/route-c/algebra.py`. Two reducers check
the five-generator nine/seven blocks, transport of a product link
through the preceding reflexive level, the pending final binder and
324 intermediate positions (seed 151), plus nested calls at two tags.
The earlier three-generator control used seven/five blocks. The first nested
test captured the tag with the wrapper binder. Using a fresh name
restored the displayed call. The six partial prefixes can all be completed
to a code. Infinite binder depth by itself would therefore be an
invalid position test. These controls do not check the unbounded proof.
