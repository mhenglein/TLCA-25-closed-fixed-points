# Tag dynamics on complete histories of the original operator

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7915910526) · [Problem](../research/problem.md) · [Finite tests](../experiments/route-c/interleaving.py)

**Ordinary argument in pure λβ.** Take any closed F fixing a finite
list A of at least two distinct classes. No injectivity, change of F
or exhaustion is assumed. The question is whether recurrence of
an auxiliary map inside actual F histories forces an F return.
We can realize every update below at once. If some input never
settles, even a one-step time difference between any two of the
resulting points can be forbidden. This leaves the fixed count open.

## One family for all updates

There are computably given closed Tᵢ, i ≥ 0, with

    Tᵢ x = F(Tᵢ₊₁ x)                  even at free x.                   (1)

For any closed update N, write

    Sᵢ = λc r.Tᵢ (r (N c) r),       Xᵢ(t) = Sᵢ t Sᵢ.
    Xᵢ(t) = Tᵢ(Xᵢ(N t)).                                               (2)

The tag t is an arbitrary closed term. For fixed N and i,

    Xᵢ(t) = Xᵢ(u)    iff    Nᵏ t = Nᵏ u for some k ≥ 0.                 (3)

More strongly, take any i,j and any closed L,R, even selected after
seeing the points, such that L fixes a and R fixes b for distinct
a,b in A. Then

    L(Xᵢ(t)) = R(Xⱼ(u))   implies   Nᵏ t = Nᵏ u for some k ≥ 0.         (4)

Thus for N = I there is a closed injection of **all** closed classes
into Fix(Tᵢ) at every level. For any m ≥ 1 take N on pairs of a label
and one of m selectors to preserve the label and rotate the selector.
Use λz.⟨π₁ z,(π₂ z) e₁ … eₘ⟩ with e₁,…,eₘ the next selectors in cyclic
order. Equations (2) and (3) give exact m-cycles of Tᵢ running in
reverse order, one for each label. Different phases never meet under
the same number of updates, even though their orbits coincide.
By (1) each Xᵢ(t) starts a computable F history, taking at depth h
the term Tᵢ₊ₕ(Xᵢ(N t)). Keeping the operand unchanged here matters.

## The cut at one waiting program

Use the [clean wait construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4f9aaa943be0457a0506cbb8a127c3870ead2dc8/notes/binder-return.md#a-waiting-program-with-a-specified-failure-path)
and [adjacent tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4f9aaa943be0457a0506cbb8a127c3870ead2dc8/notes/diagonal-chains.md#1-the-two-adjacent-tests).
For each ordered a ≠ b in A choose a closed p admitting no closed D with

    D a p = a,        D p b = b.                                       (5)

To recall why p exists, otherwise the reversed pair also works at
every pin by transposition. Two waits t,s jointly search for U,V
with U a t = a, U t b = b, V b s = b, V s a = a. On success write
H = U t, J = V s, x = Y(λz.U a (J z)), y = Y(λz.H (V b z))
with the same fixed point combinator Y. Reply t = J x, s = y.
The search must succeed. Then x = a and y = b, so t = a and s = b.
The two bodies under Y agree by congruence, contradicting a ≠ b.
Choosing finitely many failed pins need not be uniform in A.

Write K v = λw.v. Use closed waits Wₛ and set Tₛ = λx.Wₛ x.
A wait can return a closed term up to β. A permanent wait has
no abstraction reduct and every reduct reduces further to a stage
with no proper closed subterm lacking an abstraction reduct.
These are exactly the properties of the cited construction.
A numerical recursion theorem supplies the texts of the waits for
the instructions on those same texts. Computing syntax runs no wait.

At slot s schedule one finite proposed certificate of the premises
of (4), including the equality, i,j ≤ s and both fixedness proofs.
Use all proof codes with padding so each is tried. Invalid slots
return λx.F(Tₛ₊₁ x) ordinarily. In a valid slot race proofs of the
conclusion of (4) against proofs that some closed E satisfies

    E (K a) Wₛ = a,       E Wₛ (K b) = b.                              (6)

The first gives the ordinary return. On the second return K p,
impossible by (5) with D v w = E (K v) (K w). Use a fixed tie rule.
We will add other disjoint types of slots below.

Suppose s is the first permanent wait and put W = Wₛ. By the
earlier returns, Tᵢ z = F^(s−i)(W z) openly for i ≤ s. Thus in
the certified equality we may replace **both copies** of each Sᵢ by

    B_d = λc r.Fᵈ(W (r (N c) r)),       d = s−i,

and similarly at j. Define P_d(t) = B_d t B_d, writing the iterate
as a literal nesting, including zero. We now have a common reduct of
L(P_d(t)) and R(P_e(u)) with e = s−j. At this permanent wait (6)
is impossible, and the two tags never meet synchronously.

## Descent on the original common reduct

Minimize node count of the common reduct over these comparisons,
allowing new tags that never meet, and allowing identity instead of
either observer. Keep the same W,N,d,e,a,b. Mark **only W in the
first half** B_d of each call, and likewise on the other side.

**Tracking one side.** Give the indicated W a box. A step inside
a box changes only its closed contents, always a reduct of W.
In any other redex copy boxes by ordinary substitution, including
zero copies for a discarded argument. A redex cannot use a box
as its lambda since W has no abstraction reduct. Unboxed occurrences
are never selected, even if they have identical text. Replacing all
boxes by a fresh y therefore replays the path, skipping the internal
steps. Indeed for an outside contraction replacement commutes with
P[v:=Q] by induction on P. At a box both sides give y since the
contents are closed and v is fresh for y. At v both sides give the
modified Q, and the application and fresh binder cases are recursive.
This argument needs no closure of the expression to which W is
applied. See also [the open replay argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4f9aaa943be0457a0506cbb8a127c3870ead2dc8/notes/separated-products.md#1-a-test-with-more-than-two-calls).

For each surviving box maintain the following data independently.
Primes indicate arbitrary reducts. Bound names are kept fresh.

    enclosing pending application           operand immediately after box
    ((λc.λr.P) t′) B_d′                    r V r,   N c →* V
    (λr.P) B_d′                            r V r,   N t →* V
    none required                          any reduct of B_d (N t) B_d

In the first two rows the box is inside P, and r and any c in the
operand refer to exactly those indicated binders. This holds initially.
For the induction, the application of the box to the operand cannot
contract. A step inside the operand preserves its row by reduction.
In the first two rows its head r cannot change by such a step.
A redex strictly inside P but around the application can copy it
or erase it. No substitution by such a redex changes the operand,
whose only possible free names are the displayed outer binders.
A step in t′ or B_d′ on the pending spine keeps the same row.
An exterior redex around the pending application may copy or erase
that entire closed application. Its two binders remain paired
with their arguments until consumed, since no other redex crosses
the spine. Consuming c substitutes t′ in V, giving a reduct of N t
by substitution into the path N c →* V followed by reduction of t.
Consuming r then gives B_d′ V B_d′, a reduct of B_d (N t) B_d.
From then on the boxed call is closed, so every enclosing substitution
leaves each surviving copy unchanged. Steps disjoint from a copy
need no update. This covers arbitrary reductions in the F copies
and in the observer, with no bound on how many boxes survive.

There must be a coincidence of opposite marks at this very endpoint.
Otherwise take the union of the two sets of box positions in
the common syntax. Keep the positions having no strict ancestor in
this union. They are pairwise disjoint and each has just one colour.
Choose a reduction to a clean stage inside each such position.
Append the **same sequence of ordinary contractions** to both paths,
one position at a time. No contraction goes above a chosen position.
For its own colour the whole position remains boxed, changing only
its contents. For the other colour every box outside that subtree
stays at its position. Every box strictly inside starts with its
immediate application inside too, possibly at the chosen root.
That application cannot contract. By the one-sided induction every
surviving copy retains the application inside the chosen subtree.
It therefore occupies a proper position in a clean stage, impossible
for a closed reduct of W. No inside copy can escape its subtree.
This accounts also for steps which consume a pending binder of the
other colour. The induction updates its row independently.

Thus exactly the chosen boxes survive. Pending applications of
opposite colours can still overlap. Only the **boxes** are replaced
by y and z respectively. Abstract both variables to get E.
For example replay the first path with y, including the appended
steps. At the second colour's positions this gives the actual clean
stages. E y W reaches that same term by reducing W independently
at those positions, which are disjoint from all y replacements.
The symmetric replay gives E W z.
Replacing the first W by K a in the initial
call makes its value Fᵈ a = a independently of the unmarked second
half. The observer fixes a. The other path gives b in the same way.
This is (6). The advance is only a contradiction in the disjoint case.
No size bound on the advanced endpoint is being used.

At an actual coincidence read the common immediate argument.
Track how many of the two supplied binders of the first half have
been consumed along this particular copy.

* Before consuming r, the operand has form r V r, with the same bound
  r at both sites. It cannot meet a closed operand. The occurrence
  points to the exact binder of r in the common syntax. Before c is
  consumed the parent of that binder is λc, itself still applied to
  a reduct of the original tag. After c is consumed the parent is
  the application supplying the second half. Thus the two sides
  agree on which case holds. In the first case read a common reduct
  of t,u from the operands supplying c. In the second, V is a common
  reduct of N t,N u. Both contradict the choice of tags.
* After both binders, the argument is a closed reduct of
  B_d (N t) B_d. Reductions in the second half before substitution
  and in the tag before its use are allowed. Indeed every earlier
  step under the two binders replays with the original closed
  arguments substituted, then the supplied copies can reduce
  independently. Once supplied, the whole operand is closed.
  The other side gives B_e (N u) B_e. This is a strictly smaller
  common reduct for the two next tags with identity observers.
  The next tags still never meet, contradicting minimality.

The choice of argument order keeps r at the head until the last
substitution. This proves that the presumed permanent wait cannot
occur, giving (1) and (4). The forward implication of (3) follows
with identity observers. The converse follows by k uses of (2).

## An exact test of the original count inside every level

For any closed N put E = λt.Xᵢ(t), with N in the two halves. At
every m > 0 there is a bijection

    Fix(Nᵐ)  →  Fix(Tᵢᵐ) ∩ im E,       x ↦ E x.                         (7)

This uses no assumption on N. First Tᵢᵐ(E(Nᵐ x)) = E x by (2).
Include the [history separation slots](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4f9aaa943be0457a0506cbb8a127c3870ead2dc8/notes/binder-return.md#3-a-single-family-of-complete-histories)
detailed below to make Tᵢ injective. Hence

    Tᵢᵐ(E x) = E x   iff   E x = E(Nᵐ x)
                      iff   Nᵏ x = Nᵏ⁺ᵐ x for some k ≥ 0.

If the last condition holds choose a multiple h of m at least k.
Then Nʰ x is Nᵐ-fixed and E(Nʰ x) = E x by (3). On periodic inputs
a synchronous meeting gives equality by iterating up to a common
multiple. Thus the restriction of E to Fix(Nᵐ) is injective and
onto the indicated intersection. A transient input may have the
same image as a periodic one. For example, with N constant at a,
the map in (7) is a bijection of singletons although E is constant
on the entire domain. On cycles the action is reversed.

In particular take N = F, m = 1. In testing E x = E(F x), even
allowing different observers as in (4) gives exactly the same
positive test of eventual F-fixedness. Identity suffices for the
converse. A hit outside the finite set E(A) gives a genuine new
F-answer by searching for the finite meeting time. Exclusion from
E(A) is a mathematical condition. No decision procedure is assumed.

In fact one closed binary map realizes (7) for **all** N with
disjoint ranges. In (2) use just the update

    U z = ⟨π₁ z,(π₁ z)(π₂ z)⟩,      D N t = Xᵢ(⟨N,t⟩).

After k steps the tag is ⟨N,Nᵏ t⟩. Thus (2) and (3) for D N
are the same as for E. Equation (4) additionally prohibits an
observed meeting between D N t and D M u unless N = M as terms,
by first projection. This covers all F iterates as observers.
For instance the identity row contributes infinitely many Tᵢ-fixed
points. If F differs from I, none can reach even the range of
the F row by any number of F steps. No η is used.

## Why an unrestricted return can fail at every level

Fix any one closed witness w before constructing the waits. For any
two outputs x,y from (2), even at different levels and with unrelated
updates and tags, we may require simultaneously for every r,s ≥ 0

    Fʳ x = Fˢ y   implies   Fᵏ⁺ʳ w = Fᵏ⁺ˢ w for some k ≥ 0.             (8)

If w repeats, take its least eventual period q > 0. Otherwise put
q = 0, with divisibility by zero meaning equality to zero. This is
one nonuniform choice before the construction. Schedule slots n ≥ i,j
for certificates of

    Fʳ(Tᵢ u) = Fˢ(Tⱼ v).

At a valid slot require q to divide (j−i)+(r−s). If this fails,
return K w. At a first such departure from ordinary returns this
would give F^(n−i+r) w = F^(n−j+s) w by the certified equality,
impossible. On passage race u = v against (6) for any two distinct
anchors. At a first permanent wait compare F^(n−i+r)(W u) and
F^(n−j+s)(W v). A coincidence gives u = v and disjointness gives
(6) as before. Thus all slots return ordinarily by the same first
departure argument, and Tᵢ is injective by taking i = j, r = s = 0.
Include separate slots L(Tᵢ u) = R(Tⱼ v) with L,R as in (4),
racing only u = v against (6). The identical comparison uses
L after F^(n−i) and R after F^(n−j). This gives equality of the
operands for these observers, without a divisibility assertion.

For x,y from (2) write x = Tᵢ(Tᵢ u′), y = Tⱼ(Tⱼ v′) by unfolding
twice. The first test gives q dividing (j−i)+(r−s) and the equality
Tᵢ u′ = Tⱼ v′. At times 0,0 this second certificate gives q dividing
j−i. Subtraction gives (8). This needs two layers. On single layers
F(Tᵢ₊₁ z) = Tᵢ z would defeat (8) for a nonsettling w.

**All auxiliary periods.** The same calculation works on any
x in im Tᵢ² and y in im Tⱼ². In particular take arbitrary periodic
points of Tᵢ and Tⱼ, with no tag hypothesis. If any two forward
F iterates of these points agree, then x = y. Indeed take h a common
multiple of the two periods. Write x = Tᵢʰ x, y = Tⱼʰ y. Peel once
by the equality-of-operands test at r,s, then h−1 times at 0,0.
The first step even allows L x = R y with observers as in (4),
using the separate slots just specified.

It follows that in (7) we can enlarge im E to its **entire union of
F components**, meaning all y with Fˢ y = Fʳ(E t) for some s,r,t.
If Tᵢᵐ y = y, write E t = Tᵢᵐ(E(Nᵐ t)) and peel m times as above
to get y = E(Nᵐ t). Apply Tᵢᵐ to see y = E t itself. Again one
may even start with L(E t) = R y as in (4). Thus these comparisons
and all F components add no Tᵢᵐ-fixed answer to the intersection.

Consequently if w never settles, no one-step difference is possible,
even with different points at the two ends. If w never repeats,
a meeting forces r = s and i = j as well. If instead **all** inputs
settle then F already has infinitely many fixed classes. Take N = I
and different normal tags and use (4) at their settlement times.
In particular at a finite nontrivial count we can arrange that even
the entire copy of Fix(F) from (7) never reaches Fix(F) by forward
iteration. The test that matters is membership in the specified
range in (7). Having many Tᵢ-fixed points elsewhere does not supply it.

## Falsification

Run `python3.12 -B experiments/route-c/interleaving.py`. Two reducers
check the unfolding order, copying under binders and an early
collision. With N constant the tags can already merge before r is
consumed, refuting the stronger unshifted test. A finite probe with
its head contractions disabled tests the pending argument shapes.
The table check compares synchronous iteration with saturation of
the equality relation for all maps on one through five elements.
These finite tests do not verify the waiting program or the unbounded
argument.
