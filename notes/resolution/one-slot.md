# Fixed choices with one repeated payload

2026-12-23. Local draft for [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150),
[Q001](../../research/questions/Q001.md), based on
338ffd82fd3dd16c7b9f325ed4547780e79f017c. Equations are beta.
No extra constants or rules.

## Question

How many different prescribed fixed point choices can coincide
through a single slot when the two printed values are literally
identical? Can the agreement be made **exact**, detecting an
arbitrary prescribed finite set of delay labels and no other?
This tests attempts to protect anchors by controlling the number
of active links after a merger. Even a positive answer about choices
needs a separate argument about **all** solutions of the original
operator.

Use a left prefix and a right infinite repetition of one parameter
with a single free position between them. First check whether that
position can be read after arbitrary reductions, including reductions
below waiting binders. Try to force a collision with a finite system
of fixed point equations, then to exclude every unwanted collision
by following a pending last operand. Test the simultaneous substitution
and the needed reduction invariants outside the tree in Lean.

## One channel, no changes to the printed value

Use a fresh a. In the following formulas write c for a w and
write c^k s for k iterated unary applications, not a Church numeral.

    D = λd e v.d d e (e v)       Q = λq e.e (q q e)
    L(c) = D D c                  R(c) = Q Q c
    B_w(z) = λa.L(c) ((a z) R(c))        b_w = λz.B_w(z)
    H = λx.B_x(x)

In particular L(c) s = L(c) (c s) and R(c) = c R(c).
There is just one kind of insertion at either end. Neither
insertion makes a substitution **into** a payload. This smaller
construction needs no stream, choice of address, other pairs,
or interpretation of instruction codes.

For every finite nonempty list of closed fixed point combinators
Y_i, there is a closed w with

    H w = w,                Y_i b_w = w for every i.                     (1)

Here the only requirement on each Y_i is that Y_i f = f (Y_i f)
for all closed f. There is also **exact control** for the following
particular family. Write I^h on a spine for h separate identity
arguments, h a natural number including zero. Define

    M_h = λs_1 ... s_h p t d.p (d s_1 ... s_h p t d)
    X_{h,t}(p) = M_h I^h p t M_h        Y_{h,t} = λp.X_{h,t}(p).

These work at every p, by h+3 head steps. For a finite nonempty
list A of pairs (h_i,t_i) with arbitrary closed t_i, one can take
w in (1) so that for **every** h and every closed t,

    X_{h,t}(b_w) = w    iff    (h,[t]) belongs to A.                     (2)

The use of A on the right takes beta classes of its second components.
Two answers at this same operator are equal exactly when their labels
agree or both belong to A. The construction is a lambda expression in
the t_i for fixed delays. It needs no tests of equality among them.

Every b_w is injective. For every closed parameter w, even independent
of these constructions, b_w has infinitely many fixed classes. The
same is true for H. Thus (1) can defeat **every finite prescribed list**
without ever giving a finite count. (2) also distinguishes fixed
classes of H obtained from different sets A, with no assertion that
reordering a presentation of one set preserves w.

## Simultaneous construction

Number slots from 1 to n, n positive. Define

    E_w(z_1,...,z_n) = λa.L(a w) ((a z_1) (... ((a z_n) R(a w)) ...)).

All but one z_i set equal to w gives B_w(z_i), by n-i right
insertions and i-1 left insertions. This is an equation at a **free**
z_i, hence also under abstraction. In particular it works for
functions Y_i with no extensionality assumption.

Take simultaneous solutions of

    u_i = Y_i (λz.E_{u_1}(u_1,...,u_{i-1},z,u_{i+1},...,u_n)).

Every right side is equal to E_{u_1}(u_1,...,u_n) by fixedness. All
u_i therefore agree, say with w = u_1. Folding the right sides
now gives (1). For (2) use the inlined X in place of Y applied to
its argument. Here is the precise simultaneous syntax for this case.

    π_i = λx_1 ... x_n.x_i                u_j[r] = r r π_j
    P_i[r] = λz.E_{u_1[r]}(u_1[r],...,u_{i-1}[r],z,u_{i+1}[r],...,u_n[r])
    C_i[r] = X_{h_i,t_i}(P_i[r])
    U = λr p.p C_1[r] ... C_n[r]          u_j = U U π_j

Write P_i,C_i for the results at r = U. Thus u_i reduces to C_i.
All choices of binders avoid capture. The same tuple construction
with Y_i (P_i[r]) gives the solutions used in (1).

## Reading an arbitrary reduct

A word of letters q_1,...,q_k on a tail v means
q_1 (... (q_k v)...). Write q for **any** reduct of c, independently
at each occurrence. The following grammars, with fresh binders,
are closed under reduction. Each recursion denotes finite trees.
The subscript e in a body uses a variable as parameter, so its
letters are all literally e.

    A_c ::= D D q | (λe v.A_e (e^m v)) q | λv.A_c (q_1 (... (q_m v)...))
    G_c ::= Q Q q | (λe.e G_e) q | q G_c                       (m ≥ 1)

Use them with c a variable or a w at a free a. Substituting a
reduct of c for the parameter of A_e,G_e gives an instance of
A_c,G_c, by induction. Contracting D D or Q Q gives the middle
case with one letter. Supplying e gives the last case. In the
last A case a head step in the body concatenates two nonempty
words, and likewise inside the middle binder. Other steps are
internal or reduce q. This proves closure by structural induction,
and covers reductions below all waiting binders.

Consequently any reduct of E_w(z_1,...,z_n) is a binder followed
by A_c applied to a word ending in G_c. The word has zero or more
new letters on the left followed by a z'_1,...,a z'_n, where
z'_i is a reduct of z_i. Further new letters on the right are
allowed by G_c. The only step across the left boundary adds
letters to the left. In particular the body can never reach an
abstraction. When reading two equal such terms, compare the last
operands of the bodies and strip equal letters. A G which is not
in its last case cannot look like (a x) v. Thus **each** distinguished
letter on one side meets a distinguished letter or a new letter on
the other. Payloads are actual reducts, even for an open input under
an extra binder.

This proves injectivity of b_w. If the two old letters do not meet,
both inputs equal w. In fact equality of two B expressions also
identifies the parameters. Equal A parts are either applications,
with last operand a reduct of a w, or abstractions, with a first
letter in the word in their bodies. Both give a common reduct of
the parameters.

## What a pending call can meet

Here and below use exact head factorization for a finite reduction.
One may take an initial segment of the deterministic weak head
steps, followed by reductions inside the head and operands which
leave that outer spine intact. This is the Path and Inner factorization
in [Directed/Budget](../../formal/FrontierResearch/Directed/Budget.lean).
At a binder the remaining work is in its body. A step contracting
an earlier redex under a waiting binder is allowed by this account.

Consider X_{h,t}(P) for P either b_w or one of P_i. Every reduct has
one of the following descriptions.

1. The final d has not been supplied. The last operand is the
   normal term M_h. In the first h+2 stages there are at least
   two operands and the penultimate one is a reduct of t. With
   just one operand the operator is a binder λd with body a reduct
   of P (d I^h P t d), at a free d.
2. The final d has been supplied but the P call remains at the
   root. The last operand is a reduct of the original X_{h,t}(P).
3. The P call has been consumed. There is a binder with the word
   described above, and the distinguished letter in the free slot
   contains a reduct of the original X_{h,t}(P). For P_i each other
   letter carries a reduct of some u_j. For b_w every other letter
   carries a reduct of w.

In particular no reduct can be a selector π_j or a half M_k. Each
of those is in head normal form, whereas after the first binder
the word body cannot expose a binder or a variable head. The grammar
excludes both. Thus pending on one side and case 2 on the other
are incompatible.

If two pending calls agree then h agrees by the last operands.
The arity agrees as well. If it is at least two, read the
penultimate operands. At arity one compare the bodies under λd.
Before P consumes its argument the operands headed by d agree.
Afterwards there is just one letter containing the free d, since
all other data are closed. Those letters must meet. In either
case the d-headed applications give a common reduct of t and t'
at the penultimate operand. The two cases cannot mix because
only the latter expression begins with a binder. This proves
equality of both labels without assuming any normality of t.

For u_i, until it selects C_i, the last operand is π_i or a
reduct of C_n. Indeed the first two head steps give the selector
applied to C_1,...,C_n, then its n applications consume the
operands in order. All subsequent reducts in the factorization
are reducts of C_i.

## Excluding all unlisted labels

Suppose X_{h,t}(b_w) agrees with w. Choose a smallest common
reduct of this X and **any** u_i, measured by syntax tree size.
It exists since w = u_1. Factor the right reduction as above.

* Before selection, a pending X cannot match the last operand,
  and a binder cannot match the application. In case 2 the smaller
  last operand must be a reduct of C_n, hence of u_n, a contradiction.
* After selection compare X to C_i. If one is pending, so is the
  other, and the labels agree. If both are in case 2, the last
  operand is a smaller common reduct with u_i. If both are in
  case 3, read the distinguished letter on the X side against the
  word on the right. Every possible match there carries a reduct
  of C_i or some u_j. Again there is a smaller common reduct.
  The two nonpending cases cannot mix.

This proves the missing direction of (2). The minimization uses
ordinary reducts of the **original** calls. Advancing the P and t
arguments before forming a recursive copy still gives such a
reduct. No arbitrary reduction in a payload is counted as a head
step.

For any w, a smallest common reduct of two X calls at b_w gives
either equal labels or their common value w. Indeed the same
case 2 descent applies, as does the case 3 descent if their old
letters meet. Otherwise an old letter meets a reduct of w. This
proves the asserted full kernel for the parameter constructed
above. In particular infinitely many labels remain separate for
that parameter. Varying singleton lists in (2) gives infinitely
many H-fixed classes.

## Cost and total count, also for an arbitrary parameter

Write d(M,N) for the least number of parallel beta rounds on
the M side of a join, leaving the other side free. A round
develops a choice of existing redexes inside out and may idle.
For any w, h,t and any spelling y = X_{h,t}(b_w) such that
**either** y is not beta equal to w **or** y is literally w,

    d(y,B_w(y)) ≥ h+3,                                                   (3)

The B on the right is inlined. Independently of either condition,
at the literal X spelling the distance is exactly h+3 since a
binder requires consuming all h+3 operands, at most one per
round. The upper bound consumes the h+1 operands
up to and including b_w, contracts the call to b_w under the
waiting d in parallel with supplying t, then supplies M_h.
There is no step needed inside w or t.

For the lower bound put k = d(y,B_w(y)). Minimize
p = d(X_{h,t'}(P),y) over all reducts P of b_w and t' of t.
These distances are finite and the set is nonempty. The directed
triangle, by the parallel rectangle, gives a comparison of this
minimizer to B_w(y) at cost at most p+k. Thus B_w(y) reduces to
the result of p+k complete developments of the minimizer.
Indeed the endpoint of any i rounds reduces to the i-fold complete
development. This follows by the parallel triangle, which also
gives monotonicity on parallel steps by two applications.

The first h+3 complete developments consume the original spine
one operand per round. Fewer leave an application and cannot
suffice. At supply of P, P is still an abstraction. It consumes
its argument under the waiting binders in the next development.
At supply of d the resulting word therefore has its old letter
carrying **exactly** X_{h,t''}(P') for further reducts t'',P'.
To see this directly, the argument before supply has free head d
and the successive operands I,...,I, a reduct of P, the variable
t or its supplied reduct, and d. Every reduct of b_w keeps the
x in λx.B_w(x) once, as the entire payload of its old letter.
No step crosses that argument boundary before the last supply.
The last substitution creates the new call, which has not taken
a round yet.

Each subsequent development keeps the letter and develops its
payload once. Reading that letter against the reduct of B_w(y)
therefore gives a comparison at cost p+k-(h+3) to y or w. In
the latter case we have w = y by conversion, so by hypothesis
the spellings coincide. Thus p ≤ p+k-(h+3), proving (3).

If w is not H-fixed, none of the calls can equal w. If w is
H-fixed, take h+3 greater than d(w,B_w(w)). By (3) none with
this h can equal w. The two-call comparison then makes

    λt.X_{h,t}(b_w)

an injection of the full closed beta quotient into S(b_w).
For any finite list of prescribed Y_i there are also infinitely
many **different** H-fixed w satisfying (1). Append to the list
a choice with h+3 greater than d(y,B_y(y)) for one representative
y of each previously found class. Equations (1) and (3), now
applied using b_y as parameter, exclude every one of them.
All these operations on finite lists with witnesses are effective,
since any finite upper bound obtained from a join suffices.

The spelling proviso in (3) is essential. Take A containing both
(0,I) and (h,I) with h positive. The spelling X_{0,I}(b_w)
gives directed distance three to its equation with the parameter
w held fixed, even though its class also contains X_{h,I}(b_w).
Changing the parameter to that new spelling as well restores
the lower bound h+3.

## Independent check on selected markers

There is a second way to see the exclusion in (2) for the tags
of [C017](../../research/claims/C017.md) at a single h. Use
t_i = Ω (λz.e_i), with Ω the usual self-application loop and
e_i = λx.x(x(...x)) with i+1 copies of x. For this check use
a different simultaneous solution. Keep the tags as free names.
Each row then uses every bound variable. To remove an unknown u
from its own row u = T(u), use T if u is absent, otherwise use

    (λr.T(r r)) (λr.T(r r)).

Substitute the expression for u in the other rows, solve the
smaller system, and back substitute. No unused binder was
introduced. This argument includes n = 1. Fill the surviving
free names by their markers. Equations (1) hold as before.
In X with an unlisted marker the new name is used. It stays
used by every reduct of the open expression, and the marker
admits no crossing reduction. A common reduct would force the
same marker in the filling for w. This checks exclusion without
head factorization or any bound on delay. It checks a different
spelling construction and does not by itself prove (2) for
arbitrary closed labels.

## Verification and scope

Lean 4.33.1 from formal/, lake env lean --stdin with temporary
sources outside the repository. No new library declarations.

* OneSlot.lean, SHA-256
  58386ed99b5e81bb234ef85f37398d7c5cbf6a2caf8ae6666372c87468ff548d.
  OneSlot.simultaneous verifies the arbitrary finite substitution
  and removal of every other slot using only the two end laws,
  the simultaneous equations and fixedness. Use beta classes
  over z for X, over z,a for D, with the left operation binding a
  and pick abstracting z before application. This avoids inferring
  equality under a binder from equality on closed arguments.
  Dependencies reported were propext, Classical.choice and Quot.sound.
* ManyMarkers.lean, SHA-256
  edcedeca89c1e8a345b341d0beef0c331186f8facf49e2d590c034a5d6d05956.
  ManyMarkers.reflect adapts [Relevant](../../formal/FrontierResearch/Relevant.lean)
  to many markers. This checks actual beta conversion of different
  lambda-I expressions with different fillings. A used marker on
  one side has to be in the filling on the other. The index spaces
  for free names may be taken to be the same by padding with any
  allowed marker. An initial induction retained unnecessary
  hypotheses, cleared for the successful check. Dependencies
  reported were propext and Quot.sound.

These are ordinary proofs with focused checks. In particular
the word grammars, arbitrary-label descent and directed estimate
are ordinary arguments. The consequence for #150 is that counting
active pairs or bounding the support of printed *values* cannot
alone bound how many proposed answers can agree. With this word
implementation there is no nonidentity pair at all. The cost
of the self-equation with its parameter varying matters. The
remaining question is how to turn any such control of one fibre
into coverage without introducing the other fixed classes.
