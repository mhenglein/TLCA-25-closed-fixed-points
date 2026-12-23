# Erasing the moving argument itself

23 December 2026. #149 and #150, base ceabe3b. Use pure beta on
all finite lambda terms including divergent inputs. Use b free where
shown. The [earlier shift argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/argument-shift.md)
needs a way to handle overlaps of two recursive calls at a parameter
A(b). It rules out variation of all the closed values in a certain
theory. It does not get the open equation back from those values.

Can a collision force a **single** closed program Q and a positive j
with

    Q p = λb.σ^j b,                   Q X = λb.c

for one prescribed tagged solution p, the solution X losing its input,
and a closed c? The question concerns the actual shift σ and a fixed
point equation Y(a) = B(a,Y(σ a)). In particular, if this conclusion
fails the aim is an injection into the actual fixed classes. This
would remove the restrictions on the number of copies of b and on
visible markers in the iterates for this test. For a solution of
the original problem we would still need to force a failing test or
otherwise dispose of arbitrary operators.

First test a waiting program on the labels. If the nested changes
would delete b, recover a program taking that call to an iterate and
a periodic replacement to a constant abstraction. At that event change
the label of the nested call to the prescribed closed label. Check
the two facts needed before assuming disjointness. An edit below
a binder has to be recoverable by a substitution on the whole
expression. Losing b in the edited orbit expression must force loss in
an actual iterate, allowing arbitrarily many further shifts. Use
external Lean on the replacement and on the two open specializations.
Reject an inference if it uses an omega rule, or assumes that changing
one occurrence of a closed label changes all its copies.

## 1. Result

Say a term loses b when it has a reduct without the free name b.
It needs b otherwise. By confluence both properties respect beta.
Write powers for iteration. Fix closed F, B, σ with the **open** law

    F x = λa.B(a,x(σ a)),                                                (1)

using B(a,y) for B a y. Let X be any closed fixed point with X b
losing b. Suppose all σ^j b need b and no F^n z at a fresh name z
has a closed reduct, for positive j,n. The latter condition follows
from two distinct fixed classes.

Take **any** closed label l and let p = U(l) be the bare call
defined below for F. At least one of these statements holds.

1. One closed term injects all closed beta classes into the
   actual fixed classes of F.
2. There are a closed Q, a closed c and a positive j such that

       Q p = λb.σ^j b,                     Q X = λb.c.                    (2)

In particular, at finite count (2) is necessary. It is also
necessary if there is a computable classifier, invariant and injective
on the entire fixed promise. Indeed precomposing with the injection
would give a nonconstant total invariant on closed terms. A waiting
program could then compute its own label and return an input with
a different label. If p = X the second alternative is impossible.

One can use **any** theory containing beta and identifying p with
X to test (2). In that theory some positive iterate, abstracted over
its input, must itself equal a constant abstraction. A theory here
need only be a congruence of the closed applicative algebra. The
assertion is stronger than separately equating all the closed outputs.
The obstruction is effective for the injection even when the theory
used to verify its hypothesis is not computably enumerable.

## 2. A label with a conditional response

Use I = λx.x and take a closed normal G with G I reducing to F.
One construction replaces each application in F by an application
headed by a fresh name i applied to its translated children, then
binds i. Use literal insertion and fresh binders in

    L = λd q a v w r.q I
    R(d) = λs.s L G d (s s)
    U(d) = R(d) R(d).

A mixed R(d) R(e) reduces to F U(e). In particular U(d) is fixed
also with d open. As in [Changing arguments §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/changing-arguments.md)
mark the entire mixed application, initially with equal labels. Before
a root step only the labels change internally. The root step gives

    R(e) L G d U(e).

Keep just this last U(e) as the successor mark, with generation
increased by one from an initial zero. The surrounding operator
reduces to F independently of the labels. Exterior contractions
copy, erase or move whole marks. They cannot use a whole mark as
a binder. This also proves the cut rule. In a finite path take N
at least the largest generation **ever** reached. Reading every
mark of generation i as F^(N-i) y respects all steps up to beta,
since at the root the next power is preceded by F. An arbitrary
fixed input y can instead be used at every generation.

Write

    D = λd a.d d (σ a),                h = D D,          A(b) = h b.

Then h(σ a) = h a. Every reduct of h V is an application whose
operator is closed and equal to h, and whose final operand reduces
from σ^j V for some j ≥ 0. To check this, factor the reduction into
weak head steps followed by internal reductions in the head binder
and separately in the arguments. There are two successive stops per
iterate, D D W and (λa.D D (σ a)) W. Neither involves any inspection
of W. This proves in particular that A(b) needs b.

Assume (2) impossible. Build a single closed wait w with access
to its own finite text, by numerical program recursion as in the
[waiting programs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/binder-return.md).
Search for closed t,c, an expression E(b,u) with at most these two
free names, an integer j ≥ 0 and finite beta proofs of both equations

    λb.E(b,U(w t A(b))) = λb.σ^j b,
    λb.E(b,X) = λb.c.                                                     (3)

The b inside the inserted call must be the same b tested by the
observer. Capture by the displayed outer binder is intentional. A
closed Q applied *outside* that binder would test a different claim.

On a hit return λt v.l. Use literal original texts inside the proof.
Then w t A(b) reduces to l even with b free. Hence
Q = λu b.E(b,u) gives (2). If j = 0 postcompose its output by
λk b.σ(k b), giving j = 1 and c replaced by σ c. So no hit is
possible. The wait runs forever without reaching a binder. Its
argument stack remains separate under every reduction. The search
uses no negative test and does not have to decide whether the wait
is permanent.

## 3. What an overlap would have to erase

Set d(t,v) = w t v. The following holds on **every reduct** of A(b).
Mark any finite disjoint set of literal mixed calls R(e) R(f) with
e,f reducts of d(t,A(b)), for one closed t. They can occur under
further binders. Replace just those sites by X. The edited term
still needs b.

Indeed each marked call has free b in **both** halves.
Accordingly in a reduct of h b it must be inside the last operand W.
It cannot cover the full application since the operator is closed,
and it cannot be in that operator. Write W(u) for the actual operand
with those sites replaced by one fresh name. We have

    W(U(d(t,A(b)))) = σ^i b

for the i of §2. Left unselected copies stay literal. If the edited
term loses b then h(W(X)) loses b. By the same factorization some
σ^k(W(X)) loses b. Choose a b-free reduct c of that expression.
Now E(b,u) = σ^k(W(u)) witnesses (3) at j = k+i. The outer
abstraction in (3) handles the free b also inside restored sites.
This contradicts permanence of w. This argument only needs literal
mixed sites, and asserts no absence of overlapping sites.

## 4. The two cuts

Define the closed family

    Y(t) = λa.U(d(t,h a)) a.

Equation (1), the orbit equation and fixedness of U give
F(Y(t)) = Y(t) by beta under a. Suppose two inequivalent closed
tags t,s give equal answers. Take a join at fresh b of

    U(d(t,A(b))) b,                     U(d(s,A(b))) b.

Track the two families of calls of §2 separately. A surviving call
has both labels reducing from the indicated d. Since w is a zero,
each label retains its own tag as a separate operand. Thus no
opposite marks coincide, by cancellation at a zero. Marks in a
single history are disjoint. A strict inner mark is necessarily in
the A(b) field of a label of the outer one. The other data are
closed, or have a locally bound head, and the application w' t'
cannot supply the left binder of a mixed call. Both halves of an
inner mark need b.

At the joint endpoint replace **all** marks of the first history
by X. The result is equal to X b by §2, so reduce away b. Keep
track on this last path of the outermost marks of the second history
in the union. Those marks are still mixed calls. Their A fields
have precisely the edits of §3, with t the tag of the first history.
Every such field needs b. Internal work cannot make it lose b and
an opening copies the right label into the next call. Hence each
surviving call would need b. There can be none at the b-free
endpoint. Repeat with the histories exchanged. In particular this
does not require a bound on the number, depth or cost of the edits.

Now take N ≥ 1 bounding generations throughout the initial two paths
and both additional paths. In the **original** joint endpoint
replace only outermost marks of the union. A first mark at i becomes
F^(N-i) x and a second mark at j becomes F^(N-j) y_j, with a
separate fresh variable per second occurrence even at equal
generations. Call the result M(b,x,y). Encode the second variables
as projections of a single fresh tuple variable y, with a dummy
variable for the empty list.

* At x = X, the first erasure just proved replays with the exposed
  second marks cut to their open powers. The edits of first marks
  inside them are swallowed by those cuts. At the end no second
  marks remain. Hence M(b,X,y) has a closed reduct.
* With y filled by the closed tuple of X's the other erasure replays
  with the first marks cut. Thus M(b,x,tuple(X)) has a closed reduct.

These are two **open** specializations. By perpendicularity M itself
has a closed reduct. For a direct justification, lift both reductions
to the open term, masking any spine headed by the name being filled.
Join the two open paths. In a common reduct, any unremoved free head
of one color would have to be hidden by a spine at the opposite
color. Taking an outermost such head makes that impossible. A free b
outside either mask cannot occur either. The lifting and the joint
argument on actual terms are checked in §7.

Restore each outermost second occurrence separately, using as its
tuple entry the original mixed call with **all first marks inside it**
already cut to their powers at x. This can mention b and x but no
intervening local binder. These edited mixed calls are still fixed
by F, since arbitrary labels were allowed. Their surrounding powers
therefore cancel. This recovers exactly the reading of the first
history with all its marks cut, including those nested inside a
second mark. Thus

    F^N x b

has a closed reduct, with both x and b free. A positive iterate
on x reaches a binder by (1), so reabstracting b gives a closed
reduct of F^N x without eta. This contradiction proves injectivity.

## 5. More general observation and scope

The same proof gives a direct extension at one test. Use the two
open laws from [Argument shift §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/argument-shift.md#1-the-test),
with closed F,T and expressions H,A in the indicated variables.

    F(T r) = T(λv.F(r v)),            H(b,T r) = H(b,r(A(b))).

Assume A(b) needs b, H(b,X) loses b at a closed fixed X, and
H(b,F^n z) has no closed reduct for any n ≥ 1 with b and z free.
Then either a closed injection into the fixed points exists or

    Q p = λb.A(b),                    Q X = λb.c

for some closed Q,c. In (3) search for A(b) itself in place of
σ^j b. In §3 simply use as E the reduct of A with the selected
sites replaced by u. No orbit structure is needed. Use
Y(t) = T(λv.U(w t v)) in §4 and take the join at H(b,Y(t)).
The two laws supply fixedness and the two starting expressions.
The restored cut now gives H(b,F^N x), the required contradiction.

In either version X can be periodic. To see the precise change, take
a positive period r. At each specialization to X on one side,
replace marks at generation i by F^s X for s ≡ -i modulo r. This
reads X initially, since each step to a successor recovers the
previous value on application of F. In §3 use F^s u at those sites,
with the individual s. This restores the original calls by their
fixedness, and at X implements the actual changes. Finally take
N divisible by r above all the generations in §4. In the first
version there is no need to assume any function is a constant on
the basis of closed applications. X b itself must lose b at a
fresh b.

## 6. A test with indistinguishable closed arguments

Here is a strict distinction between tests on one and the same
shift and orbit. It does not assert a new count for a previously
unclassified operator.

Write Ω = (λx.x x)(λx.x x) and ⟨r,s⟩ = λk.k r s. Use a classifier
J linking every pair of closed inputs, exactly the list in
[Closed arguments §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/closed-arguments.md#1-the-coding)
with the [normal generators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/finite-without-return.md#2-normal-generators).
So J V = J W for all closed V,W. Choose a closed enumerator E
of unary terms and a literal recursion

    P v n →* Ω (E n v) (P v (succ n)),            Z v = P v 0̄.

For example, self-apply λp v n.Ω (E n v) (p p v (succ n)).
For each expression C(v) there is a numeral n with E n v = C(v),
by interpreting the syntax of λv.C(v), as in
[Relative variables §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/relative-variables.md#4-a-coefficient-with-every-literal-pattern).
Set

    σ a = ⟨J a, Ω (Z (J a))⟩,
    F y = λa k.Ω (y (σ a) a),
    X = λa k.R,                         R →* Ω R.

One can take R to be the self-application of λr.Ω (r r). Thus
X is fixed and X b loses b. Each F^n z for n ≥ 1 is

    λa k.Ωⁿ (z (σⁿ a) (σ^(n-1) a))

up to beta, with unary iteration of Ω. Every copy of the Ω head
reduces only to itself and the head z cannot fire. Hence no power
has a closed reduct at z.

Say that b is covered in a term if every free occurrence lies in the
argument of an application Ω V. This includes the case of no free b.
Coverage persists on reduction. At an exterior beta step enclosing
such an application, a copy can disappear but no substitution can
break the cover. Reducing the Ω itself leaves it unchanged.

No reduct of σ^j b covers b. The base is b. For the induction, at the
first field of the pair one has J(σ^(j-1) b). In a reduct of that
field advance to a finished forest. The cofinal development from the
original J input retains a copy of the old payload up to reduction.
Above it are a variable-headed wrapper, the fixed list constructors
and the binder, with no Ω application on that path. This follows
immediately by inspecting the finished H, G and tail forms of the
normal generators. Coverage there contradicts induction. In using
the application J V, one may take the path first inserting V into
the literal output abstraction, by confluence and persistence of
coverage. This proves in particular the required need for b.

Now p and X reduce to terms of the same form λa k.Ω V with
possibly unrelated V. If Q X b loses b, **some reduct of Q p b
covers b**. Work from those forms and mark the whole Ω V in
the reduction to loss on the X side. These zeros never supply a
binder, even with arbitrary substitutions inside. Replay the exterior
reduction with the p side inserted, skipping internal work inside
marks and propagating any surrounding substitutions. At its end
all remaining b must be inside marks. Hence (2) is impossible by
confluence and the preceding paragraph. Section 1 gives the injection.

To check the limits of the three older tests at this orbit A(b) = h b,

* All values of σ at closed inputs already agree by beta. The same
  holds for A by taking one shift, even before imposing any equations
  on fixed points.
* For every m, Z (J b) can expose a variable-headed tuple of m
  copies of J b as an operand of Ω, up to beta. Join that operand
  to the tuple. Every copy continues to need b. This field persists
  inside the zero Ω (Z (J b)) and so gives a lower bound m on
  **all** further reducts of a suitable reduct of A(b).
* Likewise choose any closed normal marker D. At a suitable index
  print U(λk.k D (J b)), using the actual G of this F. This needs
  no self-reference in the enumerator, which admits every expression
  with parameter v, here U(λk.k D v). Even a common reduct with
  the literal call still contains a surviving mixed call. Otherwise
  the power reading of §2 on the literal side gives a closed reduct
  of F^N z: to justify closedness, the literal call here contains b,
  so first substitute I for b in the endpoint and the reading.
  Both labels at any surviving mark retain D and free b.
  Thus some reduct has **no** continuation avoiding such calls.

For both persistence statements above, start at h(σ b). In the
second field of this first pair, replace the entire enclosing zero by
a fresh v. Then h ⟨J b,v⟩ needs v by the factorization in §2 and
persistence of the old payload of J through all later shifts. Thus
the original zero can never lose all its copies, since exterior steps
lift with v free. Within any copy all the displayed Ω operands remain
independent. Each observation therefore applies to the actual h b.
The test (2) avoids all three obstacles at once.

What remains open is whether an actual program (2) can coexist with
a finite count greater than one, and how to dispense with the
hypothesis that F has the form (1) or admits the two laws of §5.

## 7. Checks

The following two temporary inputs ran with Lean 4.33.1 from formal/
using lake env lean --stdin. The names and SHA-256 digests are

* Recorder.lean
  35e1c0532c33a858df2b9a818bb078f4797ec276b3120a51822c3cb83cc049de
* CleanAxes.lean
  855d48bd9942691c4c95083a84e5931ef897b7f4a43d8ea74e57daf83852507c

Recorder.program checks the abstraction over any finite set of
disjoint edits beneath binders after the hypothetical reply. At
each selected site it assumes conversion to the closed p on one
reading and to the specified individual iterate of X on the other.
Unselected subtrees are unchanged. This establishes that **one**
closed program works on the two inputs. The initial test needed
explicit types on the scope indices. CleanAxes.drop and .restore
check loss of all free names from the two open specializations and
validity of subsequent open substitutions, using the existing
Mask, pullClosed, pushClosed and fillUnique results. An initial run
lacked the import line. The final axiom reports for all three tests
list propext and Quot.sound. The marker analysis, the weak head
factorization application and the self-referential search are ordinary
arguments. No full formalization or assertion of the general
dichotomy is made.
