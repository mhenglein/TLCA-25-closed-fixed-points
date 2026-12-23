# Which calls can erase a moving argument?

23 December 2026. [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
Base fb829a7. All equations below are in finite untyped lambda beta.
No normalization assumption on candidates or arguments.

## Question and first tests

[Erasing the shift](erasing-the-shift.md) gives a necessary test for
a finite count. At a fixed X losing its input, a chosen ordinary
fixed point p must be able to supply a positive power of the argument
update σ, in a context that returns a constant function on X.
Can this be used to distinguish the finite case by trying **all**
fixed-point combinators, or insisting on the same first power at
all those choices?

Try one F and a single σ which pass every one of these tests and
still admit an injection into the fixed classes missed by every
combinator. The test removes the possibility that a failure of one
of the context tests alone is necessary for the injection. For a
general proof of infinitude one would still have to handle shifts
on which the actual replacements inside a recursive call can erase
the argument, and operators without any shift law.

Make σ pass its argument underneath an unlimited sequence of uses of
the ordinary choices. First try to falsify preservation by reducing
an enumerator before it takes its last operand. Then allow arbitrary
orders of beta steps under binders, mixed calls in the argument,
and a term with many simultaneous copies of every marker. Test the
projection to the smaller active argument and the treatment of a
partially consumed call in temporary Lean. If loss is possible, look
for the earliest operation in the sequence at which it is possible.

## Result

This test can succeed for **every** ordinary choice, including the
pointwise ones, at one and the same closed operator. In fact there
are closed F, σ, X with the following simultaneous properties.
Use a free b, write Ω = (λu.u u)(λu.u u), and call a closed Y
eligible if Y U is periodic under U at **both** U = Ω and U = Ω Ω.
Positive return times may differ. In particular every Y satisfying
Y u = u (Y u) for all closed u is eligible.

1. The open form of F is λy a.B(a,y(σ a)). The point X is fixed
   and X b loses b. All positive iterates of σ at b need b.
   Every closed input to σ gives the very same beta class.
2. For **every** eligible Y there are a closed Q and closed c with

       Q (Y F) = λb.σ b,                 Q X = λb.c.                    (1)

   The context is effective given Y and evidence of eligibility.
   This even holds for choices whose result need not be fixed.
   We can prescribe any positive power by postcomposition.
3. There is one closed injection of the full closed beta quotient
   into fixed classes of F. **None** of the classes in its image
   is Y F for an eligible Y. Thus even after removing every one
   of those results there are exactly countably infinitely many
   fixed classes. Separation from the image works for every Y
   whose Y f at free f keeps producing unary f heads indefinitely,
   including without any eligibility evidence.
4. The shifts can contain arbitrarily many surviving copies of b
   and every closed choice of the normal marker in the earlier
   tests. Nevertheless the actual changes at calls with b in their
   labels cannot erase the argument in the proof below.

The new issue is the distinction between **using a whole closed
choice** in (1) and replacing a call with an argument-dependent
label in an actual reduct. These tests are on arbitrary finite
syntax. In particular the separation is not by a difference of
finite head observations.

## An infinite sequence inside a shift

Call an expression P with at most f free productive if its deterministic
weak head computation gives f P' for another productive expression.
This means that we can repeat the test to every finite length. It
requires exactly one operand at each stop. The
[two-input test](../../formal/FrontierResearch/ClosedChoices/Peel.lean)
gives productivity of Y f for eligible Y, by toBody followed by
peel at every depth. Its tests are precisely periodicity of the
two closed substitutions. In particular it does not require the
fixed point law at a free variable.

Enumerate all eligible terms with their finite witnesses, allowing
repetitions. Take one closed E with E n̄ equal to the nth term.
For example let n encode a term and two positive periods and
conversion proofs. Check the finite proof scripts, using Curry's
fixed-point combinator on failure, and interpret the selected
closed syntax, as in [C022](../../research/claims/C022.md).
Use Church numerals, zero o and successor s. For any closed
i equal to n̄ the open term (E i) f is productive. Indeed the
two tests survive the conversion on i, so we apply peel directly
to E i. Use a second closed enumerator e of **all** unary programs.

Use Church pairs ⟨l,r⟩ = λp.p l r with fresh names. Take
K = λu v.u. Let J(u) be the literal normal-generator list of
[Updating the argument](list-actions.md#a-return-to-a-list)
enumerating all pairs of closed terms, and write

    Z(v) = T T o v,         T = λt i v.Ω (e i v) (t t (s i) v)
    V(w) = ⟨w, Ω (Z(w))⟩
    Φ(u) = V(J(u)).

Thus Φ agrees on all closed inputs by the list theorem.
The second field only supplies the additional marker test.
Everything works without that field, for instance with it
replaced by Ω. Keep it throughout. Define literal templates

    D = λd f i a.(E i) f (Φ(d d f (s i) a))
    R(f,i,u) = D D f i u
    Σ(f,a) = Φ(R(f,o,Φ(a)))
    L = λr y a v.Ω (v K) (y (Σ(r r,a)) ⟨v K,a⟩)
    F = L L                 σ = λa.Σ(F,a).

Square brackets below denote insertion, so σ[u] is Σ(F,u).
In particular no self-quotation is required of E. Its tests
do not involve F. The lambda abstractions in J use fresh names
on each insertion. We have the open reductions

    R(F,i,u) →* (E i) F (Φ(R(F,s i,u)))
    F y a →* λv.Ω (v K) (y σ[a] ⟨v K,a⟩).                                (2)

The use of a outside the recursive argument matters. Substituting
λa.z for y with z free does **not** make the right side independent
of a. Yet, putting

    C = λd w.Ω w (d d w)            X = λa v.C C (v K),

we have F X = X. The pair presented to the recursive call
projects back to v K. In particular X b loses b, meaning it has
a reduct with no free b. We say an expression needs b otherwise.
Both notions respect conversion by confluence.

Every σ on a closed argument gives the same answer because the
inner Φ already does so. Given eligible Y, unfold (2) inside
σ[b] to an index n naming Y. Keep the argument under the
remaining R at its current spelling. Replace the **one** displayed
(E i) F at index n by a fresh variable u and abstract over u,b
in that order. This gives Q. At Y F the replaced subterm is
restored up to beta. At X the argument of this application is
discarded, including all occurrences of b, because each step in
the first line of (2) has just one occurrence of u as *input
to the displayed Φ before expanding that template*. To specify
the construction even for a copying Φ, use the abstractions
λz.Φ(z) while unfolding the selected chain to n, keeping each
outer application uncontracted. Contracting them recovers the
same templates. The whole portion depending on b is thus under
the selected operand. This proves (1).

## A test on actual changes

For a fixed fresh b allow finitely many disjoint changes in a term.
Each selected site is an application whose operator is literally
an abstraction with body headed by its just-bound variable. Both
operator and operand contain b free. **There are no other free names
at the site**, measuring free names on the detached subterm, not
in the whole expression. Replace each site by an arbitrary closed
term. The empty selection is allowed.

Let the class of terms at b be generated by the following finite
rules. Write p for P[f := F] for any productive P. Use any closed i
convertible to a numeral, any term w and any v different from b as
a binder. Side terms may use local variables.

    b
    u  ↦  ⟨J(u),w⟩,    R(F,i,u),    p u,    p u w,    Ω w u,    λv.u.          (3)

A member remains a member after substitution for names other than b,
with b left free. Membership is on the indicated **syntax**.

**Claim.** Every reduct of any member contains b. After any allowed
changes to that reduct, the result is convertible to a member. In
particular, the changed result still needs b.

Prove the two assertions together by strong induction on the size
of the actual unedited endpoint, quantified over all starts in (3).
The last conclusion then follows by confluence. We use weak head
factorization to the exact endpoint, with the remaining steps only
inside the head binder and in the spine operands, as in
[WeakHead.factor](../../formal/FrontierResearch/WeakHead.lean).
No bound on the number of such steps is required.

* A name cannot change. For an abstraction use its smaller body.
  For Ω w u the Ω head is permanent and neither of the applications
  on the spine is an allowed site. Use the smaller final operand
  and allow any changes in w.
* For ⟨J(u),w⟩ read the first component J(u). The pair uses its
  arguments at a fresh variable head, so the component cannot be
  consumed. Inside J(u) the original u sits at a fresh wrapper
  a u under λa. All reductions outside the input replay at a fresh
  letter z in place of u. Indeed the operand stays protected by
  the head a. The exterior does not supply a. Copies can be tracked
  separately, including steps below pending binders. There is at
  least one surviving copy. For precision, from the exterior on z
  continue to a cofinal finished forest on the initial J(z).
  In these forests there is exactly **one** z. A front moves it
  to a child if it was at the front, and neither a new front nor
  a new back mentions it. Such forests are cofinal by extending
  complete developments, finishing each old generator block,
  normalizing indices and keeping wrappers, as in
  [Closed arguments §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/closed-arguments.md#1-the-coding).
  Hence the lone z descends from one of the copies in the given
  reduct. That copy contains b by induction applied to its smaller
  reduct of u.

  The exterior contains no b. An edited site over a surviving
  wrapper would mention the enclosing a as a free name of the
  detached site. The outer λa itself is not applied. Nor can
  a u be an edit, since its head is a. Thus every change in this
  component is internal to an input copy. Continue just the exterior
  path, ignoring internal steps in each changed copy. Exactly one
  such copy is now present. By induction it converts to a member
  u'. Replaying the same finished exterior from J(u') identifies
  the edited first component with J(u') up to beta.
  The second component can have changed independently. This is
  why (3) allows arbitrary w even though the actual Φ uses Z.
* For p u, and for p u w, write the weak head prefix out to
  consumption of u. Productivity gives P →* f P' at the head
  with P' productive, before f is filled. Specialize that prefix
  to F and then take the three head steps of L L p' u, where
  p' = P'[f := F]. The result before any use of w is

      λv.Ω (v K) (p' σ[u] ⟨v K,u⟩).                                      (4)

  Before consumption of u the endpoint is M u' or M u' w',
  with M closed and convertible to p, and u' a reduct of u.
  This includes reductions in the body of M waiting to take u.
  Neither spine application can be changed as a whole. In the
  first M contains no b, in the second M u' is an application.
  Induct on u', using any changes to w'. This restores a member.

  After consumption, if w was absent, the binder persists.
  If w is still pending, its operator is a reduct of (4), with
  Ω at the body head, so the pending application cannot be a
  change. In these two cases apply induction to the strictly
  smaller body endpoint under v. The original body in (4) is a
  member by (3), since σ[u] is built from u by the first two
  constructions. Reabstract, or substitute the edited w' for v
  in the resulting member. In the latter case rename v fresh
  first. If w has been consumed in the head prefix, the
  resulting term has form Ω (w K) (p' σ[u] ⟨w K,u⟩).
  Read its permanent Ω and use the smaller **last operand**
  as in the first case, not an induction on an equally large
  endpoint with a different start.
* For R(F,i,u), before the last operand is taken we have
  M u' with M closed and convertible to D D F i. Use u' as
  before. On consumption, the start for the remaining reduction
  is (E i) F (Φ(R(F,s i,u))). The open expression (E i) f
  is productive. Use the preceding argument for p applied to
  one input, at this same endpoint size. That argument invokes
  the induction hypothesis only at smaller sizes.

This proves the claim. In particular we can perform this test at
**every** σ^j b, including j = 0, and at (Y F) b for every productive
Y f. There is no induction on the nested size of the terms printed
by E and e. The exact weak head prefix is used so that a large
computation under a waiting binder is not assumed to be cheap.

## Fixed points outside all the choices

Use h = H H, H = λd a.d d σ[a], A(b) = h b. Thus h (σ a) = h a
openly. Every reduct of h b has the form M W with M closed
convertible to h and W a reduct of σ^j b for some j ≥ 0. The
weak head computation alternates H H u and (λa.H H σ[a]) u.
Allowed changes cannot hit the full M W or anything in M.
By (3) the changed W is convertible to a member u. Thus
**the changed h b still needs b**. Otherwise h u would lose b.
The same factorization would give a reduct free of b of a
positive or zero iterate on u. Those iterates all belong to
(3), taking the literal templates after each update. Equivalently
one can use the expression σ applied to its argument each time,
since contracting these applications gives the literal templates
up to beta and loss respects beta.

Take the bare call U(d) of
[Erasing the shift §2](erasing-the-shift.md#2-a-label-with-a-conditional-response).
To spell it out, use a closed normal G with G I →* F, I = λx.x,
and set

    L' = λd q a v w r.q I
    B(d) = λs.s L' G d (s s)               U(d) = B(d) B(d)
    d(t,w) = λk.k t w                      Y(t) = λa.U(d(t,h a)) a.

Variables are fresh. A mixed call B(d) B(e) contracts to
B(e) L' G d U(e), equal to F U(e). Hence it is fixed by F,
including for free labels. Using (2), and h (σ a) = h a,
gives Y(t) = F Y(t) for every closed t. This is a closed
program in t.

Track each marked B(d) B(e) through a finite reduction by keeping
the U(e) at a root contraction, increasing its generation by one.
Before the contraction only the labels can reduce internally.
Every label here is a reduct of d(t,h b) with the same b. Thus
each surviving mixed call is an allowed site as above. All its
free names are among b, both halves contain b, and the left
abstraction has variable head. The marked application as a whole
cannot supply a binder. Substitution around it copies or deletes
it as a whole.

If Y(t) = Y F with Y f productive, join U(d(t,h b)) b to
(Y F) b. Replace all survivors on the first path by X.
The result is equal to X b. This follows step by step since a
marked contraction reads X on one side and F X on the other.
So it loses b. On the other path these are disjoint allowed
changes to a reduct of (Y F) b, contradicting (3). In particular
this argument also rules out losing every mark by the join.

For injectivity, the same result about h b is exactly the
premise on edits in
[the two cuts](erasing-the-shift.md#4-the-two-cuts). Here are
the details with these simpler labels. At a join at b of two
histories for inequivalent t,s, their marked sites cannot coincide,
since the t,s operands of the labels would join. A proper nested
mark must lie in an h b field of an outer label. The code and the
tags are closed, and the head k is a local variable. After replacing
all t marks by X, each outermost remaining s mark still needs b
in both labels by the result about changes to h b. Reduce to loss
of b, using X b. All these s marks must disappear on that path,
since opening one always preserves its right label in the successor.
The same reasoning holds with s,t exchanged.

Choose N bigger than every generation on all four paths. At the
joint endpoint replace **only maximal marks of the union** at
generation g by F^(N-g) x for t, and by F^(N-g) y_i with separate
fresh y_i for s. The result has a closed reduct at x = X, with
all y_i free. Indeed replay the first erasure, reading the surviving
s calls by their powers on the y_i. Changes inside them were
swallowed by the cuts. An opening respects this reading because
the next power is preceded by F, and at the end no s mark survives.
Likewise we have a closed reduct at all y_i = X, with x free.
The perpendicularity for closed reducts used in the two cuts
now gives a closed reduct with all these names **and b** free.
One can package the y_i by projections. This step uses both open
specializations, not an inference from all closed substitutions.

Finally restore each y_i by that s call with all inner t marks
of generation j replaced by F^(N-j) x. It remains a mixed fixed
call, so its surrounding power cancels. All t marks have now
been cut, giving F^N x b by the first history. But (2) unfolds
this expression at fresh x,b into a binder and N permanent Ω
heads with a final variable-headed x application. Thus it cannot
lose x. This proves injectivity and the exact counts in item 3.

## Abundant occurrences, even with no change of closed value

For j ≥ 1 write σ^j b = V(w), where w is J applied to the intervening
R. This w needs b, by the first-component proof for (3).
At indices in Z(w) we can expose any finite number of copies of w
in a variable-headed tuple as an operand of Ω, up to beta.
Take a common reduct with that tuple and retain the Ω spine.
Every further reduction keeps the copies, each still needing b.
The same construction works for the orbit term h b, by first
moving to h σ[b]. A finite reduct of its last operand may
contain all the selected fields, even though later h steps can
update this operand again. To see persistence through these
updates use the first component of Φ. The input of J at a
fresh wrapper cannot be consumed, and at least one descendant
is present in every reduct. Likewise the proof of (3) for p u,
p u w and R, without the changes, follows a copy of the input
through every finite computation. Formally, given an additional
property on the input preserved by reduction, put all its
reducts at the base of (3) instead of b. The same induction on
endpoint size for the first assertion gives a subtree with that
property at every reduct. It works for a property mentioning b
which is stable under substitution for other names, as here.

More generally, from w construct h(V(w)), equal to h b. So an
index in Z(w) can supply U(λk.k D t (h(V(w)))) for any chosen
closed normal marker D and closed t, up to beta. The enumerator
need not recognize any of the syntax in advance. It includes
the resulting finite expression in w. At a common reduct with
the literal call, not all its marks can disappear. Otherwise
cutting at sufficiently high generation would give a reduct
independent of x at F^N x, impossible by (2). Surviving calls
carry D and b in both halves. This persists through the same
input argument as for tuples. Hence excluding the mere presence
of the relevant markers, or requiring bounded multiplicity, would
miss this example. In the proof it mattered that **some** input
copy survives away from the changes, even when other fields
can reproduce arbitrary syntax containing those changes.

## Checks and next question

From formal/ at fb829a7, Lean 4.33.1, lake build
FrontierResearch.ClosedChoices.Peel and lake env lean --stdin on
each temporary file, PASS.

* EligibleShift.lean, SHA-256
  `520bc07f12967593d3d5f20879c072a1ba1f78da65cbce855ca779816174a58d`.
  Theorems first and emit. On actual syntax the exact weak head
  segment from the two periodicity tests specializes to any closed
  F, still with a remainder satisfying the tests on its open body.
* PendingState.lean, SHA-256
  `78d460d2ccc7ca01db9b8fc60075e2c1f481fa7ed9eb7c3de5199cd951826e87`.
  Theorem two. If the head reaches the first binder and consuming
  u produces the binder with body Ω a c, an arbitrary reduct with
  the second operand w has exactly the required alternatives.
  In particular the pending case has an actual reduct of c
  under the binder. After consumption the last operand descends
  from c with w substituted. The first attempt required abstracting
  over the binder index for induction on Path.

The printed dependencies for first and two are propext and Quot.sound.
The extension to the recursive syntax, the edits and the count are
ordinary proofs. No assertion of formal verification of this example.

The construction permits every eligible closed choice as an actual
active function in the shift. What happens when the shift can also
use calls whose **labels change with its argument**, so that the
permitted changes remove the last occurrence? Outside this question
one must still handle operators with no such argument. Q001 is open.
