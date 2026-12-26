# A single labelled term tests every power

24 December 2026. [Question on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8032630703).
Draft base 948bef5. Pure beta on finite terms.

**Update, 26 December 2026.** The [collision argument](root-cover.md) shows that if a and b are closed, a ≠β b and U(a) =β U(b), then some positive power of F has a root-active cover. It also handles nested calls, using only two observations where the open equations in §3 may fail.

## Question and route

Can the [finite cover required for the transfer](guards-under-binders.md)
be forced for some power? Try cutting a recursive call at free
label t. A surviving call may lie under a divergence which
uses that very call. Cutting just past the last generation
in a proof **need not preserve divergence**. A whole fixed
tree can be infinite even if all the uses of t are protected.

The way around this problem uses two placements of the input.
First factor the approximation through slots which are
unsolvable **only at one fixed value**. Then exclude a first
input anywhere in the Berarducci tree. Use that result inside
each of the former slots. This gives an equivalence even with
infinite trees. The open part is whether a candidate with
finite nonunique count can fail the test, not the equivalence.

## 1. Three tests

Use any one of these classes C throughout a test. Treat
externally bound names of a subterm as free.

1. Unsolvable terms, having no head normal form (a finite
   lambda prefix followed by a variable with arguments).
   Unbounded leading lambdas are allowed.
2. Terms having no weak head normal form, so not even an
   initial lambda can be reached.
3. Root-active terms. No reduct displays a variable, a
   lambda or an application with an operator having no
   abstraction reduct.

They are listed in decreasing order of inclusion. They are
beta invariant and stable under substitution. For the first
two assertions about substitution use head or weak head
factorization, or [the arity lemma](../../formal/FrontierResearch/HiddenDemand/Arity.lean).
For the third, weak head reduction of a root-active term
contracts at the root infinitely often. Otherwise the final
application root has an operator unable to reach a lambda,
or a weak head form has been reached. Conversely, if one
of the three displays is reachable, the weak head path
eventually has it by factorization, so cannot contract at
the root infinitely often. The infinite root contractions
replay after substitution.

Say T is **covered in z** for C if in some reduct every free
z is inside a member of C. No such occurrence is required.
One can equivalently use a beta-equal presentation. Indeed,
if a marked subterm is unsolvable and supplies a lambda to
a surrounding redex, the result of that application is still
unsolvable. A head normal form after supplying arguments
would give a head normal form before doing so. Mark the whole
result. In the other two tests the marked subterm cannot
supply a lambda. All other steps preserve coverage by internal
reduction, substitution, copying and erasure. Binders can be
renamed to avoid capture. Now apply confluence. In particular
coverage of Fⁿ(z) persists at higher powers by placing that
term inside further copies of F.

Take [the literal call of §2 here](nested-guards.md#2-a-source-of-changes-in-each-late-image):

    I = λx.x,        D₀ = λd q a v w b.q I,
    P(t) = λx.x D₀ Q t (x x),          U(t) = P(t) P(t),

where Q is closed normal and Q I reduces to the specified F.
A normal code is available by putting a free name in front
of applications and abstracting it. Use a single choice of
code throughout. We have U(t) = F(U(t)) even at the free t.

**Theorem.** Suppose U(a) = U(b) for distinct closed normal
a,b. Let V be the common closed class. This hypothesis holds
for every choice of such a,b if the fixed count is finite,
by the closed range argument in the linked note. Under just
this collision, the following are equivalent for each C:

* Some positive power Fⁿ(x) is covered in x.
* U(t) is covered in the **one free label** t.
* For some k ≥ 0 one has, openly, a factorization

      Fᵏ(x) = B(D₁(x),…,Dₘ(x)),                                       (1)

  where B is a closed context and at V each Dᵢ(V) is of
  the form λy.Aᵢ with Aᵢ in C. Here y is any finite list
  including an empty one, possibly different for each i.

Moreover even just taking all Dᵢ(V) unsolvable in (1)
forces **one common depth for the entire Berarducci tree**
of H(Fⁿ x) at every observer H. There is no restriction
to a finite tree, a finite view, closed leaves or a single
choice of input. The depth works even when all observed
differences would have to be behind an operator that
cannot reduce to a lambda.

For comparison, [Hidden demand §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/hidden-demand.md#5-one-depth-for-a-tree-with-applications)
obtains uniformity from an unsolvable fixed point.
[Uniform views](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/uniform-views.md)
uses extension or compatibility of Lévy–Longo trees.
[Permanent cuts §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/permanent-cuts.md#5-a-cut-at-root-active-subterms)
gives the earlier root-active obstruction for F x a zero.
Here the fixed point itself can be solvable with an infinite
tree. We need the condition on the **slots at V**, or the
equivalent test on U(t).

## 2. A comparison with two lists of variables

A Berarducci tree displays the three possibilities of test 3
and recurses on the children. If no such display is reachable
the root is bottom. Every display persists along reductions,
with separate reductions at its children. Confluence makes
the tree beta invariant. Use the same convention under
binders and with free names.

Let R(v,w) be any term with two lists of independent variables
of length m, allowing other names. For a tuple c of closed
unsolvables suppose

    R(v,c) = R(c,v)                                                    (2)

at the independent v. Then no v or w occurs in the Berarducci
tree of **R(v,w)**. Moreover changing the v,w by arbitrary
fillings, possibly open, with fresh names where needed, does
not change that tree.

Here are details justifying the test at permanent applications.
At the root, a variable head from either list with any number
of arguments is impossible. Otherwise one side in (2) retains
that free head. The other applies an unsolvable to a list
of arguments, possibly containing the free head elsewhere.
Such an application cannot reach a variable head. The same
argument applies to any reduct. At a lambda, compare bodies
at the same fresh name by confluence.

Now suppose we have an application M N with M a zero (no
abstraction reduct). If any filling could turn M into a
lambda, its weak head computation with the lists left free
would first have to expose a list variable. It cannot reach
a lambda without doing so, and a different variable head or
an infinite weak head reduction would persist on filling.
But a list head in M gives one in M N, already excluded.
Thus M stays a zero on **every** filling. In particular
both sides of (2) at this application keep their application
roots. Comparing at a common reduct gives (2) for each of
the two children separately. All assertions therefore hold
down any finite address. A root-active bottom persists under
substitution, and the exposed binders and remaining variables
persist as well. This proves both conclusions, also for
infinite left branches.

## 3. From slots at V to a uniform depth

Use [the two open equations from the collision](nested-guards.md#2-a-source-of-changes-in-each-late-image).
They give p ≥ 1 and a closed M with

    M(x,V) = Fᵖ x = M(V,x)                                             (3)

at free x. To recall why, take a common reduct of the two
literal calls. When a call contracts at its only redex,
mark the final recursive argument as successor. Follow
exterior copies and erasures and increase generation on
a succession. At the endpoint the two sets of marks are
disjoint since the normal labels differ and every proper
subterm of a marked call is normal. Cut each mark of age
j to F^(p−j) applied to a variable for its set, with p
above all ages. Restoring one set by V gives back the
original reading there up to beta. On the other set
the successor rule reads as the defining iteration.
This yields (3).

Given (1), put c = D(V) and

    R(v,w) = H(M(B(v),B(w))).

Here H is an arbitrary context, with parameters allowed.
Since B(c) = Fᵏ V = V, (3) gives both sides of (2) equal
to H(Fᵖ(B(v))). Therefore by §2 that term has a Berarducci
tree without the v and the tree is independent of every
substitution for v. In particular with v = D(x) this is
the tree of

    H(F^(p+k) x).

The tree has no x, and is the same at V and at every
other input. This holds for **all n ≥ p+k** by substitution.
It works separately with H the identity, with any Dᵢ as H,
and with arbitrarily many further arguments. It does not
use monotonicity of the Berarducci tree in a bottom input.

For the literal open expressions the first weak head display
at every reached node also takes the same number of weak
head steps before and after filling x. Indeed before that
display the deterministic contractions replay identically.
A newly enabled contraction at the head would have needed
a first x. At a permanent application a newly enabled
binder in its left child would give the same obstruction,
as in §2. Infinite head reductions replay step by step.
Here we use absence of x in the tree of the literal open
expression, **not** invariance of costs under conversion.

Now take H = Dᵢ. At the free x the term Dᵢ(F^(p+k) x)
has the same tree as Dᵢ(V). Read off the same finite
lambda prefix in (1). Membership of its body in C is
determined by the tree. For unsolvability one tests for
a finite prefix of lambdas followed by a variable head.
A head with arguments is a finite left chain of permanent
applications ending at a variable. For weak head divergence
test also for an initial lambda. Root activity is exactly
bottom. Thus each Dᵢ(F^(p+k) x) is covered in x. Put these
in B to see that **F^(p+2k)(x) is covered**. This proves
the delicate implication of the theorem.

## 4. Testing the free label

If Fⁿ(x) is covered in x, insert U(t) for x. All t are now
in covering subterms, since the original expression had no
t. Substitution preserves membership of the subterms in C,
and Fⁿ(U(t)) equals U(t). Hence U(t) is covered.

Conversely take a finite reduction of U(t) witnessing coverage
and follow the designated calls as in §3. Every remaining
one lies wholly inside a covering site. Indeed each contains
the free label t and has only normal proper subterms, none
of which can be unsolvable. Choose disjoint covering sites
by taking the outermost ones. They can refer to any binders
in scope. Specialize the label to a throughout this history.
Every selected site stays in C.

Cut the surviving calls in the specialized endpoint to
F^(k−j) x at their respective ages j, for one k at least
as large as every age. This gives a presentation of Fᵏ(x)
by exactly the successor argument for (3). The covering
sites retain their positions, **without any claim yet that
they stay in C**. Abstract all their surrounding binders
in their contents to form Dᵢ(x). Replace each site in the
exterior by a different variable applied to those same
binders to form B. There is no other x. This is (1) by
ordinary beta contraction. At x = V all cut terms equal
the actual U(a), so the extracted bodies are in C there.
This finishes the equivalence.

The same proof uses a reduction **at a closed normal tag**
if just the surviving designated calls, rather than all
occurrences of a free t, can be covered in that reduction.
In particular if one power is uncovered at every exponent,
no such history exists for either normal tag of the
collision. This assertion refers to the descendants of the
initial call, not to all literals found at the endpoint.

## 5. Consequences and limits

* A finite Böhm tree of V suffices for test 1, a finite
  Lévy–Longo tree for test 2, and a finite Berarducci tree
  for test 3. Display that tree in a reduct of U(a),
  taking subterms in C at the finitely many bottom leaves.
  Such a display follows by separately reducing the children
  of each exposed node and stopping at bottom. A surviving
  designated call has a redex at its root. It cannot be
  made of displayed constructors alone, and no C leaf can
  be strictly inside it since its proper subterms are normal.
  Thus the whole call is under a C leaf and the closed-tag
  version of §4 applies. Compare the earlier
  [finite display splits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/permanent-cuts.md).
* More generally a successful test 2 yields (1) of
  [Guards under binders](guards-under-binders.md#1-statement),
  including the exact closed least-period correspondence.
  For test 3 the same construction takes all actual marks
  root-active. In the final row calculation there can be no
  surplus arguments at a leading variable vⱼ, since the
  body on restoring D must be root-active and a surplus
  gives a permanent application. A weak-head divergent
  terminal row which was not root-active would likewise
  expose a permanent application. Its operator is a zero
  and cannot be variable-headed, since otherwise the row
  would reach that head too. The operator stays divergent
  at the head on restoring D. This contradicts root activity
  after restoration. Thus the terminal bodies are root-active
  and replacing leading calls at exactly their arities
  preserves that property. This extends the reduction to
  root-active systems to every successful test 3, including
  infinite trees.
* If all positive powers fail one test, then in **every**
  reduction of U(t) some designated descendant has no
  ancestor in C, counting the site itself as an ancestor.
  Along successive full developments there is an infinite
  chain of such descendants. At each stage there are finitely
  many choices. A descendant of a covered call stays covered
  by the preservation argument of §1, even when the call
  takes a successor step. Apply the finitely branching tree
  lemma. Following one of the occurrences of the free tag
  in each new call back through the duplicated right half
  gives a trace of t. The tag is never used as an operator
  along the chosen trace. With a free t the only way to
  change a marked call is to fire its root. The right half
  is substituted for both occurrences forming its successor.
  On a finite prefix trace the chosen label back through
  these literal copies. Compactness gives a compatible
  choice for the infinite chain.

For the last consequence at test 1 compare the scope problem in
[Polonsky, *Proofs, Types, and Lambda Calculus*, §6.6, Conjecture 64](https://www.skolemmachines.org/related/a.pdf#page=115)
(4 December 2010 text). The issue here is very specific. Can
a label survive indefinitely in normal halves on an uncovered
trace while **every closed label gives the same beta class**?
Even if the given two labels coincide in value, new closed
copies can come from sources unrelated to the trace. The
cited scope statement is presented there as a conjecture,
and none of the argument above assumes it. The finite range
construction in §6.5 uses equality in the theory H, including
collapse of unsolvables. It does not give a finite nonunique
count of beta fixed points. A directed return with a permutation
of variables is also much more restrictive than an arbitrary
pair of reductions to a common term.

## 6. Check and conclusion

Temporary SlotAxes.lean, SHA-256
11b83d970d8e61ae76edcf76cb8c94e35e2b4e037f19c9fff1fad6cfa4d43f4e.
Lean 4.33.1 from formal/ at 948bef5, with the existing
FrontierResearch.HiddenDemand.Arity dependency built, using
lake env lean --stdin. PASS. SlotAxes.noTouch excludes every
finite address to a marked variable by reductions, binder
descent and either child of a permanent application, under
the paired assignments in §2. SlotAxes.protect checks that
the operator of that application remains a zero on **any**
assignment to the marked names, retaining the others as
variables. This includes the possibility that the two axes
pair a name with an unsolvable in different directions at
different positions. The imported arity result uses finite
head normal forms without a restriction on their operands.
Axioms propext and Quot.sound. The choice of slot terms,
mark tracking, and the power equivalence are ordinary
arguments pending independent review.

This result reduces the power test to one labelled call. It
does not decide coverage of that call, and on the positive
side we still need the count of all solutions of the
resulting systems. On the negative side the next question
is whether the indicated uncovered trace can coexist with
agreement at all closed labels.
