# Erasing one name by changing a fixed point

24 December 2026. #149. Draft base f1bcc2a. Use pure beta on
finite untyped terms. A term loses z if some reduct omits free z.
It needs z otherwise. Allow any surrounding binders and divergent
inputs. All substitutions avoid capture.

## Question and test

Suppose one fixed point loses a supplied name and another needs
it. Can the location of that name distinguish arbitrarily many
fixed points, even when no path can reach the input by head
reduction? The [earlier replication test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/replication-rate.md)
can place many changeable groups in one term. All those groups
could lie beside the name. Try to force a call of each prescribed
type **above every occurrence of the name on the same path**.
The intended conclusion is infinitude if even one such simultaneous
test fails. Check the inference from a loss to an application over
the surviving occurrence, and its persistence at free names using
temporary Lean. Test arbitrary multiplicities, leading binders,
ordered requests and changes to other calls. Then test the converse
against the [square example](erasure-counts.md). For a general
dichotomy one would have to dispense with the bound on nested
calls and also treat solutions agreeing on loss in every context.

## 1. Statement

Use any closed F and choose a closed normal Q reducing on I to
the literal F. One choice prefixes each application in F by a
fresh name and abstracts it. With I = λx.x write

    D = λd q a v w b.q I,       P(t) = λx.x D Q t (x x),
    U(t) = P(t) P(t).

Copies in this note are **whole literal** U(t)'s. A copy guards
an occurrence of z if it is the head of an application spine
with that occurrence in one of its arguments. Other terms can
intervene, even binders and redexes. On a given path the order
of guards is the order of entry into those arguments from the
root. Thus in U(a) (U(b) z) the order is a then b. In
U(a) (λx.z) (U(b) w) only a guards z.

Suppose F has finite closed fixed count. Let X be any closed
fixed point. Take any expression H(v,z) with the two indicated
inputs and possibly other free parameters. Suppose

    H(X,z) loses z.                                                     (1)

There is an N such that for every n ≥ N and input v free or
filled by any term without z, put W = H(Fⁿ v,z). The following
holds starting at **any representative** of W. Thus it holds
at every point in the intersection of the finite images of F,
including any other fixed point, by choosing a predecessor.
Assume W needs z, the only case of interest.

* Given any finite list of closed terms, with repetitions and
  without normality requirements, there is a further reduct
  with disjoint groups of literal calls, one group per list
  entry t and containing only U(t). **Every occurrence of z
  has a guard in every group.** Moreover replacing all the
  calls in any single group by X makes the result lose z.
  The same holds even if the remaining marked sites are filled
  independently by **arbitrary closed terms**.
* Prescribe also a finite word of closed terms and a rational
  ε > 0. At the same reduct **more than a fraction 1−ε** of all
  the occurrences of z see the word in order, as a subsequence
  of the guards on their own path. In addition one can require
  this of up to b specified occurrences, for any fixed b. Any
  total computable rule choosing at most b from the list of
  **addresses of free z** is allowed. Examples include the
  first, last, shortest and longest paths. No guessing a
  reduction length is needed. The extra groups for this part
  have the same single-change property.
* In particular, if some list or ordered test fails from even
  one representative at another fixed point, then the closed
  fixed count is infinite. Failure here means no such reduct
  exists. A finite search which has not found one is inconclusive.

The number N can depend on F,Q,X,H. It is independent of the
list, word, ε, b, rule, input and starting representative.
The assertion is cofinal. An individual displayed guard can
unfold and need not remain on the path in all subsequent terms.

## 2. A source of changes in each late image

The [calculation of the bare call](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/changing-arguments.md#2-a-whole-recursive-call-with-normal-halves)
works with two arbitrary closed labels. Namely

    P(a) P(b) → P(b) D Q a U(b) →* F U(b).                              (2)

The second step exposes D D Q b (D D) Q a U(b), and D selects
Q I. In particular every U(t) is fixed. Finite count implies
they all have one value V. Indeed otherwise comparing a result
by dovetailing against a fixed exhaustive list gives a total
computable nonconstant beta-invariant on closed t. Have a
waiting term compute this label at its own text and return
a closed input giving a different label. This contradicts
invariance. Here and below a numerical self-reference supplies
the text, with no recognition of arbitrary inputs by a term.

Track a whole marked call in a reduction. Exterior substitution
can duplicate or erase it. Before root contraction it can reduce
only inside the two written labels. At root contraction mark the
one U(b) in the first step of (2) as successor. It is precisely
the last argument, also when the step is under binders. Reading
the calls instead as X preserves conversion along the reduction,
since the expression after that step now reduces to F X. More
generally for a finite path take k at least the largest number
of successions along a mark. At generation j read the mark as
F^(k−j) y for y fresh. Each step still holds by conversion.
In particular, a finite loss at V in any context is also a
loss with Fᵏ y in its place for all large k. Marks at the
endpoint are closed, so this edit cannot restore z there.
This argument also works with several disjoint initial calls,
independent variables and one sufficiently large k.

Take two different normal tags, for example I and K = λx y.x.
At a common reduct of their U calls the two sets of descendant
marks are disjoint, since within either call the root is its
only redex and the tags are different. As in the replication
test, take p positive above all generations on both paths.
Cut both sets simultaneously with x,y respectively, making
a template M. Restoring either set by V gives, openly,

    M(x,V) = Fᵖ x,                    M(V,y) = Fᵖ y.                     (3)

Now H(M(V,X),z) loses z by (1). By the finite cut there is k
such that H(M(v',X),z) loses z at v' = Fᵏ w with w fresh.
Fix N = p+k. For n ≥ N use w = F^(n−N) v. Thus W has a
presentation C[V] with C[X] losing z. Explicitly one takes

    C[u] = H(M(F^(n−p) v,u),z).

All additional names are left untouched. If any fixed point
gives need at H, the cut applied to H(V,z) shows that H(V,z)
itself needs z. This last assertion needs only the indicated
fixed predecessor at every finite depth.

## 3. All the guards on each path

First suppose a term R has disjoint marked groups of calls (2),
with a single common label in both halves and at all sites within
each group. Suppose every group separately gives loss when read
as X. Leave other calls unchanged. Take a single k large enough
to cut all these other groups in each of the finitely many loss
proofs. Use one fresh variable yᵢ for group i. Form the open term
T replacing each marked call in R by Fᵏ yᵢ. Thus

    T[yᵢ := X] loses z      for each i, with the other names free.       (4)

Here Fᵏ X = X. The actual calls can be reduced to Fᵏ applied to
their respective successors by (2).

The following fact about **arbitrary** open terms T is useful.
Under (4) there is one reduct of T every further reduct of which
has every z inside an operand of a spine headed by yᵢ, for every i.

For an individual i lift the loss proof from T[yᵢ := X] back
to T. Leave a spine headed by yᵢ wherever a contribution of the
replacement can no longer be replayed. Formally allow an arbitrary
term on the filled side opposite such a spine on the open side,
and use ordinary congruence elsewhere. A contraction can be lifted
unless it is inside a masked part or consumes a binder supplied by
one. In those cases retain the spine, extending it by the consumed
argument when needed. This is the [mask projection](../../formal/FrontierResearch/BohmView.lean#L34).
Every remaining z on the open side lies under such a head, as the
filled side now has none. It is in an operand since z differs
from yᵢ. During further open reduction keep projecting in the other
direction. A free head cannot provide a binder. Copies, erasures
and substitutions into the operands preserve the mask, and the
corresponding filled reduct still omits z. Confluence now gives
one reduct working for all the indices.

In that reduct fill yᵢ by the actual successor calls. This is
reachable from R by the forward unfoldings and substitution.
Here use a common call at all sites of each group. We first
synchronize the two labels throughout each group below, so that
unfolding to the cutoff returns the very same call at every site.
The spine heads at every surviving z yield the required guards.
The edited loss persists for a single group by (4) even after
the other variables are instantiated. For the stronger independent
changes at **individual copies** in the endpoint use the following
detail. With the distinguished group filled by X and the other
names still free, the endpoint still loses z by confluence. Split
all remaining occurrences of those free names into different fresh
names. A loss at identified free names replays unchanged after
splitting, since the free names cannot supply a binder. Substitute
arbitrary closed terms there. No assumption of equal fillings for
different sites remains.

## 4. Finding the different groups

For pairwise different normal tags tᵢ, take a common reduct of
the starting representative and all C[U(tᵢ)] from §2. Follow
the marks separately. They are disjoint in the union by the same
argument as for (3). Changing one group to X gives C[X] up to
beta. Apply §3. Repeated or nonnormal prescribed labels take a
little more care, particularly for controlling the order. The
next construction handles all cases together.

Use one private waiting tag per requested group, including extra
groups for §5. They run the same search. We give implementation
details because we require **literal** results, even when two
desired labels are convertible or have no normal form. Adapt
[the normal stages](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/binder-return.md#a-waiting-program-with-a-specified-failure-path).
Write

    B = λd c n.c I c n d I,       L(i,s) = B B A numeral(i,s),

where numeral(i,s) is a Church numeral encoding index and stage.
A is closed normal. With c,d fresh let A I c numeral(i,s) d
compute one of the following normal results.

* Pending gives λu.d d c numeral(i,s+1).
* Success for a requested closed text Z gives λu.Z°(u), where
  the translation prefixes each application by u, as for Q.

Only finitely many possible answers Z are used. Select the whole
normal template by a numerical test. Obtain A by the same guarding
translation on the implementing program. The numerical recursion
theorem supplies the search with the texts using this A, since
constructing A from a proposed numerical program index does not
run that program. Conversion to the indicated normal result gives
a forward reduction. Specialize c,d to A,B and use the trailing I.
Thus a pending stage reduces to the next stage and a successful
stage reduces to **the specified syntax** by removing just the
guards. This does not require Z to terminate.

At stage s simulate the common search for s steps. Require the
search, before actually reporting a witness containing written
stages, to spend more steps than the largest stage number in that
witness. A finite padding loop suffices. Hence on success **every
stage cited in the witness** reduces to the prescribed answer for
its index. There is no assumption about reversing internal work
that went past a success.

Run two searches by dovetailing with one common first-result rule.

1. Look for an equality of L(i,0) and L(j,0) at different indices.
   If this wins, reply at all indices with distinct normal numerals.
   This event cannot win, by confluence.
2. Seek a reduct of the specified starting term as in §3, with
   disjoint marked groups headed by calls U(L(i,s)) at written
   stages. Require every free z to be guarded by every group.
   Include finite loss proofs after replacing group i by X and
   the sites of all other groups by independent fresh names.
   These are tests of finite syntax and finite reductions. On
   success assign the requested labels as in §5.

Suppose the joint search does not return. The initial waits are
pairwise inequivalent by the first search. Every reduct of L(i,0)
reduces further to a stage. Indeed the only redex at a stage is
B B and each transition starts by contracting it, thus taking a
complete development. Projecting a competing finite reduction in
parallel rounds past that development and then the rest of the
transition leaves at most one fewer competing rounds. Induct.
The stage number can afterwards be increased arbitrarily.

As in §4's first paragraph join all C[U(L(i,0))] with the starting
representative, tracking marks. Within a group the surviving calls
are disjoint. Opposite marks cannot coincide since the labels
would join. Any proper nesting puts the inner mark inside a label,
since the rest of each half is normal and an inner marked call
is itself a redex. Advance the labels of each outermost call to
stages without contracting its root. Track all other groups too.
An inner mark cannot remain, because B B has a three-binder
operator while the marked root has a one-binder operator.
Synchronize both labels throughout each remaining group to one
common stage. The loss tests still hold by the reading in §2.
No entire group disappeared, since otherwise W would lose z.

Apply §3. Unfolding one of the synchronized calls to F applied to
itself keeps the same written stage in the successor. Thus the
result, with the finite loss proofs there, would be a witness
in the second search. This rules out permanent waiting. When the
second search wins we need only the actual finite witness, not
disjointness for arbitrary reductions of the now successful waits.

## 5. Choosing the order after seeing the paths

For the requested list assign one group to each entry, and give
that group exactly the indicated label at the successful reply.
For an empty word no more work is needed. Otherwise let the word
have length l ≥ 1 and reserve further disjoint sets of indices.

First reserve b blocks of l indices each. Apply the specified
computable rule to the addresses in the finite witness. For
each chosen occurrence use its own block. Take one guarding call
per index of that block on its path. Sort those l calls along the
path. Assign the word in order to the corresponding indices.
They cannot tie. Each is the head of a spine at a separate
entry into an argument, and a single head cannot belong to
two indices. Different paths can use different orders.

Then reserve r further blocks of l, with (1−l^(−l))^r < ε.
Give each index in these blocks an independently uniform random
letter from the l **positions** of the word. At any one z fix
one guarding call for each of the indices. In each block the
chance of matching the word in path order is at least l^(−l).
The blocks use disjoint indices. The expected fraction of failing
z occurrences is therefore less than ε, regardless of dependence
between paths. Find a good assignment by finite enumeration.
Unused groups may receive any letter. No randomness is required
in the search program.

Reduce both labels of every selected call as directed. The
addresses of z and the orders of the guarding spines are unchanged
since this work takes place entirely in closed labels. The
open loss proofs in the witness are unaffected, since they use
X or a free name in place of each marked call. This proves §1.

An extra consequence is that if there is any uniform bound on the
number of free z occurrences in reducts of one starting spelling,
the word test applies to **all** of them. There is no such bound
assumed in §1. The proof cannot simply choose b as the number of
occurrences in a witness obtained after choosing b. Even for a
collection of finite permutations of the groups, all possible
orders might occur. For the word of two different letters, an
order putting every occurrence of the second letter first then
fails. This limits the assignment argument, without supplying
a lambda counterexample to a stronger claim.

## 6. Check and limits

From formal/ at draft f1bcc2a, Lean 4.33.1, lake env lean --stdin,
external input SpineCover.lean, SHA-256
929f6e1ec18109923fb8736dd6e0c2ee090e23d10edd51904ff3955db5f8c793.
SpineCover.allGuards checks the open-term step of §3 on the
project's lambda syntax. Test uses an arbitrary substitution
fixing all variables but one and a forward reduction to a term
omitting the designated name. Visit follows any one occurrence
of that name through applications and binders, adding exactly
the head indices on each descent to an operand. The conclusion
holds on **all** further reducts before the names are filled.
The reported axioms are propext and Quot.sound. The other steps
are ordinary arguments, pending independent review.

Finite count gave one V for all closed tags. This alone also
gives the collision for (3). Thus constancy of this particular
tagged family suffices. The [square example](erasure-counts.md#3-building-one-operator)
has a constant solution and one needing its argument. It has
infinitely many beta solutions. In applying that control one
must check **which** tagged calls have been made equal.

## 7. A control with the literal probes

Here is a version of that example with exactly the chosen normal Q
built into the instructions. This avoids inferring that a probe
constructed from compiled syntax is the value of a pointwise
fixed-point combinator at the original operator.

Use Scott zero o = λa b.a and the template s(i) = λa b.b i.
Use c,l,r for the three ternary projections. Write δ = λx.x x.
With parameters d,j put

    Zⱼ = j δ δ,          Cᵢ = j d d j i c,          C = Cₒ,
    Lᵢ = j d d j i l,    Rᵢ = j d d j i r,
    A(d,j;x) = Zⱼ (C (C (Zⱼ x))),
    G(d,j) = λy b.A(d,j; y (y A(d,j;b))),
    Q(d) = λu.G(d,u).

In expressions such as y A(d,j;b), A(d,j;b) denotes one term
in operand position. Write P(d;t) for the half of §1 using Q(d).
Take a fixed closed normal E such that E I enumerates all closed
terms up to beta on Scott numerals. This exists by guarding a
closed syntax enumerator as for Q. Let t = j E j n and put

    T(d,j,i) = i C (λh.h (λw.Zⱼ (Zⱼ w))
                         (λn w.Zⱼ (j P(d;t) P(d;t) (Zⱼ w)))).

In the last branch t uses the bound n. Finally put

    B = λd j i k.k (λw.Lᵢ (Rᵢ w))
                   (λw.Cₛ₍ᵢ₎ (T(d,j,i) (Lᵢ w)))
                   (λw.Rᵢ (Cₛ₍ᵢ₎ w)).

Each template is expanded literally. B is normal, since all the
active heads in its body are variables. This uses the j before
the two halves. From now on set d = B and j = I. Then Q(B)
is closed normal too. Take F = G(B,I), so Q(B) I → F **literally**.
Abbreviate A = λb.A(B,I;b), Z = I δ δ, and write
Tᵢ for the actual instructions. Here Z is convertible to Ω.

Use composition on a free operand for the next calculation. By
the three rules for Cᵢ,Lᵢ,Rᵢ in [Links §2](composition-links.md#2-a-programmable-equation-for-unary-compositions)
we have C Tᵢ C = C². The zeroth instruction gives C³ = C².
Consequently C² Tᵢ C² = C². The next instruction is Z Z, and
the others represent all Z U(t) Z by the enumeration. Sandwich
these identities between Z's to get

    A A = A,                         A U(t) A = A.

But U(t) is fixed by F, so U(t) = A U(t) U(t) A by (2).
It follows that A U(t) A = U(t). Hence all U(t) equal A,
as required. All these terms reach a binder, so abstraction
of the equality at the free operand recovers the term by beta.

**Dependence check.** Take words on b of the letters Cᵢ,Lᵢ,Rᵢ,
Tᵢ, Z, Ω, U(t) and I P(B;t) P(B;t) for arbitrary closed t.
Each nonempty word has a positive weak head block to a nonempty
word, retaining a word (possibly just b) as last operand at
every stop. For the first three letters these are precisely the
three displayed bodies in B. For Tᵢ select the branch by the
Scott counter. This gives C, two Z's or Z followed by the last
letter and Z. The guard Z gives Ω, which repeats. The last
letter becomes U(t), and U(t) w reaches A(B,I; U(t) (U(t)
A(B,I;w))) by (2) and the literal decoding. At no point in
these steps does the operator need to inspect w.

By weak head factorization to an exact reduct, the right child
of the resulting application is a reduct of that last operand.
A smallest b-free endpoint from any word would therefore contain
a smaller such endpoint, impossible since the empty word b has
none. In particular A b needs b. Now A and λb.A I are fixed
by F, using idempotence. The latter loses b on application.
Thus the test applies with H(v,z) = v z. It even applies to
**every** closed abstraction X equal to its own square with A
as two-sided unit, since all such X are fixed. There are infinitely
many by [Simultaneous idempotents §3](simultaneous-idempotents.md#3-below-an-idempotent-and-outside-an-enumeration)
applied with E there equal to A. This is a control for the
test, and gives no finite count above one.

For a finite check from the repository root run

    python3.12 -B experiments/resolution/nested_guards.py

With Python 3.12.5 it checks normality of B and Q(B), literal
decoding, the three nine-step word transitions and the Scott
selection at indices 0 through 11. At indices 2 through 11 it
also checks the one step entering the literal call and its
eleven-step expansion on an operand. It uses a fresh symbol
for the normal enumeration program E, which is not entered in
these transitions. It uses the syntax utilities of
[supply_windows.py](../../experiments/resolution/supply_windows.py).
This checks those paths only. The coverage and counting arguments
are informal.

For the unrestricted problem the outstanding issue is how to
handle operators passing every such test. In particular, can a
failure of loss transfer force an injection **without** a bound
on these nested occurrences?
