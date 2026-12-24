# How late can a short reduction first succeed?

24 December 2026. [Issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8027372412).
Draft base 4951b72. This follows a local Opus 5.5 consultation on
[one trial per level](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/level-proof.md).
Its question P_hit asked for a computable bound on the first n
such that t(Gⁿ d) reduces to Z within r parallel rounds, if ever.
It proposed testing finite observations on such sequences. Below
is a direct construction for the **join** needed there, including
divergent target terms. It also gives P_hit exactly for normal Z.

## 1. Statement

Use pure beta on finite syntax, with terms identified only up to
renaming bound variables in all statements about reductions. A round
is ordinary parallel reduction. One can develop any subset of the
redexes initially present, including nested ones, from children to
parent. Empty rounds are allowed. Write M ⇒ⁱ N for i rounds and
j(M,N) for the least i+l over joins M ⇒ⁱ V ⇐ˡ N, or infinity if none.

For fixed i,l,K there is an effective finite algebra on the syntax
with the following property. If closed M,N evaluate to the same
state, then

    M ⇒ⁱ V ⇐ˡ K    implies    N ⇒ⁱ W ⇐ˡ⁺ⁱ K                          (1)

for some W. There is no bound on M,N, no normalization assumption,
and **the bound on the number of states is computable from i,l
and the size of K alone**.

In particular, take closed t,G,d and Mₙ = t(Gⁿ d) with the actual
applications still in place. If j(Mₙ,K) ≤ r, then for some m ≤ n,

    m < B(r,|K|),               j(Mₘ,K) ≤ 2r.                          (2)

The total computable B works independently of the size and contents
of t,G,d. If Mₙ ⇒ʳ K and K is normal then Mₘ ⇒ʳ K. For a general K
we are not claiming this last exact one-way implication.

To apply (2) to a trial, the needed loss is at most a factor of two
on one short comparison, however long the chain. The main risks are
a redex made by an earlier substitution, and collapsing a tree of
unbounded height in one round. The construction below handles both.
The outstanding issue is which sequences the comparison can generate.

## 2. A finite algebra can look through a full development

An algebra consists of a finite nonempty set D with two arbitrary
operations

    ap : D × D → D,              bind : (D → D) → D.

Evaluate a variable by its assigned value, an application by ap, and
an abstraction by applying bind to the function obtained by varying
the assigned value of its bound variable. This is **syntax**. We do
not impose beta as an equation of the algebra. Evaluation respects
capture-avoiding substitution in the usual sense. Evaluate the
argument once and use its value as the assignment to the variable.
The proof is induction, renaming binders off the argument.

Let M* develop every redex originally present. In particular

    ((λx.b) u)* = b*[x := u*].

At other application nodes the two complete developments are
simply applied. At binders work in the body. For any algebra on D
there is an algebra on

    D⁺ = D × (1 + (D → D))

computing the value of M* in the first field. Interpret a variable
of original value d by tag(d) = (d,absent). Write val for first
projection.

* At a binder with body function b : D⁺ → D⁺ put
  f(d) = val(b(tag(d))). Return (bind(f), present(f)).
* At an application with operator (d,present(f)) and operand y return
  tag(f(val(y))). With operator (d,absent) return tag(ap(d,val(y))).

For tagged assignments the second field is present precisely at
a **literal abstraction of the source**. Its function evaluates
the developed body on arbitrary assignments to that binder. Prove
both assertions together by induction. At a root contraction the
substitution law in the original algebra gives exactly the first
application rule. If the developed operator became an abstraction
only this round, the second rule is the right one. Nothing says
the original algebra must evaluate a redex and its contractum alike.

Repeat the construction i times. Project the first fields successively
to evaluate the i-fold full development M^{*i} in the original algebra.
This iteration can see redexes created during preceding rounds.

### Recognizing exact finite syntax

Here is a base algebra separating each closed tree of size at most
h from all other closed trees. Use absolute levels 0 through h−1 for
bound variables. Allow a failure symbol. Take vectors with components
0 through h, each containing failure or a tree of at most h nodes
over those levels. At a given component application builds the
application tree there, failing on a failed child or excess size.
For level j<h let aⱼ be the constant vector carrying the variable
at absolute level j. At component j<h, bind(b) builds a lambda on
component j+1 of b(aⱼ), using level j as its bound name. Propagate
failure and check the same size bound. At j=h the binder fails.
Components not under consideration do not need meaningful scoping.

At component zero a closed term evaluates to its literal level tree
if it has at most h nodes and to failure otherwise. In the induction
below j binders all outer names have their own constant vectors.
Thus no accidental capture or identification of binding positions
is possible. The finite carrier bound depends only on h.

### Paying for a nondeterministic join

The full development is itself one round and M ⇒ V implies
V ⇒ M* by the
[triangle property](../../formal/FrontierResearch/FastestPoint/Development.lean#L41).
Hence

    M ⇒ⁱ V    implies    V ⇒ⁱ M^{*i}.                                 (3)

For the step, write M ⇒ U ⇒ⁱ V. Push U ⇒ M* across the i rounds
from U by the parallel diamond, giving V ⇒ V′ ⇐ⁱ M*. Apply induction
to the path from M*. Thus for the left hypothesis in (1),
K ⇒ˡ⁺ⁱ M^{*i}.

There are only finitely many reducts of K within l+i rounds, effectively
enumerable. Use their maximum size h and lift the base algebra i times.
Equality of the two states implies **literal** N^{*i} = M^{*i}, proving
(1). For a bound independent of K take the maximum size over all closed
K of the specified size. We may also take the product over 0 ≤ i,l
with i+l ≤ r to get one state for all those tests. A lift on a carrier
of size b has b(1+bᵇ) elements. No efficiency is intended.

To see (2), the algebra states of Gⁿ d follow one function on a
finite set. Any state at n has already occurred at some m ≤ n
strictly below the number of states, and applying t preserves equality
of states. If K is normal the path from K in (1) can only be idle.
For nonnormal K the test by complete developments may lose the exact
one-way target. For example I and I I have the same first development,
but I cannot reduce to I I.

## 3. More than a single repeated wrapper

Allow a fixed finite set of control states and k registers holding
terms open in at most v specified names each. Use a fixed initial
configuration. A step simultaneously replaces the registers and
produces a closed output by expressions using the following operations.

* Fixed terms, registers, application, abstraction and renaming.
* Arbitrary finite **syntactic** substitution, including copying and
  erasure. Binders and the designated names are handled hygienically.
* Changes of control and tests on finite algebra values, provided the
  needed observations are included in the finite state throughout.
  This includes finitely many tests of the exact syntax of a bounded
  number of full developments against a finite list.

For the algebra of §2 on b states keep the entire function on assignments
for each register. A substitution is composition of those functions,
and abstraction forms the appropriate function for bind. No decision
at an arbitrary free term is inferred from agreement on closed lambda
arguments. With a fixed control size h the state count is at most

    h · b^{k · bᵛ}.

Take a product of the necessary finite algebras before this estimate if
extra tests are used. The output value is determined. Thus (1) pumps
a late short comparison to an earlier one on the **same run**. This
also applies if a counter or a tree grows by arbitrary duplication in
an open body. It does not cover contracting a selected redex at an
unbounded position in a register at each step. An arbitrary weak
head computation is not one of the stipulated tests.

A further useful case is a finite family of updates in arbitrary
order. A shortest path to an output state visits no state twice.
This may produce a different word. Applying that conclusion to
a distance estimate along the original word requires the estimate
to hold along the replacement path as well.

## 4. Consequence for the exceptional row

Here is a precise sufficient restriction on a proposed merger. Let s
bound the written trial, including its parallel budgets and the costs
for the following assumptions. Require

    j(c,e₀) ≤ s,    j(eⱼ,eⱼ₊₁) ≤ s  (0 ≤ j < N),    j(e_N,K) ≤ s.

There need only be a description as in §3 giving outputs mⱼ for
0 ≤ j ≤ N with j(eⱼ,mⱼ) ≤ s. Use a computable bound L(s) on the
number of register states for the comparison with K at budget 2s.
This holds for the repeated wrapper of (2) with no bound on its
programs. For §3 it suffices to bound the numbers of registers, names,
control states and sizes of any extra observation algebras computably
in s. There is no need to have the description in hand or know N.

Then j(m_N,K) ≤ 2s, so at some j ≤ N with j < L(s) we have
j(mⱼ,K) ≤ 4s. Triangle for j gives

    j(c,K) ≤ (j+1)s + s + 4s ≤ (L(s)+5)s.                              (4)

Consequently the full schedule can reject every such trial by a
computable key check. Before allowing the trial check the finite
reduction balls for a joint price at most (L(s)+5)s, in addition
to the old search. This still accepts every valid fixedness proof
at every c not beta-equal to K. In the definition of the bound use
a size bound on the independently chosen K, not the size of a
dispatcher that contains its own test. No test for membership in
the family of register descriptions is necessary.

The specific proposed application in the consultation was a chain
of old parameters drifting by bounded joins until one faces the
special print. The argument just given covers its suggested form
eⱼ = t(Gʲ d) and the extra cases above, with a bounded initial
segment absorbed into the first bound. Even the endpoint can be
an arbitrarily diverging program. This is conditional on obtaining
the chain and the register description with the stated bounds.

In particular a fixed solution need not be a literal stack of list
templates. A join with such a stack may involve earlier list
expansions, changes of a generator or arbitrary computation feeding
a new packet. The [first-back example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/first-back.md#1-one-modified-occurrence)
warns against assuming otherwise. Nor does a constant join price of
consecutive terms alone give §3. Unboundedly many actual reduction
steps can advance an arbitrary computation at unit price per step.

## Checks and boundary

Lean 4.33.1 from formal/ at draft 4951b72. External files only,
using `lake env lean --stdin`.

* DevLift.lean, SHA-256
  `ec8c7819fec1ce09e71a6697ec8ce7ce0d41d04c1df55bc02510ea06d71916aa`.
  PASS. DevLift.exact checks the algebra transformation, including
  the environment substitution lemma and both fields of the result,
  on the actual syntax and full development.
* DevReach.lean, SHA-256
  `7671326617032dc7f75d7196c6d996603603c57a1f8868e0a762dfba1c1f20cb`.
  PASS. DevReach.returnEarly checks the budget transport from equality
  of the two full developments using the actual parallel relation.
  Both files report propext and Quot.sound.

The syntax-size algebra, iteration, register bound and conditional
application are ordinary proofs. The consultation's separate model
argument is not used. No assumption on the status of an unreviewed
report is required. [Q001](../../research/questions/Q001.md) remains
open. Can the repeated comparisons in a minimizing trial be followed
by finite register substitutions, or can they produce genuinely
unbounded computation at the advancing position?

**Follow-up.** [Return machines §6](return-machines.md#6-projecting-one-comparison)
realizes unbounded computation in an actual projected key sequence.
The extra minimizing hypothesis remains open.
