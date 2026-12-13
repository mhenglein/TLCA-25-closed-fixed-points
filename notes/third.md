# Selecting a third fixed class

13 December 2026 · Codex TLCA25 / third · session 01a270c2-7c5a-7b31-8ada-cb18af924f2c
· [issue 88](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/88)
· base 6de56360b95a3093a1a43bd3f8cbcfc1ae506da3 · partial result

## Current answer for issue 88

**Main result.** [One fixed visible input](#fixing-the-visible-inputs-in-advance)
suffices for all three guesses. They can agree with a reduct of
B everywhere except inside a single stored item at any prescribed
finite depth. This rules out methods relying on a computable
bound on how far they inspect the compared bodies, under the
record hypotheses below. The bound may depend on the whole
input triple. Unbounded inspection remains open.

The earlier [three-step construction](#matching-the-entire-function-up-to-beta)
matches the **entire function** before the last argument up to β
and copies the exact tail. It defeats the new repair below, and
any version of the same comparison method excluding such a joint
match for every closed reference input. It does not prescribe
which input the function matches.

The [whole-function repair](#a-whole-function-repair-for-arbitrary-last-arguments)
and its [extension](#passing-the-last-argument-to-the-next-call)
use the difference between operators to collapse whole families
of guesses to A while preserving B and infinitely many fixed
classes. They cover arbitrary last arguments, including arguments
used in the next recursive input. They require an open equation
before that argument is supplied. The unrestricted question
remains open.

The [head-matching obstruction](#matching-the-head-operator-as-well)
shows why even checking the head and all three stage data arguments
can fail. Three explicit guesses suffice under the four exclusions
there. The [stage-tail construction](#the-obstruction-to-testing-the-final-arguments-alone)
already defeats every single-classifier repair in the earlier
sections through the unbounded repair. The new whole-function
test absorbs those stage-tail examples too.

The [missing-string theorem](#a-common-obstruction-independent-of-the-selector)
explains the proof by a smallest common reduct. The
[shape count](#a-necessary-application-shape-for-any-further-repair)
and [effective test](#unbounded-sets-of-tags-an-effective-obstruction)
give additional obstructions. A [single unbounded repair](#one-repair-for-every-length-of-both-families)
shows why the shape count alone cannot suffice. The stage-tail
construction survives that repair.

Earlier attempts are retained below. Every changed operator has
its own A and B. “Self-only” means the only closed preimage class
of a fixed class is that class itself, at every positive iterate.

## Question and approach

Use [closed pure β](../research/problem.md). Given full syntax of F,A,B
with infinitely many fixed classes of F and two distinct fixed classes
represented by A,B, must some partial algorithm always halt with a finite
list containing a third fixed class? Allow arbitrary wrong entries.

Try the [A048](../research/approaches/A048.md) diagonal on a sequence
of second points with increasing delays. Enumerate distinct guesses across
runs. Use one classifier index per new guess, leaving unused indices
divergent. Link every guess to A. If the pool is finite, bound just the
fixed literal ends and use [A047](../research/approaches/A047.md) to find
a surviving second point. Check divergence, wrong guesses, and guesses
equal to either anchor. Investigate what happens for an infinite pool.

## Result

**Ordinary proof, conditional on a successful selector p.** There is an
effectively constructed closed C with exactly one fixed class and a fixed
A such that, across inputs (C,A,B) with B fixed, p returns infinitely many
syntactically different closed fixed guesses. All are convertible to A.
The same holds after any fixed computable filtering of the lists that
preserves success on the promise, with C constructed for the filtered p.

In particular no selector can have a finite pool of fixed guesses for each
singleton operator and first point, even with no computable bound on that
pool. Diverging on all singleton inputs would fail too. The proof strengthens
the outline by trying **all** fixed points in sequence and waiting for each
collapse before starting the next run.

## Construction

Use exactly the Scott classifier C = C_E and A = Θ C from
[A048 §§1–2](../research/approaches/A048.md). Write L for its literal
output abstraction. Use de Bruijn syntax. Interleave two sources of trials.

* At even positions use the delayed fixed terms X of
  [A047 §3](../research/approaches/A047.md#3-a-fixed-point-with-a-longer-delay)
  for h = 1,2,… in order.
* At odd positions enumerate all pairs of a closed B and a proposed
  finite join of B and C B. Use B on success and A otherwise.

These trials are total given the syntax of C. Each point is fixed, and
confluence ensures coverage of every closed fixed term. Start trial zero.
At trial i with point Bᵢ run the following processes fairly.

1. Search for a join of Bᵢ and A. As soon as one is found, abandon this
   trial and start i+1. Never resume an abandoned computation.
2. Run p(C,A,Bᵢ). After it halts, discard malformed or open guesses and
   search in parallel for joins of M and C M for the remaining guesses M.
   Emit each certified M once, skipping syntax already emitted globally.

Fix a deterministic schedule, for example one machine instruction per
process per turn with the first process taking priority. A list is finite
even when no bound is supplied. Nothing waits for all guesses to be fixed.

Let E at Scott index zero return A. At positive index k wait for the kth
emission and return that term. The second ends E (d tₖ) reduce via
d tₖ → t₀ to the zero case. Thus every emitted M satisfies

    M =β C M =β C(E tₖ) =β C(E t₀) =β C A =β A.

The middle link is [C021 realization](../research/claims/C021.md).
No inference from output equality to input equality is needed.

**Self-reference and missing emissions.** Form E = T ⟦T⟧ with
T = λb t.Run b t as in A048. From b coding a text U, construct the
syntax of C for parameter U ⟦U⟧ and hence A, the trials and the machine
inputs above. This is finite syntax manipulation with a default on bad
codes. In particular checking a reduction script never runs the term it
checks. Run converts its Scott argument to a Church number by recursion
on zero and successor. For a positive number use the bounded simulation
test of A048 §2 with success meaning at least k emissions by step n.
On success decode the kth emitted text by the same compiled tree decoder.
Use the same decoder for A at zero. All these instructions take b as
data, so T needs no literal copy of its own code. Substitution supplies
the actual classifier syntax. At each actual index the zero test and
each bounded simulation test select the specified branch by weak head
steps, by the fresh-variable argument of A048 §2. If k never arrives,
the successive false branches give an infinite deterministic weak head
path with no exposed abstraction. By weak head factorization no reduct
is an abstraction. Such an end cannot be fixed since C applied to it
reduces to an abstraction.

## Why the trials cannot stop

If there are finitely many emissions, only finitely many positive first
ends can be fixed. Each has a finite join with L of itself. The zero end
is fixed and has such a join too. Every second end takes one step to
the zero end, so use its join with L of the zero end after that step.
The maximum of these finitely many left costs, including the extra step,
meets A047 §3 with the literal ends and A as competitors (include A's
own finite unfolding). Hence C has infinitely many fixed classes.
This uses no uniform bound on the cost of reading large Scott indices.
The stronger hypothesis of [C020](../research/claims/C020.md) that no
end is fixed would fail here.

If a trial lasts forever, only finitely many emissions occur, from the
finite prefix and at most one last finite list. Thus C has infinitely
many fixed classes. The last Bᵢ differs from A since its join search
never succeeds. This is a promised input. Divergence of p would violate
success. On halting, a correct third guess must eventually be certified
and emitted or already have been emitted. Either way it equals A, a
contradiction. Therefore every trial advances. Every closed fixed B
equals A by the odd trials. Now finitely many emissions would contradict
the preceding infinitude argument. This proves the result.

## Controls and gap

A guess equal to Bᵢ can itself cause the trial to advance by the displayed
link. A guess equal to neither anchor cannot remain a third fixed class
in a permanent trial. A wrong nonfixed guess never passes certification.
An empty list cannot rescue a permanent trial. For example one can filter
out all guesses with a join to either anchor found within any specified
computable search budget after return. The theorem then forces infinitely
many distinct surviving fixed guesses on a singleton, for that filter's C.

The [original problem](https://tlca.di.unito.it/opltlca/problem25.pdf)
asks for counts. This argument forces a singleton only conditionally and
gives no new count. [C022](../research/claims/C022.md) restricts canonical
choices, whereas p may inspect all syntax. Unlike A048 the infinite run
here can keep adding ends of unbounded cost. The supplied points then
always coincide. This is **failure of the full diagonal**, not a
counterexample to p. The next question is whether one can preserve an
inequivalent pair while still neutralizing every correct guess.

## Follow-up outline: protect B by a directed open equation

Start from [A029](../research/approaches/A029.md) with two prescribed
points. In open syntax allow f a = a but only b ≤ f b. Test f M ≤ M.
Prove this prevents any finite chain of f heads ending at b. Enumerate
the proofs inside the inner classifier. Extend the two-column descent to
all tails, including those ending at a. Check B itself, a changing argument
and the limits for arbitrary closed guesses.

## Two distinct points with a common answer for directed proofs

**Ordinary theorem.** There are closed C,A,B with infinitely many closed
β-fixed classes of C, including distinct A and B, with the following
property. Take any open term M over free symbols f,a,b satisfying

    f M ≤ M.

Here ≤ is finite contextual rewriting with β in both directions,
f a ↔ a and **b → f b only**. The three symbols are constants in this
test. Rename bound variables away from them. No substitution rule changes
the constants. Then M[C,A,B] =β A. The directed rule belongs only to a
test on templates. All conclusions about closed terms use pure β.

Thus a list may contain B in any disguise, any number of wrong entries
and any number of these templates. No such entry supplies a third point.
The single C works simultaneously for every passing template, including
templates selected after inspecting C,A,B. This does not cover all
possible fixed entries of a syntax algorithm.

### Why the direction matters

Say T hits b at depth k when T =β fᵏ b with the symbols still free.
If X ≤ Y and Y hits b at k, then X hits b at some j ≤ k.

To check one contextual step b → f b, replace the selected occurrence
by a fresh variable z to get a context D[z]. If D[f b] reduces to fᵏ b,
lift the reduction to D[z]. More precisely, follow it step by step with
all residual copies of the insertion marked. The insertion is normal
and cannot become the operator abstraction of a redex. Each contraction
is therefore outside the marks and copies or erases marks by ordinary
substitution. At the endpoint at most one mark remains, necessarily at
the last f b. Filling instead with b keeps the reduction and removes
zero or one f. The identical argument for either direction of the a
rule leaves no mark since the endpoint contains no a. Confluence gives
the reduction to the normal form in each case. Pure β steps preserve
the depth. Compose along the finite proof.

Consequently a passing M cannot hit b. Otherwise f M would hit at
depth at most k and at k+1, impossible by uniqueness of normal forms.
Also put T° = T[f,Θ f,Θ f], using A048's Θ. Every test step becomes
a β-equality under this substitution, so M° =β f M°.

Call T safe here if T° =β f T° and T never hits b. Safety need not
be decidable. The deterministic weak head path of a safe T ends at
a or f U with U safe. Indeed T° has weak head form f V with exactly
one argument by confluence and weak head factorization. An infinite
head path of T would survive the substitution. A binder would persist.
A head a or b with m arguments would expose f with m+1 arguments by
unfolding Θ, so m must be zero and b is excluded. A head f must have
one argument. In that case f U° =β f T°, whence U° =β T° by confluence
at a free head. A hit by U would give a hit by T.

### Construction and separation

Use [A029 §§1–5](../research/approaches/A029.md) with n = 2 and the
following change to its inner decoder. Keep its literal H = J ∘ L,
C = λx.H(x), A = p₀ = H(u₀), B = p₁ = H(u₁). In the residue-2 branch
enumerate finite proofs of the test above instead of periodic proofs.
Return the open term M of that proof, specialized at C,A,B. For invalid
codes use Θ f before specialization.

Here are details to fix the syntax and the timing of this change.
Use the same tree decoder with three free leaves f,a,b. A code supplies
a tree M and a sequence of finite terms with positions and directions
from f M to M. Verify each step by contraction in the indicated direction
for β, or by literal replacement for the other rules. Intermediate terms
may use bound indices. Any extra free variables in an existing proof can
first be replaced by I. Bracket abstraction of an arbitrary M gives a
tree convertible to M and hence a proof for the tree by adding β paths
at both ends. These checks are finite numerical operations as in A029
§2. For any representative t of the numeral 4q+2 the open decoder is
β-convertible to the tree selected by q or the fallback. Hence it too
passes. In A029 §3 replace B₂(e) by the abstraction in t′ of this decoder
with free leaves supplied literally by

    C_e, H_{e,O(e)}(u₀), H_{e,O(e)}(u₁).

The recursive substitution restores exactly C,A,B. No program needs its
own quotation. The outer links still give C A =β A and C B =β B.
The inner link at 2q+1 identifies L(u₀) with L(M[C,A,B]) for the
encoded proof. Since every test step specializes to β-equality at
these actual fixed points, M[C,A,B] =β C(M[C,A,B]) =β A.

For clarity, separation requires more than these positive equations.
In the two columns of [A029 §5](../research/approaches/A029.md#5-minimum-conflicting-comparison)
use d = 1. Replace periodic records by **all** T[C,A,B] for safe T,
of color zero. Include their L outputs in the outer column as before.
Every inner list end has color zero, and the outer pairs retain their
respective colors 0 and 1. The additional rotated points Xᵣ = J(Yᵣ)
have colors 2+r, with Yᵣ unfolding to L(Xᵣ).

At an abstraction endpoint a safe record exposes either H(u₀) or
H(U[C,A,B]) with U safe. The open head path survives substitution up
to a or f U, then A is already the stated abstraction or C contracts
once. Exact weak head factorization gives the same endpoint from that
abstraction. This also handles a decoder with an unreduced numeral.
An inner program first reaches u₀ or a safe record by the unchanged
selector. Thus every possible application stop in the inner column
still has color zero. At an abstraction conflict the normal tags cannot
meet each other at different indices or meet a J output. Two J outputs
give a smaller outer conflict by the record comparison lemma of A029 §1.
In the outer column the application stops still distinguish numeral
arguments from the distinct rotation tags. At an abstraction conflict
both sides expose L of their respective inner colors, giving a smaller
inner conflict by the same lemma. A smallest conflict across both columns
is therefore impossible. This proves A ≠β B and infinitely many further
distinct fixed classes without first assuming that a safe specialization
differs from B.

### Tests and remaining obstruction

* M = b fails by the depth test. Every closed guess equal to B is harmless
  even if its equality is unknown. No link is added on the basis of its
  appearance in a list.
* M = a passes. For a changing argument take W = λr t.f (r r (f t))
  and M = W W b. Then f M ≤ f (W W (f b)) =β M. The rule is used
  inside a recursive argument. With free symbols M unfolds to successive
  tails W W (fᵏ b), so this test does not require literal repetition.
* A guess equal to neither point cannot pass up to specialization.
  For example the rotated X₀ is fixed and survives. Taking its closed
  syntax as a constant template does not prove f X₀ ≤ X₀.

Thus the construction protects both points for this restricted family.
It gives no way to turn a proof **after** specialization into a directed
open proof. A program that uses the internal factorization can escape
on this example. The unrestricted question in #88 remains open.

## Second follow-up outline: collapse the rotations

Use the same two classifiers. Add all the one-slot A029 rotations with
arbitrary closed tags to the inner list. Give them color zero. Distinguish
pending operators under their final binder by opening a fresh name and
projecting through both classifiers. For the remaining infinite family
put the recursive call under the control of its final argument. Test
whether a rule covering arbitrary syntax could retain that separation.

## All the rotated fixed points with arbitrary closed tags

**Ordinary theorem.** Fix any integer D ≥ 1. One can retain the directed
proof result, A ≠β B and infinitely many fixed classes, while making
**every** X of [A029 §4](../research/approaches/A029.md#4-exchange-the-classifiers)
for 1 ≤ d ≤ D convertible to A, for any d closed tags. In particular
D = 1 covers the entire rotated fixed family, without any normality or
distinctness requirement on the tag. The operator depends on D. Larger
periods are an extra test, not part of the fixed-point promise.

### Additional links

Keep the two-point construction above, with its literal templates
L,J,H,C,A,B. For 1 ≤ d ≤ D write ρ for left rotation by one and put

    W_d = λr t₁ … t_d.L(J(r r t₂ … t_d t₁))
    Y_d(v) = W_d W_d v₁ … v_d
    X_d(v) = J(Y_d(v)).

For d = 1 the rotated arguments are just t₁. In the residue-2 branch
of the inner program, split the numerical code q into a case and data
by division with remainder modulo D+1. Case zero uses the previous
proof decoder. Case d > 0 decodes a d-tuple of closed combinator trees,
with I as fallback at invalid codes. Use the same syntax decoder as
before but with only closed leaves. Call its unevaluated results vᵢ.
The branch body after the choice is **literally** X_d(v). This is a
finite set of templates built with e,O(e) before tying the recursion.
The case test selects the template by weak head steps before inspecting
any tag, by testing with fresh branch variables as in A048 §2.
Recursive substitution thus gives the actual L and J. This needs no
numeral-dependent synthesis of a new binder list at run time.

Every tuple of closed tags is covered up to β by bracket abstraction.
The inner link at 2q+1 therefore gives L(X_d(v)) =β L(u₀) for all tuples.
The head steps of Y_d(v) give L(X_d(ρv)), so

    X_d(v) =β H(X_d(ρv)) =β H(u₀) = A.

This also proves fixedness for the longer rotations after collapse.
A tag may itself contain the actual closed classifier.

### Replacement witnesses

For each n ≥ 1 define

    V_n = λr₁ … r_n.L(J(r_n r₁ … r_n))
    Z_n = V_n V_n … V_n              (n+1 copies in total)
    T_n = J(Z_n).

After n head steps Z_n gives L(T_n). Hence T_n =β C T_n.
To check the numbers, V₁ = λr.L(J(r r)), Z₁ = V₁ V₁.
V₂ = λr s.L(J(s r s)), Z₂ = V₂ V₂ V₂.
The final argument now supplies the recursive operator.

### Pending applications

Use the preceding two columns with these additions. In the inner column
put every X_d(v) at zero and T_n at 1+n. In the outer column put every
Y_d(v) at zero and Z_n at 1+n. Keep the outer L records for the low
colors only. The extra inner branch exposes an X_d(v) at color zero.
All links still preserve colors. The only new issue in the smallest
conflict argument is an outer application endpoint.

Every application reduct of any Y_d(v), Z_n or outer selector o t
keeps its last argument up to reduction. This follows by the exact
weak head split since consuming that argument immediately gives an
abstraction. For o t this uses A029 §3: the last t is passed separately
to a branch that ignores it. The last arguments for o t and Z_n
cannot meet. One is convertible to a Church numeral, the other to V_n
whose n+1 initial binders are followed by a classifier stage with no
variable-headed reduct. Likewise different V_n cannot meet: a stage
cannot expose another binder. The last argument test alone says
nothing about Y_d(v).

Instead compare the **operators** before that last application. At
every pending stop the operator is a reduct of the original operator,
since the root has not contracted. For Y_d(v) that original operator
reduces to

    λz.L(J(R(z))),

where R(z) is W_d W_d applied to ρ(v₁,…,v_{d−1},z).
For o t the operator o reduces to the abstraction of A029 §3 whose
body has variable head z applied to the residue computation's arguments.
It cannot meet this operator with an abstraction as body.

For Z_n the original operator reduces to

    λz.L(J(S(z))),        S(z) = z V_n … V_n z

with n−1 intervening V_n. Suppose these operators were convertible.
Open the binders at the same fresh z. We use the following special
projection twice. For either classifier K, if U has z free in every
reduct and K(U) =β K(N) with the program closed, then U =β N.
Indeed in the [selected input proof](../research/approaches/A024.md#1-small-comparisons)
the selected occurrence must meet a reduct of N or of a closed list
end. The second is impossible. The stage and tail induction is unchanged
with z free: choose every opened binder fresh for z and both inputs.
All embeddings under those binders are weakenings and each projected
step is a step on the original open term. The same selected occurrence
argument shows every reduct of K(U) retains z: follow that occurrence
in a comparison of the reduction with itself. Its final position is
a reduct of U under binders fresh for z.

Every reduct of S(z) retains its variable head. Apply projection at L
to J(S(z)), then at J to S(z). This gives S(z) =β R(z), impossible
since R(z) reduces to an abstraction. This test uses no assumption
on the last tag, even when that tag is V_n itself.

At an abstraction endpoint each Y_d exposes L of another zero record
and each Z_n exposes L(T_n). In the inner column the new X_d and T_n
already have the literal J shape of their respective outer records.
Thus each remaining conflict yields a strictly smaller conflict exactly
as above. This proves all the required distinctions. The open projection
was used only to exclude an application conflict, so no size estimate
was lost by passing to convertible operators there.

### Limit for full syntax

The one-entry list T₁ already escapes this extension. Its syntax is
computable from the two templates. Even given just the fully expanded
C, one can parse the known outer and inner classifier positions to
recover their programs, rebuild the templates and check the resulting
C syntactically before returning T₁. This only works on the displayed
family. The list B,T₁ therefore defeats this particular construction.
No single operator with infinitely many classes can defeat every
constant list. A full diagonal must depend on the proposed algorithm
and still preserve distinct supplied points.

## Third follow-up outline: arbitrary syntax and separation certificates

Give the inner selector its own exact syntax. On a first certificate
that some finite list contains two fixed classes, preserve an initial
segment and link the list to A. Diverge at all sufficiently large
indices. Extend the one-sided argument of A047 through J by exact
exposure of outer ends. If this still gives infinity, soundness under
that hypothesis excludes every certificate. Check why the additional
promise A ≠β B matters.

## What an unrestricted list can certify

**Ordinary theorem.** Fix any computably enumerable relation S on
quadruples (F,P,Q,list), with closed terms and finite lists of closed
terms. Suppose that whenever F has infinitely many fixed classes and
P,Q are fixed, each listed quadruple contains representatives of at
least two different fixed classes in its list. The guarantee is required
even when P =β Q. No termination or coverage is required. For example
the list can include P,Q and any guesses. Then one can arrange **all**
conclusions of the rotation theorem while S contains no quadruple
(C,A,B,list) at all. There is no restriction on the syntax, proof
method or size of the lists. C depends on S and D.

In particular, for any chosen sound enumerable system for proving
inequality of closed β-classes, one such operator has no two fixed
representatives provably different in that system. To see this, emit
a two-entry list when both fixedness joins and an inequality proof have
been found. The mathematical separation argument for the resulting C
uses the assumed soundness of the system.

### The delayed change

Run a deterministic machine searching for the first S output at the
actual (C,A,B), comparing finite syntax, using a fixed convention for
renaming. At the residue-2 branch of the inner selector the numerical
parameter is 4q+2. Before choosing a body, simulate this search for q
steps.

* If there is no hit yet, use exactly the proof or rotation template
  described above for q.
* If the first hit occurred at step s with list M₀,…,M_{m−1}, use the
  closed syntax decoder of A048 for M_{q−s} when q−s < m. Otherwise
  use Ω = (λx.x x)(λx.x x).

All other residues still give u₀. In particular the partner at index
2q+1 always gives u₀. The outer selector is unchanged. An empty list
gives only Ω from s onward in the changed branch.

To obtain exact syntax, first write the whole inner program template
I(b), including its Θ recursion, with one free numerical placeholder b.
In its bounded simulation, interpret b as the code of a template with
one such placeholder. Form the syntax obtained by inserting the numeral
for b in that template, without adding an application. Use that syntax
as i to build O(i), C, A and B by the fixed constructors of A029.
This is a total syntax calculation, with a default for invalid codes.
The simulation instructions themselves refer only to b, the constructors
and the given enumerator. Now set b to the code of I and form i by
that literal insertion. Thus the inputs computed inside are the actual
texts. The Θ recursion still substitutes exactly i at its recursive
occurrences. As in A048, evaluating the bounded test with fresh branch
variables shows that the selected branch is reached by weak head steps
without changing its syntax. No claim of this kind is needed about
the decoded guesses after a hit.

### Infinity even after a hit

Suppose there is a hit. Among the literal inner ends i tₖ and i (Δ tₖ)
only finitely many can be fixed. Indeed only finitely many numerical
indices 4q+2 have q < s+m, each with at most two literal occurrences
in the two sequences. The others give Ω or u₀. Neither can be fixed:
H outputs an abstraction whose body is a stage with no variable-headed
reduct. The same shape also excludes u₁.

Here is the needed two-classifier version of
[A047 §§1–3](../research/approaches/A047.md). Use as competitors all
literal inner ends together with u₀,u₁,A,B. For every fixed competitor
Z choose a join with H(Z). There are only finitely many such Z, so
let b bound their costs on the Z side in parallel rounds. No effective
choice of b is needed. Use A047's delayed self-application X for C with
h = b+1. Its first h nonidle rounds are compulsory before an abstraction.
The state after them reduces to H(X).

If X meets any competitor, take a join minimizing the X-side cost n
over all competitors. The other source Z is fixed. Complete the fork
at Z with the chosen join against H(Z). By the parallel rectangle this
gives a comparison of X with H(Z) at cost at most n+b. The endpoint
is an abstraction. Discard the h compulsory rounds, then force the
remaining left source to H(X) at no increase by the other rectangle
estimate. We have a comparison of J(L(X)) and J(L(Z)) at cost < n.

Apply directed comparison at J. It gives L(X) against L(Z) or a literal
outer end o t at the same or lower left cost. In the second case the
endpoint is already an abstraction since L(X) is one. By A029 §3 and
exact weak head factorization, the right path to that very endpoint
passes, after refactoring, through L(U) for U one of u₀,u₁,A,B.
There is no charge for evaluating a large numeral on the right and
no need to extend the left path. Apply directed comparison at L.
Now X meets Z, U or an inner end at cost < n, a contradiction.
The directed lemma applies at starting index 1 by taking A047's initial
term to be the Church one and its successor and partner maps to be
those of A029. Add X to the competitors and repeat, increasing the
finite bound as needed. This proves infinity.

### Consequences for the promise

With a hit, C therefore still has infinitely many fixed classes.
A and B are fixed by the unchanged outer links. For every entry Mⱼ
the link at 2(s+j)+1 gives L(Mⱼ) =β L(u₀). If fixed, Mⱼ equals A
by applying J. This contradicts the stated soundness of S. Hence there
is no hit. Every inner branch takes the original route. The preceding
two-column proof applies verbatim, including the tests of the pending
operators. This proves the theorem.

**Control with the actual algorithm.** Instead trigger on a halt of
p(C,A,B), appending A and B to its filtered output before dispatch.
If p solves #88 there must be a halt: otherwise the unchanged rotations
construction gives a promised input. The same infinity proof applies
after a halt. Every returned fixed guess then equals A, but so does B.
This forces a bad run on an infinite operator with equal supplied points.
It is not a contradiction to #88. Even omitting B from the appended
entries cannot fix this argument: p may itself supply B, and for a
successful p the collapse follows from success on distinct inputs and
the absence of any surviving third guess.

Thus the soundness condition above cannot simply be weakened to the
original promise in this proof. What remains is to handle lists with
no independently sound separation certificate, without linking the
two supplied classes. No conclusion about Q001 follows.

## Fourth follow-up outline: every canonical choice at exposed cuts

The replacement witnesses above are themselves uniform at the rotated
operator. For a stronger test change the construction. Present C as a
composition of any prescribed positive number of factors. In the test
on open terms expose each factor as its own symbol. Put the protecting
classifier inside the last factor. Check every cyclic cut by tracking
the next free head, and locate the remaining internal cut explicitly.

## Every uniform rotation at every supplied cut

**Stronger result with a changed operator.** For any m ≥ 2 there is a
presentation of C as m closed factors, with distinct fixed A,B and
infinitely many further fixed classes. At **each** cyclic rotation of
these m factors, take **any** uniform periodic choice in the sense of
[A029 §2](../research/approaches/A029.md#2-enumerating-all-the-open-proofs).
Transport it back by the prefix removed in that rotation. The result is
always A. There is no bound on the period or on the size of the choice.
In fact the test below admits the individual factors and both anchors
in a single open proof. This statement concerns the supplied cuts. It
does not quantify over all possible factorizations of the closed C.

### Test and coverage

Take distinct free symbols f₁,…,f_m,a,b. Write w(T) for
f₁(f₂(…(f_m T)…)). Use the preceding directed test with w in place of f,
so a ↔ w(a) and b → w(b). Enumerate every proof

    wᵈ(M) ≤ M,       d ≥ 1.

Here the superscript means iteration of the whole word. For a cut
w = uv, with the outside prefix u possibly empty, take any open
P(g) =β gᵈ(P(g)) with no other free variable. Put G = λx.v(u(x)).
Then M = u(P(G)) passes by pure β since u(vu)ᵈ = (uv)ᵈu as words.
In particular for two factors this includes the V_n construction at
the exposed reverse order: in the body of V_n replace the reversed
composition by the single variable g applied to its recursive call.
The same substitution covers every d-slot rotation with closed tags.

Use Θ (λx.w(x)) for both a,b in T°, retaining all factor variables.
A passing term satisfies T° =β wᵈ(T°) and never hits b at the end of
any finite word of factor heads. Indeed if it did, the left side would
hit with md additional letters. Tracking a marked b replaced by w(b)
as in the earlier proof shows that going back along the proof can
only shorten such an endpoint. Unique normal forms exclude this.

For position j let wⱼ be the cyclic word starting with fⱼ. Take as
records at j all specializations of T such that T° =β wⱼᵈ(T°) for
some d ≥ 1 and T has no such hit. Their color is zero. The weak head
path on open T exposes either a at position 1 or fⱼ U with U a record
template for the next position, cyclically. To check this, T° has the
single-argument head fⱼ. A head a or b on T would give f₁ with one
extra argument, forcing position 1 and no original arguments. The b
case is excluded by the hit test. For fⱼ U cancel the common free
head in fⱼ U° =β wⱼᵈ(fⱼ U°) to get the next cyclic equation.
Any hit by U extends to one by T. The earlier head argument excludes
a binder, divergence or a different free head. Distinct factor symbols
are used before specialization even if their closed values coincide.

### Realization

Write R for a string of m−1 literal classifiers with constant list I.
Each is a separate factor λx.K(x), where K is the literal abstraction
of A029 §1 with program λt.I. Write J for the old outer selector
classifier and L for the inner one. Put

    H(x) = R(J(L(x))),      C = λx.H(x),
    A = H(u₀),              B = H(u₁).

The last supplied factor is λx.J(L(x)). R denotes nested insertion of
the literal bodies, so C is β-equivalent to the composition of the
supplied abstractions. In the old outer selector replace the two even
branch values by L(H(uⱼ)) for j = 0,1 as selected by its original
residue rule. Keep the odd values L(uⱼ). Thus H(uⱼ) is fixed, since
J identifies L(uⱼ) with L(H(uⱼ)) and applying R preserves equality.

Use the inner proof decoder above with m+2 free leaves and a positive
period field. Use Θ (λx.w(x)) as fallback. The recursive variable e
still supplies L, O(e) supplies J with the displayed new H, and R is
fixed syntax. Substitute the m actual factor abstractions and the
displayed A,B for the leaves. The literal recursive bindings and the
residue calculation are those of A029 §3 with these substitutions.
As before L identifies each passing specialization N with u₀.
Hence C N =β A. The directed proof specializes to Cᵈ N =β N, so
N =β A since A is fixed. This includes every transported choice above.

### Separation at the internal cut

Keep one comparison column for the inputs to each literal classifier.
The column for L contains the position-1 records, u₀,u₁,A,B with
their previous colors, and the inner ends at zero. Use the hidden cut
between J and L for the following witnesses, with u_r as in A029:

    W = λs t.L(R(J(s s t)))
    Y_r = W W u_r,           X_r = R(J(Y_r)).

Add X_r at color 2+r in the L column. Y_r unfolds to L(X_r), so X_r
is fixed. In the J column use L of the low-color L inputs, the outer
ends with their original colors, and Y_r at 2+r. The other columns are
the inputs to the successive classifiers of R. Build them from the
inside out, placing in each column the literal outputs of the next
classifier on its column, inheriting colors. Add that column's own
constant ends at zero. Also add at zero the position-(j+1) records
to the input column of the jth factor of R. Equivalently the innermost
factor of R receives the position-m records, which expose J, and
the outermost factor receives position 2. Each column is specified
before testing for conflicts. Duplicate descriptions are allowed.

Suppose a smallest common reduct at differing colors exists in one
column. In the J column the application comparison is unchanged:
outer selector numerals and the one-binder tags of Y_r cannot meet.
At an abstraction endpoint the outer selector or Y_r exposes L of
the correct color. Thus a conflict descends to the L column.

In a column of R, every nonzero source is a literal output of the
next classifier. A constant end reduces to I, which cannot meet such
an output by the stage shape. Any extra open record specializes by
its head path to that next classifier on an input of color zero.
In the last such column this is J on L of a position-1 record.
Exact factorization to the given abstraction endpoint therefore gives
a conflict between outputs of the next classifier. Record comparison
descends to its input column.

Finally in the L column the only possible pending applications have
color zero. At an abstraction conflict a normal tag cannot meet a
classifier output. Other sources expose the first classifier of R
with its indicated input color: a position-1 record either gives A or
uses a position-2 record, and X_r starts the literal string ending
at J(Y_r). The selector's proof branch gives a passing position-1
record. Thus this case also gives a smaller conflict. All uses of
record comparison preserve colors on list links, so minimality proves
the required distinctions.

The X_r use an extra cut within the last supplied factor. Their
syntax is available to a program reading that factor. This locates
the gap even when every advertised rotation and every open period
are allowed simultaneously.

## Fifth follow-up outline: one classifier and a finite response

Return to a single A029 list classifier. Put an abstraction on each
list end inside the stage definition. Force the end program to select
a tag or a literal classifier output before consuming its last index.
Separate pending end comparisons from exposed stages by the last
argument. Put infinitely many tags into this same classifier. In
response to an arbitrary program, add at most one extra identification
per guess on evidence of a tag hit other than B. Check nontermination,
the B guess, an unlisted guess and the difference between literal cuts
and arbitrary open β factorizations.

## One classifier, with no additional layer

**Ordinary theorem.** Given any partial algorithm p on the full syntax
in #88, construct a single closed classifier C and two fixed points A,B.
It has infinitely many fixed classes, A ≠β B and every directed choice
from the previous one-symbol test goes to A. It also has a computable
sequence of fixed representatives containing A,B with infinitely many
different classes. If p(C,A,B) returns a finite list, **every entry
convertible to any representative in this sequence is convertible to
A or B**. This includes entries found by reading the construction,
of any syntax and with no requirement that p provide equality proofs.
No fixed entry outside the sequence is excluded by this statement.

### Literal syntax

Use the [A047 §2](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier)
stage with the positive Church indices t₁,t₂,…, successor s and doubling
Δ of A029. Write F,G for its stage operators and a for the free stage
variable. Make just this change inside the two generator bodies. In
place of E x and E (Δ x) insert respectively

    D(x) = λc.(i x) c,        D(Δ x) = λc.(i (Δ x)) c.

Take c fresh. This is explicit syntax, not an η rule. Write

    H(M) = λa.F t₁ (a M) (G t₁),      C = λx.H(x).

The literal ends are D(tₖ), D(Δ tₖ). The eight and six head steps
of the stage and tail use the new payloads unchanged. Thus realization
and record comparison in A029 §1 still hold: in the A027 argument
each appearance of the old closed payload in a block is replaced
by the new one, with exactly the same positions and substitutions.
The stage never evaluates a payload in a head block. There is no
composition of classifiers here.

Let cⱼ be Church j and define

    U(v) = λa.a v,   uⱼ = U(cⱼ),   pⱼ = H(uⱼ),   A = p₀,   B = p₁.

Use the same tag notation U(v) for any closed v convertible to cⱼ.
The index in a pair is written k = 2ʳ(2q+1), with r,q ≥ 0. Give each
odd part a request, with the following two outputs for r even and odd
respectively. The case of q is encoded by its remainder modulo three,
with quotient j.

| q | even r | odd r |
| --- | --- | --- |
| 3j | uⱼ | H(uⱼ) |
| 3j+1 | u₀ | H(Nⱼ) |
| 3j+2 | u₀ | u_{b(j)} |

Here Nⱼ is the jth directed proof choice, using the one-symbol test
f M ≤ M with anchors A,B, and Θ f on invalid codes. The numeral
function b(j) below is total. Adjacent indices k,2k always use the
same request in opposite directions.

Use i = Θ (λe t.test(e,t) t), with test selecting a branch abstraction
before the last t as in A029 §3. Each body is the displayed tag or
literal H, constructed from e in place of i. Numerical arguments
under U are expressions for the required indices. The proof decoder
is inserted unevaluated under H using the literal C,A,B templates.
Compute the odd part by at most k halvings. The finite case selection
works at all specified positive numerals. The final parameter can be
used in the body to recompute j. Every weak head stop of i t before
the last substitution keeps t as last argument, up to reduction in
a restricted suffix. That substitution gives exactly a displayed
abstraction, with recursive occurrences restored. In particular
D(t) reduces to the same abstraction up to reduction of its numerical
data: after i t reaches λa.R, contract (λa.R) c under λc.

### The response to p

For each j simulate the first j steps of one fixed machine. It runs
p on the actual triple and, if a finite list is returned, dovetails
over all valid closed entries M, indices l ≥ 2 and finite joins of
M with p_l. For each list position record just the first successful
index. Keep a cumulative record, emitting at most one index per
machine step. Let b(j) be the index emitted at step j, or zero on
a silent step. The machine never waits for a negative answer. The
first step can be numbered zero. Construct the exact texts by the
placeholder insertion of the preceding certificate argument, this
time for the single i template with this bounded simulation. All
three texts and each p_l are constructed before evaluating them.
Each finite simulation is total even if p itself tries to simulate
this construction.

Write S for the nonzero emitted indices. It is empty on divergence
and finite on any finite answer. Give an index l color γ(l) = 0
for l in S and γ(l) = l otherwise. In particular 0 and 1 have
different colors. The positive equations are immediate from the
links. Each p_l is fixed by the first row. For each proof choice N,
C N =β N by specialization, and C(H(N)) =β A by the second row,
so N =β A. The last row gives p_l =β A for l in S.

### Why the colors survive

In one column use the following input records.

* U(v) and H(U(v)) have color γ(l) when v =β c_l.
* All specializations of safe open terms from the directed proof
  above, and H of those specializations, have color zero.
* Every literal D(t) has its request color, γ(j) for the first row
  and zero for the others.

Each link preserves color. Suppose there is a smallest common reduct
of two records of different colors. All nonzero records are
abstractions. A safe record on reaching an abstraction exposes A or
H of another safe record, by the earlier head argument. For a D(t)
record inspect the head path **inside** the binder λc. Until the
application to c contracts, the body is an application with last
argument exactly c, including after a restricted suffix. After that
contraction the displayed tag or H body is exposed at its own color.

No pending body can meet an H body: every stage reduct has as its
last argument a reduct of a nonempty item tail or of G t₁, neither
of which reaches a variable. Indeed a nonempty item cannot contract
against its tail and the six-step calculation for G t₁ always leaves
an application. Nor can a pending body meet a tag body c v with v
closed. Two pending bodies meeting would give a common reduct of
i t and i t′. At an application endpoint the last arguments must
have the same numeral, hence the same request color. At an abstraction
endpoint the exposed tag or H records compare at a proper subterm of
the original endpoint. This contradicts minimality.

For exposed records, tag bodies are variable-headed and classifier
stages never reach a variable head. Two tags meeting have the same
numeral. Two H records of different colors give a strictly smaller
conflict by record comparison. This proves separation. In particular
there are infinitely many distinct p_l outside S. No guess equal to B
can hit a p_l for l ≥ 2. If a guess meets any such p_l, the fair
search records some such hit for its position, so that guess equals
A. A guess equal to neither anchor must miss the entire sequence.

### Scope of the syntax claim

With the stage operators expanded, the only occurrence of x in H(x)
is in a x under λa. Every proper subtree strictly containing that x
inside the binder also contains a free occurrence of a when taken
out on its own. Thus there is no proper intermediate subtree depending
only on x other than x itself. This eliminates the previous literal
internal composition. It does not rule out factorization after
conversion, continuation passing, or other uses of the program text.

## Sixth follow-up outline: rotation through the variable argument

The absence of a literal split does not forbid writing a x as
D (V x) a up to β. Enumerate all proofs of this open equation and
all periodic choices at the reversed composition. Pass an unevaluated
argument through the classifier stage. At the selected comparison
use the fresh operator r in V ∘ r to recover the next input at the
same endpoint. Check that no new layer is used.

## Simultaneous closure under input encodings

The same single classifier can also absorb rotations through **every
closed encoding of its variable argument** in the following sense.
Use fresh x,c and any closed D,V satisfying the open β-equation

    D (V x) c =β c x.

Here D names a decoder, distinct from the earlier list-end notation.
Write

    R(y) = λc.F_c t₁ (D y c) (G_c t₁),      R = λy.R(y),

where F_c,G_c are the same stage operators using c in place of a.
Then R(V x) =β H(x). For example V = λx c.c x and D = λy c.y c
give a continuation encoding. The equation allows arbitrary code,
including terms containing C, and proofs by conversion rather than a
specified head path.

For every P(g) =β gᵈ(P(g)) with d ≥ 1 and only g possibly free,
the construction can make

    R(P[λz.V (R z)/g]) =β A.

Here the outer R denotes literal insertion or equivalently application.
The same statement holds for operators β-convertible to R. Both
anchors stay distinct, and the response to p still covers every
tag hit. No additional classifier is needed.

### New records

Split the second row's j into two cases by parity. Use the old test
on one half. On the other half enumerate closed combinator trees for
D,V, an open tree for P, the positive d and the two finite conversion
proofs. These are syntactic checks as before. Fall back to the old
choice Θ f on invalid data. The displayed R template is built literally
with the recursive program, with the decoder expression in its D slot.
Decoding D,V,P up to β suffices because the two open equations persist.
Use the displayed transported choice for Nⱼ in this half. It satisfies
Cᵈ Nⱼ =β Nⱼ by R V = C on an open argument and the periodic law.
The link gives C² Nⱼ =β A, hence Nⱼ =β A by iterating to 2d.

To prove separation, keep the actual closed D,V used by the template.
For a fresh symbol r write g_r = λz.V (r z). Include at color zero
every literal R(T[R/r]) where

    T =β g_rᵈ T

for some d ≥ 1. Here T may contain other free variables. The first
choice T = P[g_r/g] satisfies the equation. If the syntax of Nⱼ uses
an application R T′, use its head step to the literal insertion at any
abstraction endpoint. Also include at zero the terms N[R/r] whenever
N =β r T for such a T. These latter forms may be open. Minimize the
conflict size over all finite variable contexts. Closed records retain
their colors in every context. Open the compared binders at fresh
names. This permits the c of a projected argument to remain free in
the next comparison.

At any abstraction endpoint N[R/r] exposes R(T′[R/r]) for some T′ =β T.
Indeed N weak head reduces to r T′ with exactly one argument, by
confluence and head factorization. Substitute R, preserving those head
steps, and contract once. This reaches the first abstraction. The
periodic equation still holds for T′.

### The selected argument

At a literal R(T[R/r]) the raw argument in the stage is D (T[R/r]) c.
Before substituting for r, put Q = g_r^(d−1) T. Then

    D T c =β D (V (r Q)) c =β c (r Q).

Thus D T c weak head reduces to c N with N =β r Q. This prefix also
survives substitution for r. The head c is free in the opened body.
At any endpoint of the substituted raw argument with head c and one
argument, exact factorization gives the argument as a reduct of N[R/r].
Since Q =β g_rᵈ Q this is one of the zero records just specified.

For precision, apply the ordered comparison of
[A027 §1](../research/approaches/A027.md#1-the-ordered-certificate)
before stripping c from payloads. In the stage and item calculations
keep the entire penultimate argument y instead of writing it as c M.
One block puts y into the next item without applying it. At rows 0–6
the raw penultimate arguments reduce to the same term. At row 7
the last item before the opened tail variable contains that same y.
The final-tail and alignment tests do not examine y. Thus the path
starts with the raw argument, has literal links with endpoints c D(t)
in the old list-end notation, and ends at the other raw argument.
Its joins are proper subterms. All these statements allow the common
free variable c, with fresh names for the other binders.

In a different-color comparison at most one starting argument is of
the new kind. The other is an ordinary c M, as are the arguments at
all links. The join incident to the new argument must therefore have
head c with one argument. The preceding factorization gives a smaller
join of a zero record with the opposite payload there. If the colors
there agree, another join on the path must change color, and stripping
the c from that join gives a smaller conflict. The stage still has a
nonvariable last argument and no variable head, so pending list ends
and tags cannot meet it. This finishes the extended descent.

This covers arbitrary V, including further compositions inside V,
**when the outside operator is the displayed stage template up to β**.
It does not show that every factorization U(V x) =β H(x) has U of
this form on arbitrary inputs. Equality only on the image of V is
insufficient to substitute R for U inside an arbitrary choice term.

## Seventh follow-up outline: factor proofs with an open stage

Abstract the entire operation that accepts a delayed argument. Test
an open word with a binder inside each letter. Transport arbitrary
factorization proofs valid with that operation free. Extend the hit
argument under the binder and compare an unforced argument by the
preceding raw-stage projection. Identify precisely the proof lifting
still needed for full syntax.

## Arbitrary factor proofs with an open input operation

Here is a single test subsuming the input encodings and allowing
arbitrarily many factors simultaneously. It uses the same one
classifier, not a string of classifiers. Let h be free and put

    κ(T) = h (λz.z T),
    K = λy c.F_c t₁ (y c) (G_c t₁).

The z is fresh. K is just the existing stage supplied with y c as
its raw argument. In particular κ(T)[K/h] =β H(T[K/h]).
Allow proofs in the contextual preorder generated by β in both
directions, a ↔ κ(a), and b → κ(b) only. Enumerate proofs

    κᵈ(M) ≤ M,       d ≥ 1,

on templates with h,a,b free. All M[K,A,B] can simultaneously be
made equal to A, retaining the response to p and all tag distinctions.
To obtain this version use this test for the second row with the
old fallback written using λx.κ(x). The previous one-symbol proofs
translate by f := λx.κ(x). In the encoding example, use
R_h = λy.h (λc.D y c) and V. Indeed R_h(V x) =β κ(x), and
R_h[K/h] =β R. Thus no separate enumeration of encoding proofs is
needed in this version.

**Coverage.** Let u and v be arbitrary compositions of term templates
over h such that, for fresh x,

    u(v(x)) =β κ(x)

with h still free. For every P(g) =β gᵈ(P(g)) as above, put
M = u(P[λz.v(u(z))/g]). Then M =β κᵈ(M), by iterating the open
equality. This works at every cut of any finite composition proved
equal on x to κ(x). All factor texts may contain arbitrary closed
constants. In particular they can depend on the syntax of C. There
is no preset list of admissible cuts or limit on the number of
factors. The open equality is the restriction.

### Proof of the test

Replace a,b by Θ (λx.κ(x)) to form T°. Call a template admissible
here if T° =β κᵈ(T°) for some d ≥ 1 and T never hits κᵏ(b) under
pure β for any k ≥ 0. Auxiliary free variables are allowed for the
descent. Every passing M is admissible. Each κᵏ(b) is normal with
fresh h as the head at every nonempty level. Tracking a marked b
replaced by κ(b) works just as for f: the insertion cannot act as
a redex operator, and a surviving mark must be the unique innermost
κ(b). Thus a hit on the right of a proof gives a hit at no greater
depth on the left. The left side here would also hit d levels deeper.
The equation after the ° substitution follows directly.

Write * for actual substitution of K,A,B. Add all T* for admissible
T as color-zero records. Also include H(T*) at zero for the second
row. At an abstraction endpoint T* first exposes A or the stage
with raw argument Q* c, for T weak head reducing to h Q. Indeed
T° has free head h with exactly one argument. The other possible
open head b is excluded by the hit test. The earlier head argument
applies because the substitution for either anchor exposes h with
one argument. In the h case cancellation gives

    Q° =β λz.z (κ^(d−1)(T°)).

For fresh c, Q c weak head reduces to c N. To see this, (Q c)° has
head c with one argument. No head a or b prior to the substitution
can expose c, and an infinite prefix would remain infinite. Hence
N° =β κ^(d−1)(T°), so N° satisfies the same periodic equation.

If N hit κᵏ(b), then Q c would reduce to c (κᵏ(b)). This implies
Q =β λc.c (κᵏ(b)) **without η**: Q must expose a binder because
an application with fresh final c cannot reach that head while the
last argument is pending. Open that binder at c and use the same
reduction on its body. Thus T would hit κᵏ⁺¹(b). It follows that
N is admissible. The possible free c in N is why the argument uses
finite open contexts.

Now the specified raw argument Q* c at a comparison against c Y
must expose c N* before the restricted suffix to the common endpoint.
Apply the raw-stage comparison of the previous section: the incident
join gives a smaller comparison starting at N*, or a later join changes
color. The pending-end and tag exclusions apply unchanged. This proves
the descent. The positive equations follow from the second row since
Cᵈ M* =β M*, C² M* =β A and A is fixed.

### Remaining gap

Even for a proof about one variable x, U(V x) =β H(x) with concrete
closed U,V need not present a proof over h. The test would suffice
if the factors had lifts u,v specializing to U,V up to β and satisfying
the open equation. No construction of such lifts in general has been
proved. Likewise a finite join of M with C M gives no demonstrated
open certificate for M. A successful algorithm on this example must
return at least one fixed term outside every tagged class and outside
the classes of all passing specializations. The argument does not
exclude such a term.

## Exact condition on any successful full-syntax guess

There is an intrinsic way to state the remaining escape. Inspect the
actual literal ends in the single classifier with the open test.
Use the path comparison to check which fixed classes have any
different incoming class, then iterate that test.

**Corollary.** For the operator constructed for p, the tagged fixed
classes are exactly those fixed classes that have a different closed
preimage. In particular any genuine third guess M returned by p must
satisfy

    for all closed Z and all n ≥ 1,   Cⁿ Z =β M  implies  Z =β M.

This restriction on the list needs no open equations, no shape
assumptions and no equality certificates from p.

**Proof.** Each literal end reduces up to β to some uⱼ or pⱼ or
H(N) for a passing choice N. The last is A up to β. The uⱼ cannot
be fixed by the stage shape. Every pⱼ has the distinct preimage uⱼ.
Conversely, if C Z =β M =β C M with Z ≠β M, an ordered path from M
to Z must use a link. The first join then makes M convertible to a
literal end. As M is fixed, this puts it in a tagged class. Thus at
an untagged fixed class the only preimage is the class itself, and
induction gives the formula for every n. The finite response excludes
every tagged class other than A or B from the answer. This proves
the assertion even when other entries are wrong or equal to B.

The corollary does not rule out a fixed point with just itself as a
preimage. Proving that no such point exists for this construction
would suffice for the diagonal. So would excluding such points only
from this run's answers. Neither exclusion follows from the ordered
path: at an unlisted input it projects equality to equality, with
no reason for a distinct preimage to exist.

## Eighth follow-up outline: a surviving recursive call under a binder

At revision 930297c test a one-argument recursion with the recursive
call placed under a fresh binder and applied to its bound variable.
Compare at the application before the final variable is consumed.
Use last arguments against pending list programs. If it survives,
add these points to the list in the same classifier. Test general
tags and whether the repair also rules out all other unlisted points.

## A genuine self-only answer on the previous construction

**Ordinary counterexample to coverage.** Take exactly the single
classifier of [revision 930297c](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/930297c37506074a8cf623e2966d3fc5cf2a746e/notes/third.md#one-classifier-with-no-additional-layer),
including the open input test. For each n ≥ 1 let vₙ be λx.x applied
in its body to n copies of x, left associated. In particular v₁ =
λx.x x. With H the literal abstraction template put

    W = λr t.H(λc.r r t c)
    Yₙ = W W vₙ
    Xₙ = λc.Yₙ c.

Yₙ weak head reduces in two steps to H(Xₙ). Under the binder of Xₙ
take those steps and contract the application of that abstraction
to c. The result is literally H(Xₙ) up to bound names. Thus Xₙ is
fixed. No η conversion is used. In particular one must not erase the
inner λc and final c in W when comparing recursive programs.

**Separation.** In the one-column comparison give each Xₙ a different
new color, disjoint from all old colors. Keep the list unchanged.
Factor a reduction under its binder. Either the body still has the
form Y′ c with Yₙ reducing to Y′, or the path factors through H(Xₙ)
to the very same endpoint. The first alternative is pending. Its
last argument c rules out tags and every exposed stage, including
a stage with a raw argument. At an abstraction endpoint the open
input records of the older proof expose a stage, so they introduce
no extra pending case.

Two pending bodies at different colors would compare Yₙ with Yₘ for
m ≠ n or with i t from a literal list end. At an application endpoint
Yₙ still has last argument vₙ, since its last head substitution exposes
the abstraction. These normal tags differ from each other and from
all Church numerals. At an abstraction endpoint the exposed H(Xₙ)
and the opposite H or tag meet at a proper subterm, contradicting
minimality. When both bodies are exposed the ordinary stage projection
gives a smaller conflict, with Xₙ as the input on its side. This proves
separation from all tagged classes and between all the Xₙ.

By the [preimage test](#exact-condition-on-any-successful-full-syntax-guess),
each Xₙ has only itself as a preimage at every positive iterate.
This includes the case of the actual program which reads the literal
H from λx.H(x) and returns B and X₁. On this family that program
succeeds even though its run is simulated in the classifier. The
join search never tags X₁. This is not an algorithm for arbitrary F.

## Ninth follow-up outline: absorb the recursion under a binder

Change the list-end shape, keeping a single classifier. Give its
pending application a variable-headed last argument with one argument
of its own. Use an independent open symbol for the insertion λc.Y c.
Enumerate periodic proofs for words with and without this insertion.
Check that any pending comparison still goes to a smaller endpoint or
to matching colors. Test the repair against a program using the new
list-end syntax itself.

## A repair for arbitrary mixtures of the two recursive calls

**Ordinary theorem.** There is a one-classifier version retaining
the earlier open test and the finite response to p in which X(v)
from the preceding counterexample equals A for **every closed v** in
place of vₙ. This uses W and H rebuilt for the new classifier. The
construction also accepts every periodic open proof for an arbitrary
finite nonempty word of the following two operations:

    κ₀(T) = h (λz.z T),        κ₁(T) = h (λz.z (e T)).

The extra free symbol e will be instantiated by E = λy c.y c.
This is ordinary application. No η equation is assumed.

### Change the pending application

In the two stage generators now use ends

    D(t) = λc.i t c (c c).

Keep the same choices, actual syntax simulation and tags. Where the
former selector returned a literal λc.R after consuming t, have it
return λc d.R with d fresh and unused. Thus i t first keeps the last
index, then exposes two binders. In D(t) the last two head steps give
(λd.R) (c c) and R under the outer binder, with names aligned.
This applies to tags and classifier outputs. The end is still
convertible to the prescribed λc.R. No stage uses the structure of
the new end in its head blocks.

Here are the exact checks for pending ends. Open λc at a fresh name.
Before the final contraction the body has the form P (c c) with
P a reduct of i t c. The final argument c c is normal and open.
It cannot match a closed tag argument, the variable c by itself,
or a stage tail. In the last case a nonempty tail item has an
operator that cannot become a variable, and G t₁ either has an
operator still able to become an abstraction or has already exposed
such an item. So neither can reduce to c c.

For a comparison of two pending ends, first compare the operators
descending from i t c and i t′ c. If the operator endpoint is an
application, the last c is still present. Strip it to compare i t
and i t′. At an application the index is retained, fixing the color.
At an abstraction the two initial binders remain, followed by a
common reduct of the two selected bodies. Drop the unused binder
to obtain a smaller comparison of the one-binder records. If the
operator endpoint was itself an abstraction after consuming c, it
has the form λd.R′ with R′ a common reduct of the selected bodies,
opened at c. Rebind c instead of the unused d. Again the resulting
comparison is strictly smaller than the whole pending endpoint.
These are the only stops, by weak head factorization. This proves
the replacement for the old pending-end check.

### Add words to the test

Split the proof row by parity, retaining the old test in one half.
In the other half enumerate trees T over h,e and proofs

    T =β w(T)

where w is any positive-length word over κ₀,κ₁, written outside
first. Use T = Θ (λx.κ₀(x)) and the one-letter word κ₀ on invalid
data. The usual finite tree and script decoder suffices. Use the
substitution * sending h to K and e to E with K defined using the
current stage. In this half let Nⱼ = T*. The choice of Nⱼ in the
second row is used inside H(Nⱼ), not as an unguarded list end.

To check the positive equation, T has weak head h Q with
Q =β λz.z U if the first letter is zero, or Q =β λz.z (e U)
if it is one, with U the remaining word applied to T. Either way
U satisfies the correspondingly rotated word equation and U*
reduces to an abstraction since its open head is h with one
argument. Hence E U* =β U*: reduce U* to λx.R on both sides
and contract under the new binder. Thus each letter contributes
one C up to β. For word length d this gives Cᵈ T* =β T*. The link
again gives C² T* =β A, hence T* =β A.

Add to color zero every T* with such an open equation, allowing
auxiliary free variables in the descent, and H of those terms.
Also add (e T)* and λc.T* c for c fresh for T*. At a comparison
with an abstraction the latter forms either expose the same stage
as T* or are pending with last argument c. In the pending case the
opposite color cannot also be new. A pending end has last argument
c c, a tag has a closed last argument, and a stage has a tail that
cannot become c. This excludes the pending case. In the exposed
case the weak head prefix of T* first gives λc with the stage body.
Applying it to the fresh c under the binder recovers precisely that
body before the restricted suffix.

For the ordinary T* record, Q c weak head reduces to c N with N
convertible to U or e U respectively. In the first case N satisfies
the rotated equation. In the second case N weak head reduces to
e U′ with U′ =β U, so add all such N* at zero as well. At an
abstraction endpoint these expose λc.(U′)* c by the actual first
head steps. Thus the raw comparison at the penultimate argument
projects to an allowed zero record in either case. The rest of the
single-column descent is unchanged. This proves all distinctions,
including A ≠β B and the infinitely many unmerged tags.

For the particular counterexample take

    W₀ = λr t.κ₁(r r t),       T = W₀ W₀ v.

The one-letter equation holds for every closed v. After substitution
the body of W₀ reduces under its binders to H(λc.r r t c). Thus
Y(v) equals A. The two-step unfolding of Y(v) and the calculation
under the binder of X(v) still give X(v) =β Y(v). This proves
the claimed repair even when v contains the new classifier itself.

## Tenth follow-up: copy the new pending shape

**Approach.** Duplicate the two argument positions of a list end,
then test whether the free index of the selector and a recursive
operator have different possible heads. Use that difference to try
to absorb the duplicate as well.

**Counterexample at a1bfa53.** Write B_c(M) for the body of H(M)
opened at c, so H(M) = λc.B_c(M). This B_c is unrelated to the
supplied point B. For a closed v take

    W = λr t b d.B_b(λc.r r t c (c c))
    Y(v) = W W v
    Z(v) = λc.Y(v) c (c c).

With d unused, Y(v) head reduces in two steps to λb d.B_b(Z(v)).
Thus Z(v) reduces under its binder to H(Z(v)). Use the normal
one-binder vₙ above. Give Z(vₙ) distinct new colors.

The pending-body proof for D applies directly with Y(vₙ) instead
of i t. The possible last arguments before reaching the two binders
are the distinct normal vₙ, which are not numerals. Comparisons
after reaching the two binders, or after consuming the first of
them, strip the unused binder and give smaller comparisons of the
exposed H records. Against the newly admitted pending forms the
last arguments c c and c cannot meet. In the fully exposed case
H(Z(vₙ)) uses Z(vₙ) at its own color. Thus minimality again gives
distinct fixed classes outside all tags. The same preimage conclusion
follows because the only changes to the ends retained conversion
to tags or tagged points. The list B,Z(v₁) escapes this version.

## Eleventh follow-up outline: pass the operator and argument separately

Give the selector a different head at a fresh index. For the new
recursive calls use a pair of open expressions, an operator and
its argument. Check finite cycles of these pairs, with the operator
exposing an abstract constructor. Verify the test both for Z and for
a recursive call in which the last argument supplies the operator.
Probe the test with a call inspecting its last argument first.

## Simultaneous repair by finite cycles of pairs

**Ordinary theorem.** The two-argument version can absorb Z(v) for
every closed v, and a larger family in which even the operator of
the next call is computed from the current argument. The tagged
points, the earlier tests and their distinctions remain. In particular
the supplied A and B remain distinct. No second classifier is used.

### Construction and test

Make the following change to the selector before tying the recursion:

    i = Θ (λp t.t I (test(p,t)) t).

Here p is a local recursive variable. The syntax simulation uses the
new text. At each actual Church index t the prefix t I acts as I up
to β. The branch selection before the final t is still exact: with
the branch abstractions replaced by fresh variables the prefix
reduces to the chosen variable by weak head steps. At a free index
z, however, the operator i reduces to λz.z I (test(i,z)) z.
In particular the body keeps head z with three arguments.

Write π₁ = λx y.x and π₂ = λx y.y. Use a fresh free symbol h for
the following closed constructor in a new test, separate from the
previous use of h:

    L = λs t b d.B_b(λc.(s t π₁) (s t π₂) c (c c)).

Take a finite nonempty cyclic sequence of triples Oⱼ,Tⱼ,Sⱼ open
only in h. Check ordinary open β proofs, with indices modulo length,

    Oⱼ =β h Sⱼ,
    Sⱼ Tⱼ π₁ =β Oⱼ₊₁,        Sⱼ Tⱼ π₂ =β Tⱼ₊₁.

Use * for h := L. For any accepted position the new choice is

    Z(O,T) = λc.O* T* c (c c).

Split the proof row again by parity. Enumerate the finite certificates
with a marked position by the same tree and script decoder, using
an old fallback on failure. Keep the displayed lambda and application
nodes literal. The decoder supplies only O and T. The test persists
under conversion of those two open expressions, so their unevaluated
versions are allowed. The recursive calls of the classifier use
exactly L built from its own stage, by the same recursive substitution
as before.

For the descent, admit at color zero Z(O,T) for all passing positions,
including β-equivalent versions of the open operator and argument.
Also admit their H images. In open syntax O weak head reduces to
h S′ with S′ =β S. Thus O* first exposes literally λt b d with the
body of L after substituting (S′)* for s. In O* T* the last argument
is still T* at every stop before reaching the two binders. They have
body B_b of the next Z, with open operator S′ T π₁ and argument
S′ T π₂, admissible by the certificates. Hence Z reduces to H of
the next choice up to β. Going round the cycle proves periodicity.
The second-row link and fixedness of A then give Z =β A as before.

In the pending comparison against a nonzero list end, the preceding
argument for two pending ends applies up to comparison of O* T*
against i t. At an application endpoint the two operators would
meet. But O* exposes λt b d with two binders inside the first.
The selector i exposes a variable head inside the first. Confluence
excludes this regardless of the value of T*. At an abstraction
endpoint strip the extra binder as before. The next Z has color
zero, so the exposed H comparison is a smaller conflict. All other
old checks still apply: only the zero side can be a new record,
its pending last argument c c cannot meet an exposed tag or stage,
and a fully exposed comparison uses the next zero record.

### Two controls

Write ⟨u,v⟩ = λs.s u v with a fresh binder. Take

    D = λr.h (λt.⟨r r,t⟩),    O = D D,    T = v.

Use S = λt.⟨D D,t⟩. The length-one test passes. Substituting L and
reducing the projections inside D gives exactly the W in the Z(v)
example. Thus even the list B,Z(v₁) now has no third point.

For n ≥ 1 use instead

    V = λr₁ … r_{n−1}.h (λt.⟨t r₁ … r_{n−1},t⟩),
    O = V V … V       (n copies in total),       T = V.

After supplying n−1 copies of V the next operator and argument
are again O and V up to β. This includes n = 1 with no initial
binders. The argument is used as the head of the next operator,
not merely carried along. Both controls work with one test and
without a bound on n.

## Twelfth follow-up: test the argument before returning the binders

**Approach.** Insert a variable-headed test before the two binders.
At an early stop compare the number and shape of arguments with a
fresh index. At a later stop compare the still-pending branch itself.
Try a single numerical recursion for all lengths of this test.

**Survivor at 9aec6f0.** Write t I^q for t applied to q copies of I,
with q ≥ 1. Define, with fresh names,

    W_q = λr t.t I^q (λb d.B_b(λc.r r t c (c c)))
    Y = W_q W_q vₙ
    X = λc.Y c (c c).

Here vₙ = λx.x x … x has n+1 copies of x, with n ≥ 1. The head
calculation of vₙ I^q reaches literally I, so Y exposes λb d.B_b(X)
and X reduces to H(X). For a fixed q give distinct new colors to
the X for different n.

The pending comparison again reaches either a smaller conflict or
a comparison of Y at an application endpoint. At an early stop Y
retains vₙ. These tags differ from each other and from numerals.
Against a pending O* T* of the pair test the operators cannot meet:
W_q W_q exposes λt with variable head t inside, whereas O* exposes
two more binders. At later application stops the last argument of
Y is a reduct of the branch λb d.B_b(X). The operator reduces to
I and so cannot meet O* or i. The branch cannot meet an early tag.
Two late stops comparing different n supply a smaller comparison of
H(X) records by dropping the unused binder of the branches. This
exhausts stops because the prefix reaches literally I before its
last application. The one-argument pending forms have last argument
c rather than c c. As before the fully exposed stages give smaller
conflicts. Thus these are distinct self-only fixed classes, and the
program returning B and the case q = n = 1 succeeds on this family.

## Repair for unbounded lengths of the argument test

Add a proof-row option for every pair of positive integers q,n using
a finite numerical decoder. This is one modified classifier for all
lengths. Two auxiliary expressions, written as recursive equations
implemented with Θ, suffice:

    R(0,t) = t,                  R(j+1,t) = R(j,t I),
    V(0,x) = x,                  V(j+1,x) = V(j,x) x.

Use tests of zero and predecessor on the numerical argument, selecting
the displayed branch before evaluating the other arguments. At every
actual representative of the number, the choice reaches that branch
by weak head steps. This follows by the same fresh-variable test as
for the selector. Thus R(q,t) =β t I^q even at fresh t. Put
v = λx.V(n,x). Then v =β vₙ and R(q,v) reaches literally I by weak
head steps: the first q choices build the pending arguments, v I
supplies I for x and the V recursion leaves a spine of identities.
There is no claim that merely being convertible to I would suffice.

Use W′ given by replacing t I^q in W_q by R(q,t), with the actual
numerical expression for q, and return the literal X using W′ and v
as the extra Nⱼ. As before the selector consumes its last index
before returning the two binders with H(Nⱼ) inside. Add X and H(X)
at zero. The prefix calculation shows X reduces to H(X) at the
actual indices. The link therefore makes X equal to A. Congruence
under the binders of W′ and the tag gives the same conclusion for
the displayed W_q and vₙ using the new H.

To check separation only the opposite nonzero ends need the pending
test. At an early Y stop the last argument v cannot meet the numeral
of i t. At a later application stop the operator reduces to I, so
cannot meet i. The comparison of the other pending positions and
the fully exposed case are unchanged. No comparison among the
different zero records is required. This preserves A ≠β B and all
the unmerged tags. Each guess from the three displayed families is
now A even when it appears beside B.

### A limit that survives all three repairs

The restriction on the pair test remains real. A separate guard
already suffices. Put K₀ = λx y.x, take the closed normal tags

    tₙ = λx y.x y vₙ,

and in the last counterexample replace t I^q by t K₀ I and vₙ at
the initial call by tₙ. At those tags tₙ K₀ I reduces by weak head
steps to K₀ I vₙ and then literally I. These tags are mutually
different and none is a Church numeral: the sole argument of a
positive Church numeral's head variable is replaced here by two
arguments. The early operator still exposes λt with variable head t,
so it cannot meet a pair-test operator. At a late stop the operator
reduces to I and the final argument is the two-binder branch.

For a comparison against a zero record from the numerical repair,
early tags tₙ cannot meet its one-binder v. Nor can they meet a
late branch, whose body after the two binders is a stage. A late
branch cannot meet a one-binder v either. At two late stops the
branches again give a smaller conflict of H records after dropping
the unused binder. This also separates different n of the new
family. The old comparisons with i t and the pending one-argument
forms apply unchanged. Hence the new family survives even the
unbounded numerical repair. Its terms are fixed with only their
own preimage because the additional list ends still represent
only tags or tagged points.

All these examples use explicit applications and β only. In each
version the displayed terms refer to that version's own classifier.
Changing an implementation cannot alter the preimages of the old
closed terms under the old operator. The examples show why a rule
for all unknown pending computations is still needed for #88.

## Thirteenth follow-up outline: verify a computation instead of counting arguments

Replace the numerical repair by one test for open combinator programs
acting on closed combinator data. Check a free-head calculation and
an exact stopping state at I. Use an interpreter whose head steps
implement these checks on the actual data. Compare the open operator
to the selector even when the tag itself is a numeral. Verify coverage
of both the numerical family and the two-binder counterexample.

## A single check for finite sequences of argument tests

**Ordinary theorem.** In place of the numerical repair, one more
proof-row option can absorb both counterexamples from the preceding
two sections, including arbitrary finite nestings of the following
tests. Retain the pair test and both earlier open tests. The selector
still uses the extra I before its own numerical test. This version
has one classifier and preserves the distinguished A,B and infinity.

Take a nonempty finite list of open application trees g₁,…,gₖ over
S,K₀,I and a free variable t, and a closed tree v. Use the combinator
head rules

    S x y z ↦ x z (y z),       K₀ x y ↦ x,       I x ↦ x

with any remaining arguments attached. Require finite head traces
to the following endpoints for every j:

1. gⱼ(t) reaches the free head t with any number of arguments.
2. gⱼ(v) reaches the single leaf I with no pending arguments.

Write G(t,R) for g₁(t) (g₂(t) (… (gₖ(t) R)…)). Use the recursive call

    W = λr t.G(t, λb d.B_b(λc.r r t c (c c)))
    Y = W W v
    X = λc.Y c (c c).

The result is X =β A for every accepted list. Tree notation here
means the usual closed lambda definitions of the combinators with
the variable t left free. An arbitrary proof of convertibility to I
is not the stopping test.

### Actual implementation of the check

Enumerate the finite trees and traces in the numerical proof row.
Each branch can be checked by inspecting the head spine and forming
the next finite tree. Use an older valid fallback on failure. For
actual bodies interpret a tree by recursion: a leaf returns the
literal combinator or the supplied variable value, and an application
returns the two recursive calls applied to one another. Use Θ and
finite case selection as in A029 §2. At a constructor the selector
reaches the chosen expression literally by testing with fresh variables.
For the application case its two unevaluated calls are the chosen
expression. Code projections can remain unreduced.

Here is a precise head invariant for this interpreter. A representation
of a tree may be its unevaluated interpreter call with any numerical
representative of its code and a representation of the value of t.
It may also be the literal leaf or the application of representations
of the children. These alternatives are inductive, with a closed
interpreter call for v requiring no environment. Reading along the
left spine exposes the literal head leaf, with representations of the
ordered arguments still pending. This follows by expanding a call at
one constructor at a time and using the supplied representation at
a variable. Each saturated head rule above now takes respectively
three, two or one lambda contractions to representations of its
right side with the old remaining arguments. Induction along the
trace gives the stated free head or **literally** I. At I without
arguments expose that leaf and stop. In particular, with an additional
branch pending on the right these same steps occur before consuming
that branch.

Use a fixed recursive fold on the list, taking the branch R as
its final argument. In notation for its body put

    Fold = Θ (λf l t. (empty l) (λr.r)
                         (λr.Read (first l) t (f (rest l) t r))).

Read is the interpreter. The weak head prefix of Fold l t R keeps
R last until the selected binder consumes it. In the nonempty case
this gives the current test applied to Fold (rest l) t R. At the
actual v the current test reaches I exactly, and control returns
to that next fold. The empty case returns R. Thus before exposing
the two binders every application stop after the substitution of v
has final argument either R or a term convertible to R. In particular
a pending recursive fold as final argument is convertible to R by
the remaining finite traces. No step counts or normalization bounds
for numerical expressions are assumed.

Use the literal W template with Fold l t in place of the finite
nesting, and the closed interpreter call for v. List projection and
tree computation under the binders recover the displayed finite W
up to β. The head argument above applies directly to the unevaluated
template, which is what matters for the colors.

### Why this preserves B

Add these literal X and H(X) at zero. The head trace gives the
two-binder branch with recursive call X unchanged. Thus X reduces
to H(X), and the second-row link collapses it to A. Check the
pending comparison against a nonzero list end, as in the pair test.
While Y still has its original last argument, its operator W W
cannot meet i. Under a fresh index t the operator exposes a body
with head t. Its last argument is either convertible to the branch
or has head t with **at least one** argument from the next test.
Neither can meet the bare t ending the selector body. Confluence
and congruence at a free head give this exclusion even when the
numbers of arguments agree. At any later application stop the last
argument is convertible to the two-binder branch, which cannot meet
a numeral: after the two binders the body is a stage. The remaining
cases strip the unused binder or project the exposed stage as before.
The proof does not compare different zero tests with each other.

### Checks and scope

For q copies of I use g(t) = t I^q and the compilation of vₙ.
For the two-binder example use g(t) = t K₀ I and the compilation
of λx y.x y vₙ. For clarity, bracket abstraction using [x]x = I,
[x]M = K₀ M when x is absent, and S on the two children otherwise
has the following head property. With a supplied argument it
simulates substitution along the demanded spine, leaving a suspended
substitution on each argument. This follows by the I and K₀ rules
in the two base cases and the S rule in the application case.
For vₙ supplied I, the demanded left spine consists entirely of
copies of I and ends at I. For the other tag the first application
supplies K₀ and the second supplies I, exposing K₀ I with the
remaining argument ignored. It too ends at I. Both open tests have
head t. For a nested example take v = I and any positive number of
tests g(t) = t, which includes t (t R).

This proof is about computations with the indicated head traces.
It does not cover an arbitrary computation using the pending branch
internally, or turn a general join M =β C M into such a trace.
The unique-preimage test still applies to this version because the
new list values again belong to the old tagged classes. The existence
of unlisted fixed points for this last version is unresolved here.

## Fourteenth follow-up outline: pass the branch through an argument

Test the finite sequence repair with a call that sends the branch
to a fresh variable and supplies I. List every application stop.
At an overlap under a free index, substitute the actual guard tag
only after checking that the common endpoint is closed in that index.

## Self-only answers even after the finite sequence repair

**Ordinary result at 8d7a46f.** There are still infinitely many.
For each m ≥ 0 define

    R(r,t) = λb d.B_b(λc.r r t c (c c))
    W_m = λr t.t I^m (λy.y R(r,t)) I
    Y_m = W_m W_m I,        X_m = λc.Y_m c (c c).

Here y,d are fresh and t I^0 means t. Write R_m for R(W_m,I).
After consuming I, the computation of Y_m removes the m copies
of I and reaches

    I (λy.y R_m) I → (λy.y R_m) I → I R_m → R_m.

Thus X_m reduces under its binder to H(X_m), because the first
binder of R_m accepts c and the second ignores c c.

**Check the pending operators.** Assign separate new colors to
the X_m. The earlier two-binder comparison still applies. When
comparing Y_m at an application endpoint, all stops before R_m
are covered by three cases. The operators below may be reduced
further, including under their binders.

* Before the last argument I of W_m W_m I is supplied, the operator
  exposes λt.t I^m (λy.y R(W_m,t)) I. Its body has m+2 arguments
  and ends in I.
* From that substitution up to (λy.y R_m) I inclusive the last
  argument is I and the operator exposes λy.y R_m.
* At I R_m the operator is I and the last argument comes from R_m.

These cases distinguish different m at two early stops by the
number of arguments. An early and a middle operator have different
arities at the free head. Two middle operators give a comparison
of R_m and R_n at a proper position by opening the binder and
stripping the free head. At a last stop R_m cannot meet I. Two
last stops compare the branches directly. At each branch comparison
drop the unused d to obtain a smaller comparison of H(X_m) and
H(X_n). This covers all different new colors.

Against i t no last argument can meet the index numeral. Against
the pair test the operator cannot expose the required two further
binders under its first binder. Against the finite sequence test,
a late stop in that test has last argument reaching its two-binder
branch by the exact head computation of the remaining fold. This
cannot meet I. If it meets R_m, factor to the branch at the same
abstraction endpoint and drop d as before.

It remains to check an **early** stop of the finite sequence test.
Its operator has a variable head with at least one argument under
the first binder. The last argument either reaches a two-binder
branch or has a variable head with at least one argument from a
further test. Thus it cannot meet I, ruling out an early X_m stop.
The last X_m stop has operator I with no arguments at its bound
head. Only the middle case λy.y R_m remains.

Open both operators at a fresh y. A comparison forces just one
argument at head y. The remaining fold must be empty, since a
nonempty one has head y with an argument and cannot meet the
abstraction R_m. At that empty fold, exact factorization gives a
common reduct of R_m and the literal branch R′(y) of the other
program with y for its tag. To see that this is a comparison with
the actual tag, let v be the actual closed interpreter call of
that program. The endpoint reduces from R_m, so y is absent there.
Substitute v for y along the path from R′(y). The endpoint is
**unchanged**, hence has the very same size. R′(v) is the two-binder
branch with the actual zero record in its body. Dropping d gives
a smaller conflict. This argument never needs a trace for a free
tag to pass the closed test.

The other records and the fully exposed stages were checked in
the previous descent. Thus the X_m are distinct and untagged and
have only themselves as preimages, even under all positive iterates.
The list B,X₀ is an explicit escape. This resolves the existence
question left open in the preceding section for that version.

## Fifteenth follow-up outline: two forms of a finite test

Allow either direct application to the remaining computation or
submission of that computation to a fresh variable followed by I.
Check all mixed lists by the last-argument comparison. Then test
the limit of using just those pending shapes with a numerical
last argument and an unused binder.

## Mixed finite tests collapse the identity-mediated answers

Give every accepted test in the nonempty sequence one additional
bit. For the two bit values use, respectively,

    g(t) R,                 g(t) (λy.y R) I,

where R denotes the remaining fold on the same tag and the same
branch. Put this choice **inside** the selected lambda on the
last argument of Fold. In particular no numerical control step
takes place between consuming that last argument and exposing the
indicated application. Test the bit while selecting the branch
binder as in the index selector. Keep the empty case unchanged.

The second form reduces by the exact trace to I (λy.y R) I,
then (λy.y R) I, then I R and R. The new application stops have
last argument I or an expression convertible to the two-binder
branch. Neither can meet the last numeral of a nonzero selector.
Under a fresh index the last argument for the second form is I,
which is different from that index. If a first form is followed
by a second form, its last argument still exposes a variable head
with at least one argument. This verifies the two comparisons
needed in the proof for finite sequences. All these tests have
color zero, so no separation between their own results is needed.

The single second-form test g(t) = t I^m with tag I is accepted
for every m ≥ 0. After reduction of the tree interpreter and empty
fold under the binders it gives precisely the W_m of the preceding
escape. Thus every X_m for the new operator collapses to A along
with the earlier tested calls.

## A numerical escape from both forms

**Ordinary counterexample.** The mixed tests do not settle #88.
For n ≥ 0 take the actual Church numeral cₙ and put

    W = λr t.t I I (λu b d.B_b(λc.r r t c (c c))) t
    Yₙ = W W cₙ
    Xₙ = λc.Yₙ c (c c).

The fresh binder u is unused. Put Rₙ = λb d.B_b(Xₙ).
The term cₙ I I reaches literally I by weak head steps. Hence
Yₙ exposes Rₙ and Xₙ reduces to H(Xₙ). In particular the program
returning B and X₀ needs no tests of unknown equality.

Give Xₙ fresh colors. At every application stop before exposing
Rₙ the final argument of Yₙ is cₙ. The pending operator either
exposes λt with head t applied to **four** arguments ending in
bare t, or reduces to λu.Rₙ. The second case begins immediately
after consuming the original tag. Check the comparisons of this
operator as follows.

* Different n have different final numerals. Against i the early
  operator has four arguments at its free head instead of three.
  The late one has a binder as body instead of a variable head.
* A late mixed test ends in I or a term convertible to a two-binder
  branch with stage body, neither a Church numeral. An early mixed
  operator exposes a variable head whose last argument cannot meet
  the bare index, as proved above. This excludes both the early
  numerical operator and the late one with a binder as body.
* A pair-test operator O* first exposes λt b d with a stage body.
  This excludes the early numerical operator. Against the late
  operator, open at fresh u. The specified common endpoint of the
  bodies descends from Rₙ, so u is absent. Substitute the actual
  argument T* of the pair record for u on the opposite path.
  The endpoint remains unchanged. The two-binder comparison is now
  against the actual successor Z of the pair, and dropping d gives
  a strictly smaller conflict. The substitution is legitimate even
  if the pair's transition uses its argument many times.

Comparisons after reaching the two binders give smaller conflicts
as before. Pending calls with last argument c cannot meet c c,
and exposed stages use their respective input colors. Thus the
new Xₙ are pairwise distinct, outside all tags and fixed with
only themselves as preimages. This counterexample uses the
specific three-argument selector. It does not assert that every
possible choice of list program admits the same escape.

The starting version and each repaired version considered here
therefore admit explicit self-only answers. The repairs prove
collapse for the specified families after rebuilding the operator,
including arbitrary finite mixtures of both verified tests. They
do not prove a collapse for arbitrary full syntax or settle Q001.

## Sixteenth follow-up outline: a missing suffix of the application spine

Forget the numeral, the selector arity and the branching program.
Check all single-classifier versions for the shape of the final
argument in a pending comparison. Put a fresh normal argument
there, supplied to an unused binder after the variable that the
stage actually needs. Generalize to a finite string of arguments.
After the used binder is consumed, check that a pending comparison
already has a smaller reduct. Distinguish an effectively supplied
missing string from nonuniform existence. Test whether mere
enumeration of more shapes removes the obstruction.

## A common obstruction independent of the selector

**Ordinary theorem.** The numerical escape was using more information
than needed. One construction works against every single-classifier
version above, from 930297c through fb3f3e5. It reads neither the
selector arity nor its tests. It embeds **all closed β-classes**
injectively into fixed classes with only themselves as preimages.
Three fixed choices of its parameter give a finite answer even if
the two supplied points are arbitrary fixed classes of this operator.

Here is the construction for those versions. Extract the body
B_z(x) from the literal C = λx z.B_z(x), with fresh names. Set

    W = λr t z d.B_z(λc.r r t c (c c c))
    X(T) = λc.W W T c (c c c).

The last binder d is unused. Arguments associate to the left.
Four contractions under the binder reduce X(T) to H(X(T)) where
H(M) = λz.B_z(M). The last argument of a pending call in the old
records was c or c c. The new one is c c c. More generally a
single missing string of last arguments suffices, even if every
individual argument occurs.

### Precise hypotheses on the comparison

Use a single classifier with the stage, item and tail calculation of
[the one-classifier construction](#one-classifier-with-no-additional-layer).
Keep a collection of input records, possibly open in auxiliary names,
including the literal ends. Forget their colors. At any abstraction
endpoint of a record, open the binder at a fresh c. Require one
of the following descriptions of the **given endpoint**.

* A tag, with a body c v for closed v.
* An exposed stage as in H(U), with U a record, or the corresponding
  raw stage with penultimate argument P. For the latter require that
  a reduction of P to c V gives V as a reduct of a record in the
  enlarged context. Use the stage with the same initial tail G_c t₁.
* A pending body. It cannot be a reduct of an exposed ordinary stage.
  In the applications here its final argument is variable-headed at c,
  which suffices: a stage tail never reaches a variable head. More
  generally it suffices to check this incompatibility for a common
  endpoint with B_c(X(T)).

One may use the descriptions proved by head factorization, without
deciding among them. Fix a nonempty finite string P₁(c),…,Pₖ(c)
of β-normal terms open only in c, each actually containing c.
Require the last to have head c.
Require that no pending body in these descriptions ends in the
literal application suffix

    L U c P₁(c) … Pₖ(c)

with L,U closed. Here L may itself be an application. The final
arguments are inspected in order on the left spine, not by searching
for subterms anywhere. One may weaken the exclusion to endpoints
having no size-decreasing β-step. For the displayed example k = 1
and P₁(c) = c c c.

### Proof with a string of arguments

Define with all dᵢ unused

    W = λr t z d₁ … dₖ.B_z(λc.r r t c P₁(c) … Pₖ(c))
    X(T) = λc.W W T c P₁(c) … Pₖ(c).

Only the occurrence inside the inserted recursive call binds c.
Closed T may contain redexes. The k+3 steps under the outer binder
give H(X(T)) by first restoring W, then supplying T and c, then
discarding the k arguments.

Consider failures of either assertion:

1. No X(T) meets any record up to β.
2. If X(T) meets X(U) up to β, then T =β U.

Use confluence and minimize the node count of a common reduct across
both kinds of failure and all contexts. In particular the endpoint
admits no strictly size-decreasing contraction, since any such step
leaves both original sources unchanged.

Factor the path inside the binder of X(T) into a weak head prefix
and its restricted suffix. Before supplying t, every endpoint still
ends in T′ c P₁(c) … Pₖ(c) where T →* T′. The operator preceding T′
is a reduct of W W, hence closed. This is the early case. After t
has been supplied, the stop before supplying z has an abstraction
applied to c. Even after reductions under that abstraction, replacing
a variable by a variable preserves body size. Contracting the redex
strictly decreases total size. After supplying z, any stop before
finishing the dᵢ likewise has an unused binder applied to an argument.
Reduction under that binder cannot introduce a use of it. These stops
are impossible at the chosen endpoint. All later paths pass through
the exposed H(X(T)) after factorization.

Two early descriptions force a common reduct of T,U at the position
before c. An early description cannot meet a tag because Pₖ(c) is
open. Its head c also excludes stage tails.
Indeed the item at the front of a nonempty tail cannot expose a
variable head, and G_c t₁ has the same property by the six-step
split. An early description cannot meet a pending record by the
missing suffix. These exclusions also handle an early description
against an exposed X(U).

In the exposed case a tag is impossible by the stage shape and a
pending record was excluded by hypothesis. Apply the ordered
comparison starting at the ordinary argument c X(T). If the path
uses any list link, its first join gives a smaller comparison of
X(T) with a literal end. With no link it gives a smaller comparison
against X(U) or the opposite input record. For a raw argument use
the [penultimate-argument calculation](#the-selected-argument) to
recover a record at the same argument endpoint. Thus every remaining
case contradicts minimality. This proves both assertions.

Since X(T) is outside the list, a join of C X(T) and C Z cannot
use a link either. Hence Z =β X(T), and induction gives the same
result for every positive iterate. Congruence supplies the converse
to assertion 2 when T =β U. No η rule or reduction bound was used.

### Application to the previous attempts

The records already checked there meet these requirements. The
single-argument ends and the calls λc.Y c have pending last
argument c. The two-argument ends, pairs, numerical calls and
either type of mixed test all have pending last argument c c.
When the last argument has been consumed their stated exact
head paths give a tag or an exposed stage. The open-operation
and word tests use the raw-stage alternative. Thus c c c works
simultaneously. An unlimited change in the numerical test, the
number of cases or the time taken inside Y does not affect this
argument if these contracts remain valid.

A program can parse the literal two outer binders of C and construct
X(T) by substitution and abstraction alone. With the prescribed
tagged anchors, the list B,X(I) succeeds. Even without knowing
whether the supplied points are tagged, use X at Church zero, one
and two. Pairwise inequivalence leaves at least one third class.
For a fixed missing string this is one program for the whole family,
including classifiers simulating that program on their own syntax.

## Seventeenth follow-up outline: overlapping tests and unbounded markers

Strengthen the test by putting the parameter in an ignored argument
and supplying the stage variable immediately after self-application.
Check the two surviving head abstractions, the positions of the free
variable, and the possibility of nonnormal inputs. Count how many
different suffixes the comparison method must cover at each length.
Check exactly what information the selecting program needs.

## A necessary application shape for any further repair

There is a stronger test than an absent final argument. It applies
even when the set of pending records is infinite, the program can
inspect arbitrary syntax, and no bound is placed on the number of
arguments used across all records. It requires the same stage
projection and incompatibility with pending bodies as above.

### Construction

Fix k ≥ 1 and j in {1,…,k}. At every position other than j choose
one of c and c c. At position j put c T, where T is an arbitrary
closed term. Write Pᵢ(c,T) for these arguments. Now use

    W_T = λr z d₁ … dₖ.B_z(λc.r r c P₁(c,T) … Pₖ(c,T))
    X_T = λc.W_T W_T c P₁(c,T) … Pₖ(c,T).

All dᵢ are unused. The parameter is supplied in the displayed
syntax, not as an extra argument of W_T. These are finite closed
terms. The same formula with T free defines an effective family.
X_T reduces to H(X_T) for every T.

Call a tag class [T] **seen** for these k,j and choices if some
pending record endpoint under its opened binder has body

    D E c P₁(c,T′) … Pₖ(c,T′),                 T′ =β T,

where T′ is closed and D,E are closed, each starting with exactly
k+2 lambdas, with the last k binders unused. Require the two
abstractions to be convertible. Count only endpoints of the record
itself with no size-decreasing step, including steps inside the body.
These requirements concern the actual pending endpoints in the given
comparison argument. A tag may be seen without the new point meeting
that record. No decision procedure for this condition is used.

**Theorem.** Every unseen tag gives a fixed point outside all records,
with only itself as a preimage at every positive iterate. Its point is
different from the point of **every** inequivalent tag in the same
family, even a seen one.

### Exact endpoint proof

Fix one unseen T. Minimize the size of a join of X_T with a record
or with any X_U for U not convertible to T. As before, after a
complete head prefix the stage comparison would give a smaller join
starting at X_T. A pending endpoint opposite an exposed stage is
excluded by hypothesis. After the self-application W_T W_T has
contracted, the next step substitutes c for z and strictly decreases
size. This is still true if the binder body has reduced first.
All subsequent pending dᵢ steps strictly decrease size too. The
restricted suffix of head factorization preserves each such redex
at a stop before its contraction. Thus the only possible unexposed
endpoint on the X_T side uses **zero** head steps after opening c.

At that stop both copies of W_T reduce separately, giving D and E.
The k+2 binders remain, and there cannot be another binder because
the body is a stage. Unused binders stay unused and D =β E.
The argument c is a variable. Each Pᵢ keeps head c and only T can
reduce inside c T. Thus the exact body has the displayed form. It
cannot meet a tag body or an exposed stage. A pending record there
would see [T]. For a second early X_U the same position would give
a common reduct of T and U. This proves the theorem. It also shows
how coarse the necessary test is: one could demand actual reducts
of the same W_T at D,E instead of merely convertible abstractions.

The preimage conclusion again uses absence from the literal ends,
not just separation from the supplied points. If no tags are seen
for one choice, this gives another injection of all closed β-classes.

### Quantitative consequences

* For each k there are k times 2^(k−1) mutually incompatible shapes
  of the displayed kind. The number of initial lambdas of D fixes k.
  Among the k arguments exactly one is c applied to a **closed**
  child. This distinguishes j from occurrences of c c. The other
  positions determine the word. Distinct tag classes cannot share
  one displayed endpoint. Thus coverage of every X_T by the old
  records requires every shape and every tag class at each shape.
  This counts endpoints, not programs. One program may have many
  endpoints.
* If at one shape at most b tag classes are seen, try b+3 distinct
  Church numerals as T. At least three are unseen, so at least one
  point differs from both supplied points. Even the weaker bound
  that at most b of these numeral classes are seen suffices.
* There is no need to find the good shape within a known finite
  menu. Return the union of the lists for the entire menu. In
  particular, if a computable positive k on the given syntax has
  fewer than k times 2^(k−1) shapes represented, one algorithm
  suffices: use three numerals at every shape of that length.
  The bound can also be a fixed constant for a proposed method.
* A bound on the lengths of consecutive final arguments containing
  the opened c suffices by taking k larger. This allows the arguments
  themselves to be arbitrarily complicated. Independently, a bound
  on the initial binder counts of the leftmost operator at pending
  endpoints suffices by taking k+2 larger. The latter test allows
  unbounded numbers of arguments. Merely allowing all final
  arguments or all head arities separately does not guarantee
  coverage of their simultaneous positions.

For each finite menu the selecting program simply parses the
literal classifier body, constructs all the indicated terms and
halts. Its behavior elsewhere is immaterial to this obstruction.
The required bound or menu must hold for the construction on that
very program, including any response to its output. It would be
invalid to inspect the resulting operator, enlarge the menu, and
assume the operator stays unchanged. Nor does the counting argument
prove that a finite lambda program cannot generate every shape.

## Eighteenth follow-up outline: no finite bound on the number of tags

Use self-reference on the tag parameter, not on the selector code.
Check whether a partial program that changes every seen tag can
supply an unseen one. Use the fixed family again to avoid two
arbitrary anchors without recognizing their tags. Keep track of
which guarantees must remain true on a self-referential input.

## Unbounded sets of tags: an effective obstruction

There is a further obstruction even if a pending shape occurs at
infinitely many inequivalent parameters. Fix one of the k,j,word
choices of the preceding theorem. Suppose a partial computable
operation D on closed syntax satisfies

    if [T] is seen, D(T) halts on a closed term different from T modulo β.

No condition is imposed on other inputs. D may inspect all the
syntax of T and the current classifier. In particular this is not
a test of whether a tag is seen.

**Theorem.** From D and the indicated shape one can uniformly give
a list of three fixed points containing a third class for arbitrary
inequivalent supplied fixed points A,B. With the original tagged
anchors one point suffices. No bound on when D halts is needed.

We use the [closed syntax construction of A018](../research/approaches/A018.md).
For a partial program depending on the text of its own resulting
term T, one effectively obtains a closed T that is β-equal to the
returned term if the program halts. Equivalently use the finite
template and numeral of A048: from a code b for U form the syntax
of U applied to the numeral for b, run the program on that syntax,
then decode its result. Apply the resulting template to its own
code. The text of T is available without waiting for the program.

Apply this construction to D. If [T] were seen, D(T) would have to
return something both equal and unequal to T. Thus [T] is unseen.
In particular X_T misses every tagged class, which proves the claim
for the original anchors. For arbitrary A,B at least two of the
three images with parameters T, I and λx y.x differ: T cannot equal
both normal forms and the unseen parameter comparison applies.
This gives the hypothesis for the following general conversion.

**From variation to a third answer.** Let U ↦ X_U be any total
computable construction on closed terms such that all X_U are
fixed and β-equal parameters give β-equal results. Suppose a
finite displayed cycle of parameters U₁,…,Uₘ has at least two
different image classes. The differing positions need not be
known. For each edge i → i+1 (cyclically) form a fresh parameter
Zᵢ by the same self-reference:

* Search in parallel for X_{Zᵢ} =β A and X_{Zᵢ} =β B.
* On the first equality return Uᵢ. On the second return Uᵢ₊₁.

Return all X_{Zᵢ} immediately as syntax. A hit in class A forces
X_{Uᵢ} =β A by compatibility. A hit in class B forces X_{Uᵢ₊₁} =β B.
If all outputs were in the supplied pair, every edge would start
at A or end at B. Starting at any vertex different from A forces
the next to be B and hence different from A. Going round the cycle
forces all vertices to be B. If there is no such vertex all are A.
Both conclusions contradict variation. This proves the conversion
with no promise about the equality searches outside the two classes.
The displayed three-parameter cycle therefore suffices.

For example D exists when the seen classes lie in two disjoint
computably enumerable β-closed sets of closed terms with known
members, one in each. Search for membership, then return the known
member of the opposite set. The sets need not consist only of seen
classes. More generally if a partial algorithm on fixedness proofs
separates the parameter classes occurring at this shape, it can be
used here only after specifying a computable change of the **parameter**
on every seen input. A label on the output classes alone does not
give that guarantee.

Consequently a uniform diagonalizer against every p that keeps the
stage comparison cannot supply even a single such effective shape
and changing operation on all its outputs. Compose that supplier
with the finite-list algorithm just proved. Even if the supplier
takes p's index as an extra input, specialize this composition to
its own index by the recursion theorem as in A018. For precision,
on index e and the supplied triple the compiled program calls the
supplier on e and the triple and returns the resulting finite-list
construction. The fixed index runs this behavior with its own index
in that argument. The supplier only needs to work on the triple the
diagonalizer actually gives for this index. On that triple there
is now a third answer. The guarantee must concern the exact index
used, not an extensionally similar classifier built for another
program.

This does not prove the existence of D for every possible repair.
If every parameter class is seen, applying the first self-reference
shows that no such D exists. The argument does not infer that a
missing class, without an effective witness or an effective change
on the seen classes, can always be found.

## Nineteenth follow-up outline: generate the missing strings

Test the boundary of the obstruction by changing a proof row.
Use one finite program for every length. Unroll applications and
unused binders by numerical recursion. Leave the last three
applications explicit when comparing with a nonzero end, and use
minimality to forbid stops after the first of these contracts.
Check lengths one and two separately. This would absorb the new
families without a preset bound on their lengths or parameters.

## One repair for every length of both families

**Ordinary theorem.** The missing-string condition is material.
On a modified mixed-test classifier all points in both new families
can be collapsed to A simultaneously, at every positive length and
every closed parameter. This includes the whole family used in the
application-shape count. Both anchors stay distinct and infinitely
many tags remain. This change does not cover arbitrary guesses.

Here are the precise templates, with either presence or absence of
the optional argument in brackets. Take a positive k and terms
Pᵢ(c) over c alone such that

* Pₖ(c) has a reduct headed by the free variable c,
* if k ≥ 3, P_{k−2}(c) cannot become closed, witnessed by a
  reduction to a normal form containing c or a reduct headed by c.

All other arguments are arbitrary, and closed constants may occur.
In particular Pᵢ can contain any chosen closed parameter. Use

    W = λr [t] z d₁ … dₖ.B_z(λc.r r [t] c P₁(c) … Pₖ(c))
    X = λc.W W [T] c P₁(c) … Pₖ(c).

The dᵢ are unused. With t present, it is passed to the next call
and the Pᵢ are independent of this binder. With t absent, the
second family above is obtained by putting c T at position j.
The argument conditions refer to ordinary reduction in the open
syntax before inserting the binder. They are enumerable by finite
scripts and persist under β by confluence. They include all the
normal strings in the first theorem. No restriction is imposed
on the computation of T.

### Exact implementation

Split the proof row once more. In the new option decode the mode,
k, the arguments and their required scripts, and the optional T.
Use a preceding valid fallback on invalid certificates. The same
application-tree compiler allows the free leaf c. Its unevaluated
Read expressions are convertible to the prescribed Pᵢ(c). Thus the
two argument conditions hold on the actual expressions. The
optional T decodes to a closed term. In the following construction
the numerical data are the same in the outer call and the call
under the binders. Select the mode and the three cases k = 1,
k = 2, k ≥ 3 before exposing the branch as in the selector proof.

For lengths one and two insert the displayed templates literally,
with those Read calls. For k ≥ 3 put l = k−3. Use two fixed
recursive programs with these head equations, where the P data
are implicit:

    Push(0,j,U,c)       →* U
    Push(n+1,j,U,c)     →* Push(n,j+1,U Read(j,c),c)
    Delay(0,V)          →* V
    Delay(n+1,V)        →* λd.Delay(n,V).

Here d is unused. These are Θ recursions selecting between two
branches by the zero test, using predecessor at a successor.
Use a fresh-variable branch test before substitution to obtain
the exact right sides by weak head steps. The accumulator and V
are passed unchanged except for the displayed applications. In
particular Delay does not evaluate its payload to build a lambda.

Write Calls(r,[t],c) for the literal concatenation

    Push(l,1,r r [t] c,c) Read(k−2,c) Read(k−1,c) Read(k,c).

Use the following literal templates in place of variable-length syntax:

    W′ = λr [t] z.Delay(l, λd e f.B_z(λc.Calls(r,[t],c)))
    X′ = λc.Calls(W′,[T],c).

There is no extra binder for l or for the argument list here.
The step data are inserted as expressions in this finite template.
As in the earlier selector, the recursive substitution restores the
actual stage operators under all binders. The names d,e,f are fresh
and unused. The Read operations in the prefix may receive sums
rather than the same numerical text as in the displayed W. Those
arguments will be discarded. In the recursive call under B_z the
original expressions are restored literally.

By induction on l, the prefix Push first produces W′ W′ [T] c
with l pending arguments attached. After the substitutions for r,
optional t and z, Delay consumes those l arguments and exposes the
**literal three binders** before the last three applications. They
consume those arguments and expose B_c(X′). This is an exact head
prefix, giving X′ →* H(X′). Separately, fully unrolling Push and
Delay under the binders and decoding the finite data gives W′ =β W
and X′ =β X. This conversion is used for coverage only. The color
proof uses the actual head prefix of X′. For k = 1,2 take X′ to
mean the corresponding direct template with the Read expressions.

### Comparison against the protected ends

Use X′ as the new N in the second row and give both X′ and H(X′)
color zero. C(H(X′)) =β A by the link, so X =β X′ =β A by
fixedness. The checks still needed are against nonzero records:
tags, stages on tags, and D(t) = λc.i t c (c c) at nonzero indices.

At a smallest conflict, a D(t) body either is exposed or still has
the last two arguments c and c c. The intermediate stop with
(λd.R) (c c) has a strictly decreasing step and is excluded.
Before X′ exposes its stage, its last argument still has a reduct
headed by c. No reduct of that argument can meet a stage tail.
For k ≥ 2 there are at least three final arguments at every
remaining unexposed stop, excluding a tag body. More precisely:

* For k ≥ 3, before consuming any of the last three applications
  these three arguments are preserved up to reduction. After the
  first such contraction every remaining stop has a strictly
  decreasing unused-binder step. At an earlier comparison against
  the pending D(t), strip the last two applications. The new side
  is an application ending in a reduct of Read(k−2,c). This argument
  cannot become closed. The other side descends from i t. It either
  is an abstraction or still has a closed last index. Both are
  impossible. This check ignores **all** intermediate computations
  of the prefix.
* For k = 2 the same three final arguments are c and the two Read
  expressions. Consuming c is strictly decreasing and every later
  pending stop has an unused binder. The third argument from the
  right is the free variable c itself.
* For k = 1 before c is consumed, the final arguments are c and
  the Read expression. This excludes the one-argument tag body.
  After consuming c there is only the unused-binder stop before
  stage exposure. To compare with a pending end, strip the last
  two applications. With no optional parameter the result descends
  from W′ W′. The root cannot already have contracted since the
  next step on c would strictly decrease size. Its last argument
  W′ has three binders before the stage, unlike a numeral.
  With the optional parameter the result descends from W′ W′ T.
  The T application likewise remains because applying to c would
  be next. Its operator exposes λt z d with a stage body, whereas
  i exposes a variable head inside the first binder. Thus no
  application reduct of i t can match, and an abstraction cannot
  match either.

These exclusions leave the original smaller stage comparison.
The tests do not require distinct zero records to be separated.
All response and tag arguments therefore survive. In particular
this is a finite-program example where **every parameter at every
shape** in the counting test must be seen: if one were unseen the
proved separation would contradict its actual equality to A. This
also prevents applying the changing-operation test indiscriminately.

## Twentieth follow-up outline: use the stage's own arguments

Instead of seeking an unused normal marker, supply the very same
tail as the stage, or even every argument of an actual stage.
Count the spine length at all eight stops. Make the unexposed
recursive call longer than any stage. Check the residual list in
the unbounded repair and state the exact general limitation on
using just a suffix to separate pending bodies from exposed stages.

## The obstruction to testing the final arguments alone

**Main result of this follow-up.** One program selects three
pairwise inequivalent fixed points on every earlier single-classifier
version **through the unbounded repair**. It needs no bound on the
selector, no search for a missing signature and no test of whether
a guess is B. It also works on a wider family. In the comparison
argument it suffices that pending bodies cannot end in a reduct of
the initial stage tail. There is a second version that only needs
exclusion of a simultaneous match to all five initial arguments.

These are restrictions on which comparisons a construction admits.
They are not hypotheses of #88. In particular they give an obstruction
to the common proof method, not a selector for arbitrary closed F.

### Exact family and the three-point program

Use the one-classifier comparison hypotheses above: the input records
include the literal ends, and their abstraction endpoints have tag,
exposed or pending descriptions. The raw exposed case must project
a selected argument to a record as specified above. A pending body
cannot also be an endpoint of an ordinary exposed stage. The records
and the selector may be infinite in number of cases and depend on
the whole proposed guessing program. Put

    L(c) = G_c t₁,        B_c(M) = F_c t₁ (c M) L(c),
    W = λr t z d.B_z(λc.r r t c L(c)),
    X(T) = λc.W W T c L(c).

The only new assumption for this version is that a pending body
cannot end in an argument reached from L(c). Unlike a variable-headed
marker, L(c) itself is a legal stage tail. Use X at the three Church
numerals zero, one and two. The syntax of L(c) is the last argument
of the body of C opened at c. The term B_z is obtained by opening
the same body with the indicated renaming and substituting for its
input. Neither extraction needs to reduce C.

**Proof.** Under the binder X(T) reduces to H(X(T)) in four steps.
Minimize a failed comparison with any record or a comparison at
inequivalent parameters, as in the missing-string proof. The same
variable-substitution and unused-argument steps exclude all stops
between supplying t and full exposure. The remaining early body is

    P T′ c L′,             W W →* P,   T →* T′,   L(c) →* L′.

It cannot meet a pending body by assumption. It cannot meet the
one-argument tag. To exclude an exposed stage **look one argument
earlier**. At rows 0 through 6 the penultimate argument of a stage
descends from c M, hence is still c applied to an argument. At row 7
there is only one argument with an abstraction as operator. Neither
matches the bare c preceded by the application P T′.

For a raw stage its penultimate argument can initially be Q rather
than c M. Here use the additional fact satisfied by all the raw
stages above: Q has a reduct with head c and one argument. Hence Q
cannot reduce to bare c by confluence. After a complete block the
new current argument is again c applied to an end. Alternatively use
the five-argument construction below, which does not need this
additional fact.

Two early bodies at the same endpoint give T =β U from their
respective arguments before c. At two exposed bodies the first
join of the ordered path gives the smaller conflict already proved.
This completes the proof. Thus X(T) misses the entire record set,
has only itself as a preimage under every positive iterate, and

    X(T) =β X(U)    if and only if    T =β U.

For all earlier single-classifier versions, pending last arguments
are c, c c or, in the unbounded repair, terms reducing to head c.
No reduct of L(c) can meet any of these by the six-step tail
calculation and confluence. The raw-stage check follows from the
open head calculations with Q c or D T c. In the generated prefixes
of the unbounded repair the last Read call remains until the final
contraction. The fixed last binders ensure that this contraction
already gives the stage. Thus this choice works even though every
shape in the preceding count can occur. The list B,X(I) works for
the tagged anchors. Three numerals work for any two supplied anchors.

### Copy every argument of an actual stage

One can drop the extra raw-stage fact and weaken the last-argument
exclusion to exclusion of one joint suffix. Fix a reference input
N, for example the protected tag u₁. With the definitions expanded
and applications associated to the left, write

    B_c(N) = D A₁(c) A₂(c) A₃(c) A₄(c) A₅(c).

Here D = λx y.y (x x y) is the first half of Θ. The arguments are
the second D, the functional supplied to Θ in F_c, t₁, c N and
L(c), in that order. They are actual finite syntax; each may
contain arbitrary program text. Suppose no pending body ends in
five arguments respectively reachable from these five terms, with
the same opened c. Only the simultaneous match is excluded. A
pending body may match any four of the five.

Replace the last L(c) of each recursive call in the displayed
construction by the five arguments in order, and replace d by
five unused binders. The proof only changes at the early endpoint.
It has at least seven arguments on the left spine. T′, c and the
five copied arguments already give seven, even when W W has
reduced to an abstraction. The five final arguments are independent reducts
of the copied arguments. No pending endpoint matches by hypothesis.

No exposed stage can have more than five arguments. From the start
of a block the eight possible numbers are

    5, 4, 4, 5, 4, 3, 2, 1.

Indeed the first three head steps of Θ applied to its functional
give that functional applied to F_c, then the five-binder generator
applied to F_c and G_c with the three stage arguments. Its next
five steps consume one binder apiece and restart the block. The
restricted suffix preserves the spine count. This applies unchanged
to raw payloads. It proves the exclusion even though all the right
arguments of an initial stage have been copied. The other cases
of the proof are unchanged.

More generally place **any** chosen nonempty finite string of open
arguments last, with only c free. Add unused arguments before the
string if necessary so that the string plus padding has length at
least four. For each supplied argument include its own unused
binder. The early endpoint then has at least six arguments. The
same proof works whenever that simultaneous suffix is missing
among pending bodies. The copied terms need not normalize, be
closed, retain c, or even differ from each other. The six-argument
lower bound is what replaces all those tests.

### What this rules out

A method which keeps these record and projection hypotheses and
rules out pending versus exposed stages by a mismatch among the
right arguments of the initial protected stage cannot defeat the
five-argument program. This includes an arbitrary choice of which
right argument to inspect, even one depending on the two histories,
provided a simultaneous match of all five is excluded. The method
would have to allow some pending body with **all five** compatible
arguments and use the operator or another fact for that comparison.
Allowing all five is necessary against this test, not sufficient.

For instance, any rule keeping a computably specified finite suffix
out of pending bodies is susceptible to the padded version. A finite
menu with at least one absent suffix suffices as well. If there is
no omitted suffix at all, every finite string of normal closed terms
must occur literally at the end of some pending endpoint. These
are necessary conditions on the descriptions actually used, not
a claim that optional enlarged descriptions are unique.

This proof does not prohibit protection based on the whole operator
together with its arguments. Nor does it show that all possible
classifiers have records of this form. A program producing all
finite suffixes could evade the missing-suffix premise. Finding an
effective escape without any such premise, or a uniform collapse
that includes the self-only classes, is still open here.

## Twenty-first follow-up outline: use the stage's own head operator

Start the recursive call with the same Θ as the stage and use
exactly three further arguments after its functional. Prove that
one linear use of the recursion variable persists under reductions
of the functional. At a minimal join this should rule out stopping
at its application. Compare the entire remaining head and arity
at each earlier stop, distinguishing the head from the left child
of the final application. Test a match preserving the index and
another preserving both last arguments.

### Additional outline for all three arguments

Use a second Θ to regenerate the functional at a fresh variable.
Keep the first Θ behind one variable h in the recursive call.
Supply h separately after supplying the recursion variable. Check
that the new early stops have the same two heads, with extra
arguments, and prove the initial functional mismatch by applying
both candidates to fresh variables.

## Matching the head operator as well

**Ordinary result.** The obstruction extends to two kinds of
operator tests. One may inspect the exact head and argument count
together with two of the three stage data arguments. Or one may
inspect the head and **all three** data arguments if one allows
extra arguments in the middle at two further stops. In the second
case even the protected input can be fixed once and for all. Three
guesses then work for any two supplied classes.

Here the head of a left-associated application is its leftmost
non-application. This distinction matters. The whole function to
which the last argument is supplied contains much more information.

### Common calculation

Use the [record hypotheses](#precise-hypotheses-on-the-comparison)
through the three descriptions, without their missing-string
assumption. Write the initial stage as

    B_c(M) = Θ Φ_c t₁ (c M) L(c),       L(c) = G_c t₁,
    Θ = D D,     D = λx y.y (x x y),    E = λy.y (D D y).

Here Φ_c = λu.A_c u G_c uses the five-binder generator A_c of
[A047 §2](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier)
with the payloads of this note. For any triple R write [R] for
three separate arguments. The first two stops of Θ U [R] give

    D D U′ [R′]        or        E′ U′ [R′]

after a restricted suffix. A prime allows any reduct independently
in each position. In particular E′ need not be E. Both heads are
actual heads of the initial stage at those stops. Its first form
also has exactly that second D. The next head step gives U (Θ U) [R]
on the literal path.

We will use two size facts. At a smallest conflicting endpoint, an
application of an abstraction using its parameter at most once is
impossible. Contracting it would decrease the node count. The same
holds at any multiplicity when the supplied argument is a variable.

Also, if a fresh r occurs exactly once in **every** reduct of P,
it occurs exactly once in every reduct of B_z(P), with z distinct
and the stage machinery free of r. To check this, track P in the
current input or one item of the tail. Each complete block moves the
old input once and keeps the old tail once. At stops 0 through 6
the input z P and the tail are separate arguments, with no other
copy. At stop 7 the old input has moved into one item under the
last binder and the old tail is still separate. Use induction on
endpoint size as in [A027 §2](../research/approaches/A027.md#2-a-record-of-the-positions).
For a visible input, z cannot contract. Under a pending binder,
recurse on its body with a fresh tail variable. In a tail with the
selected occurrence the front item cannot contract against the
rest, so recurse on the selected child. In all these cases the
other parts stay free of r. This proves the assertion even with
arbitrary reductions inside the head abstraction.

### Exact head and exact argument count

For any closed T choose a row of this table. All binders except r
and z are unused. In the middle row take T to be a literal positive
index tₖ and use its corresponding stage tail.

    row    R_T(c)                 binders of U_T
    1      c,  c T, L(c)          λr z b d.
    2      T,  c,   G_c T         λr a z d.
    3      t₁, c T, c             λr a b z.

    U_T = (binders above) B_z(λc.r [R_T(c)])
    X_T = λc.Θ U_T [R_T(c)].

Assume no pending description can have either of the two first
stop forms above with U = U_T and R = R_T(c), for the choices used.
For row 2 require also that each initial raw argument has a reduct
c V, as in the earlier stage-tail proof. Then every chosen X_T
misses the records. Distinct rows give distinct classes and within
each row inequivalent T give distinct classes.

Indeed six head steps under the binder give B_c(X_T). After the
first two, the application of U_T to Θ U_T still has exactly one
use of r even after the restricted suffix. Apply the size facts
to the variable-headed call under λc. The next three arguments are
either unused or the variable c. Thus at a smallest conflict only
the first two stops or an exposed stage need consideration.

The early forms have five or four arguments. They exclude a tag
by arity and pending descriptions by hypothesis. They exclude
ordinary and raw stages for the following reasons.

* In row 1 the third argument from the right is c. In a stage with
  four or five arguments it is a reduct of a closed index.
* In row 2 the penultimate argument is c. At those stage stops it
  is c applied to an input, or comes from a raw argument that can
  reach c V. Confluence rules out bare c.
* In row 3 the last argument is c. A stage tail cannot reach c.

The same positions distinguish different rows. Within a row, two
early forms meeting give a common reduct of T and the other
parameter from c T or from the index position. At exposed stages
the [smaller comparison](#proof-with-a-string-of-arguments)
applies without change. This proves the claims.

In particular, for the **same** reference stage B_c(N) take T = N
in rows 1 and 3 and T = t₁ in row 2. Each early form matches the
head, count and two final data slots of the reference at the
corresponding stop. For any given reduct of E in the early form,
the stage can make exactly those reductions inside E. A test that
rules out a pending match on just those fields therefore gives
the required exclusion for that row. One row suffices to miss
anchors represented among the records. All three rows suffice for
arbitrary anchors. One can also vary T within a row if its
exclusions are available for three distinct parameters.

### Same head and all three data arguments

Fix **one** closed N, for instance the protected u₁. Put

    R(c)   = t₁, c N, L(c)
    V_T    = λq h p z s n y d.B_z(λb.h (q Θ T b) [R(b)])
    U_T(c) = Θ V_T Θ T c
    X_T    = λc.Θ (U_T(c)) [R(c)].

Here T is any closed term. The binders p,s,n,y,d are unused.
The template has finite syntax. It reads the literal stage and
uses no test of T, of the proposed program or of its output.

**Exact extra hypothesis.** For the T used, a pending body cannot
have any of the following four forms at the opened c. Write U for
U_T(c). Allow independent reducts at each prime as before.

    D D U′                            [R′(c)]
    E′  U′                            [R′(c)]
    D D V_T′ Θ′ T′ c (Θ U)′           [R′(c)]
    E′  V_T′ Θ′ T′ c (Θ U)′           [R′(c)]

It suffices, for example, to exclude a pending match to the
stage head and its last three arguments with total count 5 or 9
for D and 4 or 8 for a reduct of E. In the D cases even the first
argument D can be required. For the two longer forms it is enough
to have a separate bound of seven on pending arities. The exact
hypothesis only concerns these four patterns.

**Conclusion.** Each X_T is fixed and misses every record. On the
parameters covered by the hypothesis,

    X_T =β X_S   if and only if   T =β S.

Every such class is its only preimage under every positive iterate.
Thus if the exclusions hold at three different Church numerals,
the corresponding three-term list works for any two supplied fixed
classes. It does not matter if one of the three equals B.

**Proof of the head calculation.** The first two steps give
U (Θ U) [R(c)]. The next two start the inner Θ and give

    V_T (Θ V_T) Θ T c (Θ U) [R(c)].

The next four substitute for q,h,p,z. In particular the literal
prefix for U alone ends at

    λs n y d.B_c(X_T).

The four remaining steps discard the four supplied arguments.
Thus X_T reduces under its binder to H(X_T), as required.

In the application of V_T to Θ V_T the first parameter q occurs
exactly once even after any restricted suffix. In the recursive
payload the head h is still a variable and q is the variable head
of its sole occurrence q Θ T b. Apply the common calculation.
After substitution for q, the same argument works for h, since
the recursive payload still has head h under λb and its arguments
are free of h. The next two steps discard T and substitute c for
z. All subsequent data binders are unused. The size facts therefore
exclude every stop from the application of V_T up to exposure.
This is why h is supplied separately. Writing Θ directly in place
of the head h would allow a contraction duplicating q Θ T b before
substitution for q.

**Proof of separation.** Minimize a common endpoint of a failed
comparison against a record or between two inequivalent parameters.
At an early stop the preceding calculation leaves just the four
displayed forms. They exclude pending bodies by hypothesis and
tags by arity. The last two have too many arguments for any stage.

The first two cannot meet a stage either. The five-argument stage
rows are 0 and 3. At row 3 the head A_c has five initial binders,
whereas D has just two followed by a variable-headed body. The
four-argument rows are 1, 2 and 4. At rows 2 and 4 the head can
reach at least four initial binders, by exposing A_c u G_c under
λu at row 2, or directly at row 4. No reduct of E can do that.
Confluence excludes those rows. This leaves rows 0 and 1, where
a match would require

    U_T(c) =β Φ_c.

Apply both sides to four fresh variables f,x,y,w. The left reduces
to B_c(X_T), which cannot reach a variable head by the stage
calculation. On the right Φ_c f x y w reduces to an application
headed by f, by the literal five-binder formula. Confluence gives
a contradiction. This comparison does not inspect the raw input.

Two early forms with the same endpoint must be in the same row
by arity. In a longer row the arguments before c immediately
give T =β S. In a shorter row look at the common subterm reached
from U_T(c) and U_S(c). Factor these two paths in turn. Before
their first abstraction the only possible stops at this minimal
endpoint are

    D D V_T′ Θ′ T′ c       or       E′ V_T′ Θ′ T′ c

and the corresponding forms for S. Indeed the size argument for
q,h,p,z applies also at this proper subterm. An application cannot
match an abstraction, and in two applications the arguments before
c again give T =β S. If both reached abstractions, strip the four
unused binders. This gives a common reduct of B_c(X_T) and B_c(X_S)
strictly inside the chosen endpoint.

Now all remaining comparisons are between exposed stages, either
here or at the original body. Use the ordered path as in the
[missing-string proof](#proof-with-a-string-of-arguments). A link
gives a smaller comparison with a literal end. Without a link we
obtain a smaller comparison with the opposite record or with X_S,
using raw projection when necessary. An exposed body cannot meet
a tag or pending description by the common hypotheses. This
contradicts minimality in every case. Congruence in T gives the
reverse implication. The same no-link argument for C X_T and C Z
forces Z =β X_T, proving the preimage claim by iteration.

### Scope of the operator test

The earlier single-classifier repairs satisfy the four exclusions
by the final argument alone. Their pending arguments reach a
variable head, while L(c) never does. The new calculation also
covers methods allowing that tail in pending descriptions, if
they exclude the four simultaneous matches. All guesses are fixed
independently of which list links the selector requests. This
includes the case of a simulated program that never halts.

There is a precise gap. A method may admit the first two patterns
and separate them from stages by inspecting Φ_c itself. In fact
the proof just showed how to distinguish U_T(c) from Φ_c. It may
also admit the longer patterns and count their arguments. The
first construction keeps exact counts but changes one data slot.
The second keeps all the data but requires two additional checks.
Neither excludes a method inspecting the entire function and all
arguments together. No uniform collapse of arbitrary full-syntax
guesses, or selector for arbitrary F, follows here.

## Twenty-second follow-up outline: inspect the function before the tail

Test a whole function with an unused last argument against the
whole function at any exposed stage stop. Apply both to a fresh
variable. Check whether the stage preserves that variable in
every reduct. Use an open equation with a constructor that
exposes a literal stage on consuming the last argument. Check the
old and new counterexamples and the obstruction to arbitrary guesses.

## A whole-function repair for arbitrary last arguments

**Ordinary theorem.** Return to the
[one-classifier version](#one-classifier-with-no-additional-layer)
with literal ends λc.i t c. Modify its proof row. The new version
absorbs a family with **no restriction at all on the last
argument** and no bound on the computation of the preceding
function. In particular it absorbs all the new four-pattern
guesses above and the earlier guesses copying a stage suffix,
for all closed parameters at once. The supplied A and B stay
distinct. This also shows why matching just the head and the
final arguments cannot settle the problem.

### Test and realization

Write h for a free variable. Use any finite nonempty cyclic list
of pairs of terms Oⱼ,Rⱼ open only in h. Require finite proofs at
a fresh variable c, with subscripts taken cyclically, of

    Oⱼ c =β h c Oⱼ₊₁ Rⱼ₊₁.

Use * for the substitution

    h := λz p q d.B_z(λb.p b (q b)).

The binder d is unused. For each position take the literal choice

    Xⱼ = λc.Oⱼ* c (Rⱼ* c).

Then Xⱼ =β H(Xⱼ₊₁). This holds even when Rⱼ* c diverges. In
particular a cycle of length m gives Cᵐ Xⱼ =β Xⱼ.

Split the proof requests by parity, retaining the earlier option.
In the new option enumerate finite lists, conversion scripts and
a marked position. Use the existing fallback on invalid data.
Use the [pair-test decoder](#construction-and-test) for the two
open terms with the new substitution for h. Keep λc, the two
applications to c and their outer application literal. The actual
open expressions before substitution may be β-equivalent versions
of Oⱼ,Rⱼ. This preserves the displayed open equations by congruence.
Use the actual recursive i in the displayed substitution, restored
as in the original proof row. The construction does not ask the
machine to verify an equation about its own final output. It checks
finite open proofs. Enumeration includes terms containing any
closed program text, even the eventual classifier. All finite
simulations of the proposed guesser use the changed texts.

For a requested Xⱼ the zero link gives C² Xⱼ =β A. Since A is
fixed, iteration to 2m yields Xⱼ =β A. Thus the list equations
give the collapse. We still have to show they preserve B.

### Separation using a fresh variable

Include all literal Xⱼ and their H images at color zero, allowing
all β-equivalent versions of the two **open components**. Use the
usual smallest conflict of different colors. Nonzero records are
the protected tags, stages on tags and literal ends at nonzero
requests. All previous comparisons carry over once the new
choices have been checked against these records.

By confluence and head factorization the open term Oⱼ c weak head
reduces to h Z P Q with Z →* c, P =β Oⱼ₊₁ and Q =β Rⱼ₊₁.
Indeed compare that head form with h c Oⱼ₊₁ Rⱼ₊₁. Confluence
gives the three comparisons separately. The first argument need
not literally be c. The other two may also contain c. Allow auxiliary free
names in the records and require the equations at a fresh binder,
as in the [raw input proof](#the-selected-argument). In particular
P and Q, even with the old c free, still satisfy the next equation
at a fresh b by congruence. The open head steps survive substitution
for h. They then expose the literal abstraction

    λd.B_{Z*}(λb.P* b (Q* b)).

Here the subscript means capture-free insertion in the free stage
variable, and Z* →* c. The next contraction gives a stage on an
allowed zero record.
Rebuilding the recursive input from two components is important.
A single arbitrary term merely convertible to Xⱼ₊₁ would have no
such guarantee at a given endpoint.

For this exposure allow stages with Z* in place of c throughout.
The color comparison projects at the same endpoint. Indeed any
term Y reducing to c has no abstraction reduct, by confluence.
Thus Y M reduces only to Y′ M′ with Y′ →* c and M →* M′.
The eight stage steps and six tail steps do not evaluate Y.
They create payloads Y M with the same literal ends M as before,
which are independent of the stage variable. In the ordered
comparison keep the whole payload at each position, as in the
[raw argument calculation](#the-selected-argument). At each leaf,
project the right child of the joined applications. This gives
the smaller join of the two inputs or literal ends without first
reducing Y to c. The tail and pending-binder cases are unchanged
since they inspect only stage and item applications. In particular
a stage still cannot meet a pending end with last argument c.
This proves the needed comparison even when the new input itself
mentions c. Use fresh names at subsequent binder openings.

Until this last contraction the opened body has form J W, where
J is a reduct of Oⱼ* c. For a fresh variable v, J v is convertible
to a term free of v by the unused binder d. Compare this with the
other side at the **same last application**.

* At a tag the function is c, so c v retains v.
* At any exposed stage the function K before its final argument
  satisfies that **every** reduct of K v contains v. Indeed the
  final stop follows full blocks and is one of rows 0 through 7.
  Replace the last tail at that stop by v. Its operator reduces
  to K independently by the restricted suffix. The stop so
  modified is reached from the current stage with tail v by
  taking that same partial block. Every reduct of this stage
  keeps v once. Each complete block stores the old tail once.
  At every partial stop the tail stays a separate last argument.
  In a nonempty stored tail the front item cannot contract
  against the rest, so v survives all internal reductions too.
* At an unexposed nonzero end the body is K c with i t →* K.
  Here i t reaches either a tag abstraction or a stage abstraction
  on a tag. Applying that abstraction to v gives a term retaining
  v in every reduct. For the stage, the current input starts as
  v applied to the tag. The stage and item calculation above
  preserves this input under its variable head, even when it
  moves into the tail. Additional occurrences of v do not hurt.

In each case equality of the two functions would contradict
confluence after application to v. The argument makes no comparison
of W with the other last argument. If the new point already exposed
a stage, use the original color descent. Its recursive input has
the prescribed zero description, including in the enlarged context.
This completes separation. The bounded simulation still emits no
indices on divergence and only finitely many on a finite list.
Consequently the tagged anchors stay distinct and infinitely many
classes survive in both cases.

### Checks on the escaping families

For the suffix construction with any fixed k ≥ 1 write

    W_h = λr t z d₁ … dₖ₋₁.
            h z (λb.r r t b P₁(b) … Pₖ₋₁(b)) (λb.Pₖ(b))
    O = λc.W_h W_h T c P₁(c) … Pₖ₋₁(c)
    R = λc.Pₖ(c).

Then O c reduces to h c O R up to bound names. Specialization
restores the missing last binder and the exact old W up to β.
This includes the single stage tail, the copied five arguments
and any padding. It does not require being able to recognize the
components as stage syntax.

For the four-pattern point write

    V = λq j p z s n y.
          h z (λb.j (q Θ T b) t₁ (b N)) (λb.L(b))
    O = λc.Θ (Θ V Θ T c) t₁ (c N)
    R = λc.L(c).

Again O c reduces to h c O R. Two outer Θ steps, the expansion
of Θ V, and substitution for q,j,p,z,s,n,y give that expression.
Specialization restores V_T up to β. Thus the new method absorbs
even the entire parameter family with a fixed protected input.
All occurrences of L can use the actual stage text as a constant
template in the open proof. Neither example uses η.

For the exact-count table the same test covers rows 1 and 2.
Write a(c),b(c),d(c) for their data. With the first three binders
of U_T unchanged, replace its final binder and body by

    h z (λc.r a(c) b(c)) (λc.d(c)).

Call the resulting term U. Use O = λc.Θ U a(c) b(c) and
R = λc.d(c). The open equation follows by the same substitutions.
Row 3 uses its last argument, so this calculation does not cover
it. It can be added separately to the same proof requests by
decoding closed T in its literal template and using the row 3
size calculation. At its two early stops the function before the
last c ends in c T′ and is open in c, whereas the pending i t
is closed. Stage and tag exclusions were proved above. The
remaining comparisons and the zero link are unchanged.

**Limit.** This repair starts from the specified single-argument
ends. It does not assert compatibility with every intervening
variant. In particular the test requires an open proof producing
the next two components under h. A proof that one closed guess
is fixed after specializing h does not supply this. The next
question is whether one can treat guesses whose final argument
is used essentially, without assuming a particular head shape.
The unrestricted finite-list question and Q001 remain open.

## Twenty-third follow-up outline: let the last argument affect the input

Pass the last argument to both components of the next call. At a
fresh variable compare the end of the stage tail with the tail of
the exposed test. Check separately that the opened stage variable
cannot disappear when compared with the selector function. Require
the component equations only at the actual last argument.

## Passing the last argument to the next call

**Stronger ordinary theorem.** The whole-function repair works
even when the last argument contributes essentially to the next
input. Keep Xⱼ = λc.Oⱼ* c (Rⱼ* c). Replace the test and the
substitution together. At each position supply Pⱼ,Qⱼ, possibly
open in h and c, and check finite open proofs of

    Oⱼ c =β h c Pⱼ Qⱼ
    Pⱼ (Rⱼ c) =β Oⱼ₊₁
    Qⱼ (Rⱼ c) =β Rⱼ₊₁.

Use

    h := λz p q d.B_z(λb.p d b (q d b)).

Here Oⱼ,Rⱼ remain open only in h. The old test embeds by replacing
each old h by λz p q.h z (λd.p) (λd.q) with new h and fresh d.
Specialization reduces the replacement to the old constructor.
The proof row needs the same two decoded terms at its marked
position. The other two are witnesses in the checked scripts.
This one replacement covers the earlier suffix and four-pattern
examples, with the direct row 3 option still available.

The exact prefix now exposes h Z P Q with Z →* c and P,Q
convertible to the witnesses, then the specialized abstraction
taking d. Its next step gives

    B_{Z*}(λb.P* (Rⱼ* c) b (Q* (Rⱼ* c) b)).

The exposure check for Z* above applies unchanged.

The second and third checks make the two components admissible
at the next position, even with the previous c free. Thus
Xⱼ =β H(Xⱼ₊₁) and the positive link argument still holds. At every
earlier stop the function J before the last argument satisfies,
for fresh v, now using Z* →* c in a conversion,

    J v =β B_c(λb.P* v b (Q* v b)).

This stage can depend on v. Two simple facts replace the
unused-binder argument.

1. Every reduct of the displayed stage contains c. Follow its
   current tagged input c M through complete blocks and into
   items, exactly as in the preceding proof. Thus it cannot
   agree with K v for a pending nonzero end, where K descends
   from the closed i t and c is fresh. It cannot meet the
   variable-headed c v of a tag either.
2. At an exposed stage stop on the other side, K v descends
   from a stage whose last tail is v, as proved above. In every
   reduct, following right children of applications eventually
   reaches the variable v. Each complete block prepends an item,
   the restricted suffix preserves the last application and
   no such item can contract against its remaining tail.
   On the J side this same walk must instead enter a reduct
   of G_c t₁ after finitely many items. That entire subterm is
   free of v. Even occurrences of v inside the new input are in
   left children of these tail applications once stored. The
   two stages therefore have no common reduct.

Confluence proves the required incompatibilities for the functions
before their last arguments. The original comparison after exposure
and the simulation and color proofs all apply. In particular no
part of this test assumes the simulated answer omits B.

### A case in which the variable survives

For any closed T take a cycle of length one with

    W_h = λr z.h z (λd b.r r b) (λd b.d)
    O = λc.W_h W_h c,       R = λc.T.

The first equation gives P = λd b.W_h W_h b and Q = λd b.d.
At R c the remaining two equations follow by contraction.
After specialization the point is convertible to

    W = λr z d.B_z(λb.r r b d),       X(T) = λc.W W c T.

The preceding function W W c really uses its last argument.
For fresh v every reduct of W W c v contains v. Otherwise take
a smallest endpoint missing v, allowing any fresh c. Before
consuming v it is visible. After that step the stage is
B_c(λb.W W b v). The stage projection tracking this input
through items gives a proper subterm reached from λb.W W b v.
Opening it gives a smaller endpoint missing v, a contradiction.
Thus the constant-function criterion alone cannot justify this
comparison for this literal call.

**Remaining gap.** The test still needs an open proof for the
function before the final argument. In particular applying that
function to a fresh variable must give a stage with the usual
tail and the opened c. A closed fixed-point proof concerns only
the actual application. It does not justify this condition.
Neither the extended repair nor the head-matching obstructions
settle #88 in full.

## Twenty-fourth follow-up outline: keep the actual tail dependence

Supply the last argument as the tail itself. Check the pending
last binder by preservation of one occurrence. Compare the whole
function with the stage function by β using its last binder.
Check the extended repair on this example and isolate the exact
operator comparison defeated.

## Matching the entire function up to beta

**Main obstruction.** For the one-classifier record method it
suffices to exclude pending descriptions with **both** of the
following properties at the same last application J W.

* For some closed M, J =β F_c t₁ (c M).
* L(c) →* W.

The first comparison is of the **whole function** before the last
argument, not just the head or the result of applying it to some
test data. The reference input ranges over all closed terms.
The assumption does not follow merely from incompatibility with
a protected tag or from syntactic disjointness at stage endpoints.

Use the [three record descriptions](#precise-hypotheses-on-the-comparison)
and the earlier condition that initial raw arguments can reach
c applied to one argument. Under the stated exclusion the following
single program produces an injective family of fixed classes
missing every record, each with only itself as preimage.

    V = λr t z.F_z t₁ (z (λb.r r t b L(b)))
    Y(T) = λc.V V T c L(c).

Here T is any closed term. There is no need for a binder consuming
the tail. Three head steps give the literal reduction

    V V T c →* F_c t₁ (c Y(T)).

The untouched final argument is already L(c). This proves fixedness
and matches the function directly, without η.

**Proof of separation.** Minimize the same two kinds of conflicts
as in the [stage-tail proof](#exact-family-and-the-three-point-program).
The stop before supplying c after t is impossible by the
size-decreasing variable substitution. After supplying c the
stage is exposed. Every earlier endpoint has the form

    P T′ c W,        V V →* P,   T →* T′,   L(c) →* W.

It cannot meet a pending body. Indeed its whole function P T′ c
is a reduct of V V T c and hence convertible to the displayed
stage function with M = Y(T). This is exactly where allowing
arbitrary closed reference inputs matters. Tags are excluded by
arity. At stage rows 0 through 6 the penultimate argument cannot
be bare c, including in the raw case by confluence. Row 7 has
only one argument. Two early forms meeting give a common reduct
of their parameters. The exposed case gives the same smaller
comparison by the ordered path. This proves separation and
injectivity, with the converse by congruence. A comparison with
C Z cannot use any link from Y(T), proving the preimage claim
as before.

### Counterexample to the whole-function repair

The [dependent repair](#passing-the-last-argument-to-the-next-call)
satisfies the exclusion. At a pending call of its new test,
J v for a fresh v is convertible to a stage with the usual
tail G_c t₁. But F_c t₁ (c M) v is a stage with tail v.
The right-child calculation just proved separates them for
**every** closed M. At a pending literal end or a pending direct
row 3 call the last argument is c, which L(c) cannot reach.
The retained original directed proof choices have no additional
pending abstraction cases. Thus the repaired operator still
has the three witnesses Y(0), Y(1), Y(2), using Church numerals.
This also works on the earlier single-classifier variants whose
pending last arguments all reach variable heads.

For the tagged anchors even the list B,Y(0) works, since the
anchors have records. For arbitrary supplied anchors at least
one of the three witnesses differs from both, including when
another equals B. The proof is independent of the response of
the simulated program. In particular the nonhalting case cannot
remove these witnesses.

**Boundary.** To defeat this test within these hypotheses, a
method must admit a pending match to the stage tail and a whole
function convertible to a stage function. It could still distinguish
their actual reductions, or restrict which input M is protected.
In particular the proof gives no match to a preassigned M such
as u₁. This is a conditional obstruction for the record method.
It leaves the unrestricted #88 problem and Q001 open.

## Twenty-fifth follow-up outline: fix the input before choosing the guesses

Open one complete head block of the protected solution. Its current
input is now the first literal end. Put all recursion inside the
stored item. Use a bare variable at the end of the delayed item,
checking alignment against both a stored item and the generator.
Then repeat at a prescribed finite number of nested items and
state exactly which observed stage inputs agree with the protected
solution. Check the method against the whole-function repair.

## Fixing the visible inputs in advance

**Ordinary result.** All three guesses can use the **same**
stage function at the **same** input, chosen before the parameters.
It is an actual function at an exposed stop of B. More strongly,
fix any positive depth m. At a possible early collision the whole
body agrees with a reduct of B outside one stored item at depth m.
The same statement holds with A, or H(N) for any closed N. This
defeats comparison rules that require a difference outside that
item. It does not defeat a rule that inspects the item itself.

### One block

Suppress the common fresh c. At level i write

    Kᵢ(M) = F_c tᵢ (c M),     Gᵢ = G_c tᵢ,     Jᵢ(M) = Kᵢ(M) Gᵢ.

Let Pᵢ be the first literal end at level i, the input inserted
by one complete stage block. Define a one-hole expression

    Dᵢ[Q] = Kᵢ(Pᵢ) (Q Gᵢ).

The [block calculation](../research/approaches/A027.md#2-a-record-of-the-positions)
gives Jᵢ(M) →* Dᵢ[Jᵢ₊₁(M)]. In particular the two protected
bodies become

    K₁(P₁) (J₂(u₀) G₁)       and       K₁(P₁) (J₂(u₁) G₁).

The difference is in the stored item. Our guess will have body

    K₁(P₁) ((V V T c) G₁).

Even the argument G₁ after the item is unchanged. In contrast,
requiring both K₁(u₁) up to β and G₁ up to β at the original
application would simply give B by congruence.

### Any prescribed depth

Write Dᵢ…Dₘ[Q] for nested insertion, outermost i. A superscript
indicates the free stage variable. Use fresh names throughout.

    V = λr t z.Jₘ₊₁ᶻ(λb.D₁ᵇ…Dₘᵇ[r r t b])
    X(T) = λc.D₁ᶜ…Dₘᶜ[V V T c].

These terms are finite. Take T closed. Three steps in the stored
item give V V T c →* Jₘ₊₁ᶜ(X(T)). On the other side H(X(T))
reaches this same abstraction by one full block at each of m
levels. This is a join proving fixedness. We do not need a
directed reduction from X(T) to H(X(T)).

Use the [record and projection hypotheses](#precise-hypotheses-on-the-comparison)
through the three descriptions. No extra assumption on raw
arguments is needed. Here is a sufficient exclusion at depth m.
Take a fresh variable x and allow

    D₁ᶜ…Dₘᶜ[x] →* E[x].

Exclude pending descriptions of the form E[Q], with capture-free
insertion. It suffices to exclude these for Q = R T′ c where
V V →* R and T →* T′ for the chosen parameters. Equivalently for
this test one may keep all the same surrounding reductions in a
protected body and compare outside the indicated position. In
fact H(u₁) reaches λc.E[Jₘ₊₁ᶜ(u₁)] by substitution. The same E
works for every reference input.

Under this exclusion the X(T) miss all records and inequivalent
parameters give inequivalent fixed classes. Each is its only
preimage under every positive iterate. In particular a single
known depth with this exclusion for three distinct Church numerals
suffices for a list of three. If among finitely many proposed
depths one works, concatenate the lists. There is no need to
decide which one works.

### Why the stored comparison is forced

First, V V T c cannot reduce to an abstraction. Factor the path
into a weak head prefix and restricted suffix. Until c is consumed
it is an application ending in c. Afterwards it is a stage,
which stays an application. At a smallest conflicting endpoint
the stop just before consuming c is impossible by the strictly
size-decreasing variable substitution. Thus the remaining early
forms of the item are R T′ c as above. None is a stage endpoint
at any level. A stage ends in a tail, which cannot reduce to c.

Here are the details of following the position. At one level
Dᵢ[Q] begins with the stored item Q applied to Gᵢ as its tail.
Assume Q has no abstraction reduct. After j complete blocks the
tail consists of j further items Jᵢ₊₁(Pᵢ) prepended to Q Gᵢ.
At every partial stop, including the last pending binder, this
tail is the separate final argument. In the restricted suffix all
these item applications project to their two children, since no
item can reach an abstraction. In particular Q has a single
descendant Q′ at this position. The very same prefix and restricted
suffix work with x replacing Q, omitting only reductions within Q.
The outer stage also has no abstraction reduct. Induction through
the m levels therefore gives exactly E[Q′] at an endpoint, with
one occurrence of the hole. This argument does not rely on a
unique parse of arbitrary syntax.

Compare now with another such expression of the same depth, or
with an ordinary or raw stage. The opposite last argument is also
a tail. At each successive item on our side, the opposite side
either has a stored item or is at a generator. In the latter case
use the six-step split. A generator stop before the split has an
operator still capable of reaching an abstraction, impossible at
the same application as our item. Otherwise it supplies an
ordinary stage item and the remaining generator. Hence when our
selected Q′ is reached, the opposite child comes from either its
own selected item or an ordinary stage item. A raw stage can
also supply a stored item with its raw argument. This still has
the same tail calculation. Extra initial items on either side
cause no problem. If the two selected items lie at different
positions, ours meets a stage item. At the next level compare
these actual item endpoints, using the same argument again.
Once the opposite side is ordinary or raw it cannot introduce
a selected delayed item along this path. Thus an early innermost
item can meet only another early innermost item at the same
positions throughout. Comparing the arguments before c then
gives a common reduct of the parameters.

### Descent and operator comparison

Minimize the size of a common reduct against any record or between
inequivalent parameters, as in the [original descent](#proof-with-a-string-of-arguments).
A tag is impossible by the outer stage shape. If the selected
item is early, the pending case is excluded by hypothesis and
the preceding alignment rules out all other conflicts. If it has
exposed its stage, the endpoint is a reduct of H(X(T)), by the
same surrounding reductions with Jₘ₊₁(X(T)) inserted. This also
excludes pending bodies by the common record assumption. Two
exposed sides give the smaller conflict by the ordered path,
including the raw projection when needed. This proves the
assertions, with congruence for equivalent parameters and the
usual no-link argument for preimages.

There is a particularly simple sufficient condition for **every**
depth. At the last application of a pending body exclude functions
convertible to K₁(P₁). No restriction on the last argument is
needed. Indeed after any number of outer blocks the current input
is still P₁. At any partial stop the function before the tail
descends from K₁(P₁) independently of that tail. This proves the
claim even when all other input classes are allowed. The
[dependent repair](#passing-the-last-argument-to-the-next-call)
excludes that function for its new test by applying to a fresh
tail variable. For its other pending bodies the last argument
is c, impossible for our nonempty tail. Thus the more precise
joint exclusion above holds for that repair as well.

### A bound computed from the whole input

Suppose that for each actual triple a computable procedure returns
a bound d, and no pending body can agree with an exposed protected
body at all syntax tree positions down to depth d. Count one edge
for each move to a child of an application or binder. Compare
bound variables by their binder positions. The two bodies may be
arbitrarily large reducts. The bound is on the inspected positions,
not on how many reductions produced them.

Take m = d+1. At each of the m levels the selected position lies
within the final argument and then within the operator of an item
application. These two edges per level survive even at the last
partial stop. So the hole of E has depth at least 2m. Substituting
either item gives identical labels through depth d. The pending
exclusion follows. The program can read all m levels from literal
classifier syntax by repeating the finite block formulas. No
selector computation needs to finish to generate the indices or
literal ends. This works as well when the bound depends on the
full syntax of a self-referential classifier, provided the bound
procedure terminates on that promised triple. Existence of some
finite bound per triple without an effective choice would not
supply this uniform program.

**Boundary.** This is one fixed visible input P₁, followed by
fixed visible P₂ through Pₘ at the chosen nested stops. These
are determined by the constructed classifier. They need not be
the original protected tag. A method may admit the matched
surrounding expression and follow the stored item until it finds
the delayed call. No uniform bound on such inspection has been
proved. The unrestricted #88 question and Q001 remain open.
