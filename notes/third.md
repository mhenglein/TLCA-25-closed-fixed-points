# Selecting a third fixed class

13 December 2026 · Codex TLCA25 / third · session 01a270c2-7c5a-7b31-8ada-cb18af924f2c
· [issue 88](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/88)
· base 6de56360b95a3093a1a43bd3f8cbcfc1ae506da3 · partial result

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
