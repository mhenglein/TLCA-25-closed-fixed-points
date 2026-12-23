# Retracting functions of a state

23 December 2026. [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).
Base fcfe111. Work with closed untyped terms up to beta alone.
An equality with a free variable is required before all substitutions.

## Question and first tests

The target is a monoid under composition of abstractions, on
the image of a closed retraction, with a finite number of idempotents
greater than one. Such a monoid gives all positive finite counts.
The [new equations](composition-links.md) allow infinitely many
relations between compositions without listing their contexts.
Can they implement such a monoid? A positive answer needs both
separation and a proof that no other element in the image is
idempotent.

First test the obvious retraction by inserting a program between two
copies of U, then the return rule for a tagged letter. The respective
risks are infinitely many constant idempotents and two independent
readings at every input. For the latter test use the actual equation
of the instruction with a free last argument. Then test a retraction
depending on the current state via a second copy of the construction.
This avoids printing the return separately at each program. Check
the unit, absorption and closure under genuine composition, with
malformed and constant programs among the inputs. If these laws
cannot hold together, isolate the failed law and distinguish
the proposed example from the general question.

## A sharper question

Even without closure under composition, try the closed program
G t = R(t ∘ t), where R t a = P(a,t(A a)) uses an update A of
the state. Can it have finitely many fixed classes above one if
P(a,u) retains the input u at the end of applications? The applications
on the recursive path have arbitrary operands depending on t.
To distinguish solutions, write the fixed equation at each state and
put the parameter *after* the state in the recursive call. In
particular, no claim of separation just from the classes given by
ordinary fixed-point combinators would suffice.

Test a moving state on which a call occurs twice with one argument
inside the other. The first possible failure is substitution of a
call that can itself deliver an abstraction. Next allow the outer
program to return the call itself, with no strict decrease in term
size. Test these cases before extending the method to multiple calls.

## Results

* The projected square G has infinitely many fixed classes whenever
  every reduct of P(s,x), for a fresh x and any closed state s,
  ends in x on the right path. This includes the return to x
  itself, arbitrary duplication of x, arbitrary state updates and
  nesting of a call inside another. There is a closed injection.
  Neither an open retraction law nor a monoid is needed.
* There really is a closed R of this form with a two-sided identity
  on its image, with R (R t) = R t openly, and with **no** constant
  functions in the image. For its projected square G **every**
  ordinary fixed-point choice gives the identity, even with the two
  weaker periodicity tests of [Composition links](composition-links.md).
  All tags passed before the state in the family below do the same.
  The injection passes its tag **after** the state. Every function in
  that injection has its composition square **outside** the image.
  So the projected square and genuine idempotence can differ even
  with these other laws.
* Two more direct ways of making the image a monoid fail. A return
  printed on a pair of instructions at each program forces a trivial
  image. A return retaining a terminal input in products admits
  infinitely many idempotents if the image is closed under composition.

These are results on the draft. The
[problem](../../research/problem.md) stays open.

## 1. Two preliminary obstructions

For closed functions use s ∘ t = λa.s (t a) with a fresh. Work
with abstractions up to beta so that application at a free input
and abstraction recover the whole element.

A monoid on a closed retract with finitely many idempotents above
one would give all positive finite counts, by
[Finite joins §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count).
For clarity, solve u(s) = u(s) s u(s) by a closed program using
the retraction. The idempotents s u(s) and u(s) s are constant in
s by finite range. For any b, take y = b y to see the first
constant absorbs multiplication by b on the left. Dually the
second absorbs on the right. Their product in the other order
shows they coincide, giving a zero. Under the order h ≤ k on
idempotents given by h k = k h = h, take a minimal nonzero one e.
The image multiplied by e on the left and right is again a
retract, with just idempotents zero and e. On this smaller monoid
the solutions to x = x a x are zero and any inverse of a, since
a nonzero solution gives two nonzero idempotents x a and a x.
Use the [tuple argument](../../research/claims/C027.md) at the
successive parameters e and then the preceding solution.

The whole image of t ↦ U ∘ t ∘ U in the preceding note already
has infinitely many constant idempotents. For a smaller image,
try R(t) = C ∘ T(t) ∘ C for a unary coding T of a program as a
letter. Suppose the [instructions](composition-links.md#2-a-programmable-equation-for-unary-compositions)
at some i include

    Pᵢ = T(R(s)),                Qᵢ = T(s).

Use ordinary composition here. Then

    H(x,y) = C ∘ T(R(x)) ∘ Cᵢ₊₁ ∘ T(y) ∘ C

has H(x,s) = R(R(x)) and H(s,y) = R(y) by (1) there. If there
is a retraction and such a pair for each s, these are two readings
of R at every pin. [Tree presentation §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/tree-presentation.md#1-two-readings-at-one-argument)
forces R to have one periodic class. To recall why, for different
fixed points a,b one would have for each s a program H with
H(a,s) = a and H(s,b) = b. The two adjacent tests rule this out.
Thus the whole image is a singleton. Extra instructions do not
help. The same applies with U = C² around the letter instead, by
adding one C at each end of H. This argument concerns a **direct**
pair at every pin.

## 2. A moving state and a final parameter

For a term v, let end(v) follow the right child at applications,
stopping at a variable or a binder. Do not enter the binder.
Take a closed state update A, and expressions P(s,x) uniform in
s,x, such that

    for every closed s and fresh x, every reduct of P(s,x) ends in x.   (1)

The last position can move, and other copies of x are allowed.
For any closed program H suppose F acts on all closed t by

    F t = λa.P(a,t(H t a)).                                              (2)

Use H t a = t (A a) for the projected square. Other choices allow
arbitrary computation on t and a, including under binders. Only the
use displayed separately in (2) has to be in the given position.

**Theorem.** There is a closed injection of the closed beta
quotient into the fixed classes of F. Take a closed lambda tag z,
write

    J = λr a z.P(a,r r (H (λb.r r b z) a) z),
    d(a,z) = J J a z,             Y(z) = λa.d(a,z).

All templates use fresh names. A head unfolding at the operand z
gives P(a,d(H (Y(z)) a,z)). Thus Y(z) is fixed. It is important
that the selected use is already written as d of the new state,
rather than as the application of Y(z) to that state. This removes
an intermediate stop ending in the new state.

More generally take any collection of closed calls dᵢ. Before the
body, require a nonempty finite weak head path all of whose stops
except the last have final operand z. The last term must be a
template p with its free variables filled by calls from the
collection. Require that every reduct of p ends in one of these
variables. Allow different templates at different states and no
bound on the number of states. This includes the single-variable
case here by indexing by all closed a. The state H (Y(z)) a need
not have any normal form. One may treat the whole of it as part
of the next closed call. The same reasoning permits infinite
preliminary paths on which the final operand is always z.

**No call has an abstraction reduct.** Before the body a head step
is available. A template with the indicated property has no
abstraction reduct. Follow its open head steps under the filling
as long as they continue. If they stop, the head must be a free
variable, possibly applied to arguments. The filling starts another
call at the head with those arguments still pending. There is
progress since every call takes at least one preliminary step.
Hence a head step is always available on the actual path. Exact
[weak head factorization](../../formal/FrontierResearch/WeakHead.lean#L284)
excludes any abstraction reduct.

**Reading any endpoint.** Factor a reduction from the call to that
endpoint. During the head prefix we can be

1. before the body, with final operand z,
2. at a filled template still satisfying the open condition, or
3. inside the operator of an application whose operand is such a
   filled template, with the operator unable to produce a binder.

For the third possibility, when the open head is a variable with
arguments, the closed call applied to all arguments except the
last cannot produce a binder. The last argument itself satisfies
the open condition, since reducing it alone is allowed. Further
head steps stay in case 3. An open head variable with no arguments
starts case 1 again. A template consisting of just a variable can
always be treated that way. These alternatives concern any finite
prefix, including one with many immediate returns to calls.

In case 1 the internal reductions leave a reduct of z last.
Otherwise the internal reductions keep an application whose right
child is a reduct of a filled template. Project that latter
reduction to the open template, keeping each inserted call marked.
The marks cannot supply a binder, by the preceding argument.
Copies have independent reductions. Therefore the end of the right
child is the end of some reduct of a call found on its right path.
This reduct is strictly smaller in right path length than the
whole endpoint. Induction proves that **every** endpoint ends in
the end of a reduct of z. The strict decrease uses an application
that is still present. No decrease at a return step was assumed.

Since z starts with a binder, the observed end is itself a reduct
of z. Equality of any calls with two such tags implies equality
of the tags by joining. Apply Y to any closed initial state to
obtain separation. Taking the tag λv.t with v fresh gives the
claimed injection for arbitrary t.

This is related to [Tracing an argument §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/returned-arguments.md#2-the-last-argument-may-be-consumed).
Here the state can depend on the solution, and a return can go
straight to another state without a smaller suffix. The program
giving a fixed class is changed to retain the label during that
move.

## 3. A consequence for retractions

Let R(t) = λa.P(a,t(A a)) on closed t. Assume (1). If R is
a retraction and its image is closed under composition, the
idempotents in that image are exactly the fixed classes of

    G t = R(t ∘ t).

Indeed a fixed t is in the image. Its square is in the image, so
R leaves that square unchanged. The reverse implication follows
from the same retraction law. By §2 these idempotents contain a
closed injection of the full quotient. There is also a short test
when all P(s,u) retain a reduct of u on the right path, even for
u starting with a binder. For s = R(λa.z), take u(s) from §1.
At any closed state the idempotent s ∘ u(s) then ends in a reduct
of z, for every lambda tag z. This latter test uses closure.
Section 2 does not.

## 4. A state-dependent example

We now meet (1) with a genuine retraction R depending on the state.
It has an identity for composition and a projected square for which
the order of the arguments matters.

Use two instances of C in [Composition links](composition-links.md).
Again all left letters Pᵢ of the instructions are I and are omitted
in the spelling. Denote the two leading operations by C and C[w],
where w is an additional parameter, and set

    U = λu.C (C u),          K[w] = λv.C[w] (C[w] v)
    P(a,v) = U (K[U a] v)
    R = λt a.P(a,t (U a)),          G = λt a.P(a,t (t (U a)))
    D = λr t a.P(a,r r t (r r t (U a))),         V(t) = D D t.

Each template uses distinct fresh binders. Let E enumerate all
closed terms and A enumerate the eligible Y of Composition links,
i.e. Y m is periodic under m at both m = Ω and m = Ω Ω. Use the
four rows in order, repeated with m the quotient of the index by
four. In the first column define B(T) = λw.K[w] (T (T w)).

| Remainder | Q in C | Q in C[w] |
| --- | --- | --- |
| 0 | C | C[w] |
| 1 | λw.K[w] w | U |
| 2 | B(V(E m)) | λv.Ω w v |
| 3 | B((A m) G) | C[w] |

For specificity, the literal W of Composition links §3 now has
arguments d,w,i,j, and six branches for j. Use c₀,l₀,r₀ and
c₁,l₁,r₁ for the six projections. The three branches for kind k
are as there using d d w i lₖ and d d w i rₖ in the first, the
analogous replacements at i and s i in the other two, and the
corresponding Q column. Use w = I in all calls of kind zero.
In the instruction table replace C by d d I o c₀, and C[u] by
d d u o c₁, after expanding the other templates. The rotation now
uses four slots and the quotient program divides by four. This
specifies ordinary finite simultaneous recursion. There is no
appeal to testing or quoting the actual argument at runtime.

The identities (3) of Composition links give for arbitrary w,v

    U (U v) = U v,                K[w] (U (K[w] v)) = K[w] v,
    U (K[U v] (U v)) = U v.                                               (3)

Here the first row gives the two idempotents, and the second row
in the two columns gives the remaining identities. Applying (3)
with w = U a proves, at free t,

    R(R(t)) = R(t),        U ∘ R(t) = R(t) = R(t) ∘ U,       R(U) = U.

Both V(t) and Y G for all the eligible Y are U. Indeed

    G T = λa.U (B(T) (U a)) = U

for every T in the last two rows. V(t) unfolds to G (V(t)).
For Y G, peel once as in Composition links §4, obtaining G T for
T equal to (Y' G) with eligible Y'. This uses the genuine G in
both columns, even in the program that builds G.

**Right paths.** The proof of Composition links §6 works here with
both kinds of letters and arbitrary parameters w. In addition
allow V(t), and p[G/f] for every expression p passing the two
tests after substitution at f. At state u each of these reaches

    U (K[U u] (q (q (U u))))

for another such q, first keeping u last up to the application of
the state binder. For V(t) take q = V(t). The letters B(T)
applied to u give K[u] (T (T u)), also a word. K parameters need
no condition, since they are never evaluated on the head path.
The third entry in the second column gives Ω w u, where the head
steps repeat with u last. The other entries have the same direct
word check. Thus every reduct of P(a,v) contains a reduct of v
on its right path, and has no abstraction reduct, even for a,v
open. This verifies (1).

In particular §2 applies to the actual G. In that construction
write the new state directly as d(U a,z), so that the head path is

    d(a,z) →* U (K[U a] (d(d(U a,z),z))).                                 (4)

This spells out the selected use and the inner use together, by
using J = λr a z.P(a,r r (r r (U a) z) z). It gives the same
fixedness proof. The conclusion on z holds for arbitrary open a
as well. Directly add d(a,z) for all a to the word argument, with
terminal argument z. Before (4) that argument is last. After (4)
the path runs through U and K and then the next d with the same
terminal argument. As in Composition links §6 use exact internal
reduction and induction down the right children. In particular
every reduct of d(a,z) ends in a reduct of z for a lambda tag z.

## 5. Effect of genuine composition

For a free b say that a term has a route to b of cost k if one
can reach b by application edges alone using k left children,
and any number of right children. Here cost concerns syntax, not
steps of reduction.

At R(t) b one can reach a term **every reduct of which** has a
route to b of cost one. To see it, with w = U b, expose in the
outer K[w] of P the third instruction of the second column. The
forward site calculation in Composition links §5 at this index
puts

    Ω w u

on the right path, for some u. In making these expansions use the
applications of the letters as written so that the displayed site
has only right edges above it. More explicitly, on expanding the
left side of C[w] (C[w] v) the site has a prefix of applied C[w]
letters with indices. The other kind contributes the surrounding U.
The word argument on this prefix retains a reduct of the whole
site on the right path. The head Ω is rigid. Take the left child
of that application to get Ω w' and follow right children to the
end of w', which is b. This applies to every t, so **no constant
abstraction** belongs to the image. Confluence permits the use of
this route after any earlier reduction by passing to a common reduct.

Suppose M in the image has M b = v(b), where v(b) has no
abstraction reduct and every reduct ends in an abstraction. Then

    M ∘ M is outside the image.

Indeed apply it to b and use v(v(b)). Mark the inserted copies
of v(b). No mark supplies a binder. Every reduct projects to a
reduct of the outer v with the input variable retained as a
variable and the marks at its surviving occurrences. Each such
occurrence in the projection is off the right path since the
projection ends in an abstraction. Within each mark, b is again
off the right path. Therefore no route to b of cost one exists
in any reduct. This contradicts the preceding property of an
image element by confluence.

In particular this applies to **all** the fixed Y(z) in (4) with
lambda tags, since G always returns an element of the image. It
also applies already to R(λa.I). Thus this example fails closure,
and the projected square contains infinitely many fixed classes
that are not genuine idempotents. In contrast G U = U and U is
a genuine idempotent.

## 6. Check and limits

From formal/ at base fcfe111, Lean 4.33.1, lake build
FrontierResearch.OpenLabels.Fill and lake env lean --stdin with
external input AfterArgument.lean, SHA-256
99d47adaaa00c95b20da5918c944fe822d7da6f0a2a80990a381fe82ba1763e7.
AfterArgument.zeroLive, recover and separate prove the closed
call lemma in §2 from the preliminary step and open template
hypotheses. The last two report only propext and Quot.sound. In
particular an open template can return one variable with no
application above it. The instantiation, state-dependent example
and monoid arguments are ordinary proofs, without independent
review. No implementation here demonstrates a finite count above
one.

What happens when the state occupies the end of the right path
and the entire recursive dependency is in one of the operators
off that path? Such a program does not have to satisfy (1). A
count for all closed solutions would still be needed.
