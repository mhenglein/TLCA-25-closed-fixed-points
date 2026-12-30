# Opposite groupings on one return to the same input

26 December 2026. Private, #150 comment 8104985902, 2d6fe3160a8816a06a16f183d0a870122a509a89.
Read with heights, padded-minimum, late-intervals and split-degree in notes/resolution.
Ordinary proof under the unchanged list hypotheses. Finite lambda beta only.

## 1. Statement

Use the list of heights §§2–6, any total padding and any total
computable finite exclusion threshold on actual records. Assume a
computable enumeration covering **every literal certificate** with
the specified test as its only further rejection. This includes the
literal padded schedule. Write

    [c,x]=λh.h c x,    V(c,x)=List([c,x]),    F_c(x)=Ω c V(c,x) P.

For an approved script let A be its path from x to C[U] and B the
restricted path from x to U on its F_c(x) side. A rebase here just
means using the other history of this very same U, with the same
specified subsequent work on U.

For each equivalence class of closed keys there is **one approved
comparison** such that for every n≥1, U has a continuation through
consecutive old fields to the *literal input x of that comparison*,
on which n disjoint triples have the following property.

* On the A history the first two edges of every triple are grouped.
* On the B history the last two edges of every triple are grouped.

There are n consecutive fields contributing one triple each. Give
the three indicated right application edges of each width one, all
other right edges zero. Grouped means that the specified interval
occurs on a backwards projection from the fixed labelled endpoint,
allowing exchange of steps. All groups on one arm occur together.
So the two sets of requirements are mutually exclusive on one
compatible history, even allowing other orders of reduction. This
uses the noncrossing lemma of gate-intervals §1. We do not compare
the two endpoints *as if their weights agreed*. They need agree
only in the unlabelled U, not in the applications above it.

This also applies before a return to **any other approved input**
in that key class. At the class of K, if b(K)=P, one can instead
continue through actual old fields ending at the literal P. The
number of groups is unbounded on this one script. These readings
are not asserted to be shortest or sent through a prescribed first
departure from a minimum.

## 2. Passing an arbitrary finite key threshold

For a fixed key class other than [K] use any representative. If
we ask for [K], assume K has undecidable beta class, as the closed
tester does. For instance a literal abstraction has this property
by using a universal program that returns K on halting and has no
abstraction reduct otherwise. Or apply the testing property itself
to an undecidable saturated c.e. predicate.

In any computable family of literal certificates, one valid
certificate supplied for every closed key c, there is some c=βK
at which this supplied certificate is approved. Locate the first
copy of its finite text by effective search. If approval fails on
every such c, the bounded key test there decides the class of K.
Syntactic validity and closedness hold by construction, independently
of this bounded test. This observation can be used again with the
first chosen script, and the computation of any one of its actual
deliveries, as finite constants. It needs no uniform selection of
a slow alias in terms of just a numeral length. The approved examples
can be found by dovetailing approval with ordinary key proofs.

## 3. Two ways to get the same operator

Set D=λd s.s(d d s), W(s)=D D s. Use the script

    W(S) →³ F_a(W(S)),               S = λx.F_a(x)

with no work on the other side. The two supplies at D give
S(W(S)), then supply S. By §2 fix an approved one in the desired
class, with key a, index i, exponent d=N_i+1. Thus W(S)=βb(a).

Use operators S0 and S1 each reducing in one step under the binder
to that literal same S. In S0 replace the body with

    (λt.Ω a List(t) P) [a,x].

In S1 replace just the old wrapper l [a,x] under the list binder l
by

    (λt.l [a,t]) x.

Always use fresh names. Here the old wrapper in the original inlined
list is the unique corresponding input to its outer f application.
Consider the path into x after a field has been supplied and exposed.
Use precisely the edges into V, into the pair in l [a,x], and into x
in the pair. Do not select the edge into the whole wrapper. Reversing
the step of S0 on the supplied body groups the first two units on
the operand edge leading into [a,x]. Reversing the step of S1 groups
the last two on the operand edge leading into x. These computations
work in the presence of any further path inside x.

## 4. Use this pair at an actual old argument

For a second key c write C_c(t,z) for a two-hole expression.
Follow the prescribed input [c,z] for i front moves starting at
F_c(z). At level i do one further front move, deliver [a,F_a^d(W(S))]
at the new root and replace just that second component by t.
There are two distinct positions. For every closed z,

    F_c(z) →* C_c(F_a^d(W(S)),z).                                   (1)

If c=βa and z=βb(a), C_c(t,z) also reaches an open exterior
of F_a with **t as its untouched old operand**. Indeed repeat
the ancestor moves on the open field, this time with an old variable.
At i expand its back once, keeping the old variable in the root pair.
Compare the new first children. The open one reads the back [a,b(a)],
and the closed one has [c,z]. Join keys and second components there.
Other branches agree or can replay identical moves. Work on keys
outside the list is independent. This is the two-slot observation
of the earlier queue, using an arbitrary fixed i. It can also be
used at any approved script in the class. In particular from a
field F_c(z) with z=βb(a) one can reach an exterior (at the common
class) on the literal front child, then follow all the d old slots
to its original approved input, leaving that input untouched.

Abstract C' = λv w.C_c(F_a^d(v),w). Put

    R = λr s.C' (W(s)) (r r S0)
    x = R R S1,        U = R R S.

There is a literal certificate for x at **every** c. On A do the
two R supplies, giving C' (W(S1)) (R R S0). Take the one internal
step at S1 in that W and at the indicated last S0, without changing
either recursive half in the second operand. Supply C' to obtain

    C_c(F_a^d(W(S)),U).                                             (2)

On the other side use (1), with the one change from S1 to S inside
x producing U. The path (1) is finite and uniform in c. None of
the c or z positions needs to be evaluated there. Use §2 again
to get an actual approval in the same class. Thus x=βU=βb(a),
and R R S0 reduces to U. This is after installation on the fixed
list. In particular the second script was not placed in a specially
chosen early slot, and only the delivery of the first approval
was used to write the second one.

## 5. All n conflicts together

Take the following one continuation on U. Unroll R and supply C'
to expose

    C_c(F_a^d(W(S)),R R S0).

Use the second reading of §4 with the W input untouched, and take
the d fields in this input literally. At W(S) unroll n times,
each time reaching F_a(W(S)). At the final W(S) unroll once
more and take the front belonging to (2) as new old input by §4.
The child has the d' fields belonging to that approval. Take
their old positions. We have reached x literally. The argument
for a different approval is the same. In the case of merger at K,
one can append a reading to P from x by heights §5. Keys equivalent
to K can be joined in the open on the exterior without changing
the old positions. Alternatively do all open readings at a and
only then join with K. Work on keys in the n middle fields need
not change any of their four displayed right edges.

Give positive widths only to the 3n specified edges in the n
middle fields. Use the same continuation on the old argument of
(2) on A, and directly on the result of B. Project to a node in
the final x, or to the bottom P if that continuation was chosen.
Consider the change from S0 to S on A at that specific R R S0,
or from S1 to S on B. In either case it is one closed change
inside a supplied argument. Delay it through the unrolling of R,
the application of C', the exterior moves and the n unrollings
of W. Each unrolling of W uses the controller in a fresh body and
also in the new recursive argument. S0 and S1 are already
abstractions, so their outer supplies can be taken with the body
redex uncontracted. We may therefore reach n nested copies of
the selected expansion, with the final extra flag still to be
restored. Restore that flag and the delayed body steps, then
continue as before.

These exchanges preserve the **same labelled endpoint** on each
respective arm. The step under the parameter binder commutes with
that supply by substitution. When a pending change crosses a copy,
carry its residual at every use. The application, variable and
operator prefixes commute as in padded-minimum §3. Earlier marks
can be arbitrary. All the indicated bodies are still present
together immediately before their changes. Reversing their steps
from the common unmarked field sequence groups just the two
units in §3 in every block. Inside a substituted copy the suffix
of the projection is unchanged, so the disjoint groups survive
simultaneously. The omitted last steps below the n fields have
width zero. The first arm has [3j,3j+2], the second
[3j+1,3j+3] for every 0≤j<n. No compatible path on the same side
can also have its opposite. This proves §1.

## 6. Evidence and limits

The implication in §2 only uses enumerability of all literal
certificates and the one finite test. It does not cover filters on
weights, ancestral histories or a restricted class of scripts.
The old input of the approved comparison was chosen so as to
expose an earlier activated front. Agreement at many pre-existing
slots in a **shortest** display, followed by a first switch paid by
actual projected steps, remains a separate question.

Private Lean 4.33.1 on 2d6fe31, from formal/ with
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin.
Moves.lean SHA-256 dd59c81d9f6041c8557244052cf3388d2c241822f631769171afcff6bce7f856.
both and old pass, only propext and Quot.sound. The former tests
delaying the single change to every copy including the terminal
one. The latter tests the old argument computation with C' arbitrary.
First draft needed renaming across a lifted substitution. These
are unlabelled lambda reductions. The full cumulative projection
and the interpretation of C' are ordinary.

Run PYTHONPATH=experiments/resolution python3.12 -B <path to opposed.py>
from the repository root. SHA-256 22607f7ccfdd757cdc00fc2e593b3ca050ed6d798bf00dec14a636c4ab948e89.
With the real outer template, finite controller and terminal of
payments.py, n=1,2,4,8 passed both orderings. With the small version
keeping all four right edges n=1,2,3,7,13,22,32 passed. Both tests
compare full ordered histories to the early normalizations, check
erasure separately and use reverse_step on the trace. The first
version located the pair one edge too high. It was corrected and
the histories were interned to avoid exponential time on equality
at n=32. Neither test runs a self-interpreter or checks all paths.
