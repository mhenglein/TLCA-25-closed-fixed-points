# Which causal patterns can a repeated proof generate?

22 December 2026. [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7951637531), [question](../../research/problem.md), base a2bfd4cca724ecda4ee0c42110bd1d01e7eb4af2.
The earlier arguments used below are draft ordinary mathematics. This note
does not change their review status.

## Question and intended route

Use the single list of [Meeting prefix](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md)
with the [normal decoder](../dec22/2026-12-22-delivery.md). The prospective
count is one or two on the whole closed beta quotient. The missing step is
to keep the protected call P distinct from the ordinary self-application S.
In the notation of [Carried activations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/carried-activations.md),
a merger would force visits to approved proofs and actual activation of
decoders on the incoming paths after a suffix minimum. Prices earned during
an arbitrarily long stay at one proof are the obstruction. Merely putting
a fixed finite delay before release cannot by itself cap that income.

Test whether a chain of successive contractions can be forced to carry a
pattern too complicated to be supplied by residuals of the same proof.
Use the ordered labels of [Meeting prefix, section 2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#2-finite-data-and-repeated-choices).
A result strong enough for separation would have to cover arbitrarily
many repetitions, include the incoming path and the handoff between proofs,
and work with a guard realizable in a normal closed program. On success
one would still need the other finite sizes, for example by applying the
idea to the [exceptional row](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/exceptional-row.md).
First try to defeat a restriction using duplicate origins. A purely
algebraic example would only refute an argument from that algebra alone.
Stop if arbitrary patterns can be paid by actual paths with one fixed
proof, or after five to eight failed versions.

## Preliminary tests

An open counter alone gives no expiry date. Write sigma(t) = lambda b c.c t,
and t_i = sigma^i(z) with z free. An equality J(t_i) = K(t_i) by finite beta
conversion holds at every t_j for j >= i by substituting sigma^(j-i)(z)
for z in that very proof. A bound on the number of parallel rounds is
preserved as well. This does not imply that a specific path of residuals
can supply such a proof. It rules out requiring a finite window of validity
for each individual general equality. The same issue arises for any
iteration of one closed context. See also [Open clocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/open-clocks.md).

## One fixed comparison generates every finite word

Here is an obstruction stronger than a single long chain. Mark the root of
a result and the root of every inserted copy with two distinct fresh
marks at each contraction. The first is R, the second A, both specific
to this event. At later contractions a mark on the whole application
passes to its result root, a mark on the contracted binder goes to both
kinds of roots, and one at a substituted occurrence stays at the root
inserted there. Other marks stay at their nodes, with copying and erasure.
At the next specified contraction read which marks of the previous
specified event are on the contracted **binder**, before contracting it.
Intermediate steps are allowed. The alphabet consists of R alone, A alone
and both, denoted R, A and C respectively. This is the two-mark test of
[Serial projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/serial-projection.md#2-counting-only-transmissions-of-both-marks)
with the alternatives distinguished.

Put I = λx.x and J = λz t.z t. Use the three contexts

    S_R(w) = λz t.w (λh.z) I t
    S_A(w) = λz t.w (λh.h t) z
    S_C(w) = λz t.w I z t.

Each S_i(J) goes to J by supplying the two arguments to J under the
binders, and then one more contraction. **Specify** this last contraction.
The position of z in the resulting body z t carries precisely R, A or
both marks of this event, respectively. In the A case its R mark is on
the application, above the z. In each case t is unmarked by that event.
Now use that resulting J as w in any S_j. The marked z supplies the
operator of the next specified contraction via the first of the two
administrative steps. The subsequent supply of t leaves that operator
root unchanged, including in the A case when the operand of the
application changes. The R mark on an application cannot get to its
operator by these steps. Thus the alphabet records the **exact** subset,
with the letter of one frame read at the contraction of the next.

Use a Church tuple [u,v,w,x] = λc.c u v w x, and set

    L = λl w.[w I I, l l S_R(w), l l S_A(w), l l S_C(w)]
    d = L L J                   p(u) = [I,u,u,u].

There is a fixed, finite path e from d to p(d). Supply l and w. Reduce
J I I to I, specifying the last step I I. Independently reduce all three
S_i(J) as above, leaving the L L calls alone. Starting at the initial d,
iterate by executing exactly e in each current terminal d, in a fixed
order. All reductions are allowed under the tuple binders.

After n+1 iterations, **every** word of length n occurs on a chain of
specified contractions in this very path. For a word i₁…iₙ, choose
the corresponding branch each time and use the final I I in the first
entry of the last opening. The second operand J of L L J goes to each
w in the tuple. Substituting it can decorate its root but leaves the
interior z occurrence used above undisturbed. No step in another
branch changes it. Two different words can share initial events. The
argument includes the empty word.

This is generated by ordinary repetitions in the one-list setting.
Use the normal guarded controller of [Repeated residuals, section 5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/repeated-residuals.md#5-fixed-terms-with-an-advancing-datum),
with this new p and d. For clarity write the literal controller as

    Y = λy u v h a.a D (v f f g a t₀ (a (y y p(u) v h)) (v g f g a t₀))
    X(r) = Y Y r I Ω.

Here D,f,g,t₀ are the installed normal tag, generators and starting
index of the tagged field, and Ω = (λx.x x)(λx.x x). The forward
comparison opens X(d) to B[X(p(d))] by the four supplies and the two
identity guards. The other arm uses e in the old child of B[X(d)].
This proves closed fixedness with no assumption about a merger.
On projection of a path in d over the forward comparison, the path is
copied unchanged into **all three** copies in p(d) in the surviving
child. The comparison does no work inside any of them. Prepending the
other arm supplies e in the first d. By induction the resulting paths
are exactly the iterations above, up to commuting disjoint steps. The
same conclusion holds if some other site of the program looks like d.
Only the specified argument is used.

Equivalently one can see a serial computation on a chosen branch. Leave
the S_i expressions pending in n bare openings. In the first component
at the next level the iterated function is applied to I and I. Peel
off the outer frames by the rules below, without doing work in w.
Carry any further pending arguments unchanged.

    S_R(w) z t   →*  w (λh.z) I t
    S_A(w) z t   →*  w (λh.h t) z
    S_C(w) z t   →*  w I z t.

After supplying the innermost J there is just one possible redex at
each step. The two arguments passed inwards remain normal, including
the abstraction λh.h t, and all later operands remain normal. With
w = J, after the two supplies the remaining step always gives z t.
So all n specified steps and the final I I are forced on this
presentation. This observation is separate from the direct tracking
on the iterated path.

## Checks and limit

I checked substitution preserving both parallel budgets, the three
peeling rules on arbitrary open terms and the three corresponding
readings at J in a temporary Lean file. The imports were the root
FrontierResearch file only. With Lean 4.33.1 from formal/ at the base
revision, `lake env lean --stdin` passed. The file SHA-256 was
`323a49fe63ace8a32b83a38a48d6ced3c12c7a2f15595e551a4aa39330833fb9`.
The axiom reports gave propext and Quot.sound. These checks cover no
residual, labelling, list or counting theorem. The word construction and
its placement above are ordinary arguments.

Freeze the idea that an arbitrary finite return must omit a word of
these three marks, even with no cost assigned to unselected steps. The
input above uses the words **inside the carried datum**. This does not
show that a chosen decoder receives them, that all spellings of this
class have such comparisons, or that the proposed two points agree.
The question for a new argument is whether one can control the target
of the work while retaining coverage of every unwanted fixed class.
