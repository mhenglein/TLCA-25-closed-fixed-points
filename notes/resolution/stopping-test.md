# A change of fixed point when the merger search stops

22 December 2026, #150. Base 907391d. Work in pure beta.
Can one put a delayed fixed point behind a search for a merger, and
then use the finitely many emitted trials to choose a delay *after*
learning their costs? The aim is to make the merger itself impossible,
while allowing all unprotected proofs to be tested if it never happens.

Use L for the literal list with normal generators and old operand x,
and F = λx.L(x). Let T wait for a proof L(T) = S. Here S is an ordinary
fixed point. A special pair T and P = L(T) ensures P is also fixed,
whether the wait returns or not. Ordinary pairs compare candidate fixed
inputs to S. In the proposed counterfactual, halt with T reducing to a
delayed fixed point Y of F. Then P = Y, and the two ends of the special
pair now agree. Stop ordinary pairs at a finite prefix. Require a
strict descent in the cost from Y to S or to an ordinary endpoint.
In particular check the case where the old Y faces a fresh T and the
old S faces a fresh P before trusting a delay argument.

## The missed payment

It fails for a reason independent of how fast the search computes
its answer. Write d(M,N) for the least parallel price on the M arm of a
join, as in formal/FrontierResearch/Directed/Budget.lean.
For a large g take Y whose first g head contractions are compulsory
before any binder, with literal F(Y) reached shortly thereafter. The
[delayed probe](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/stopping-printers.md#1-delaying-a-tagged-solution)
does this. In particular d(Y,P) ≥ g since P is an abstraction.

With a finite menu the usual strict descent from d(Y,v) works when
every fixed entry v has d(v,L(w)) < g for some other menu entry w.
Indeed advance on the right, pay g on the left, and follow the old
left wrapper to the next comparison. But T itself is in the menu
and reduces to Y. Thus for **every** w,

    d(T,L(w)) ≥ d(Y,L(w)) ≥ g.

Advancing the charged argument cannot increase d. Dropping this
entry on the grounds that its partner now agrees with it is not
valid. With Y as old on the left and P on the right, expand a back
on the left and a front on the right. The left old faces T and the
right old faces a fresh P. The former can meet by T →* Y with no
further charge on Y. Returning via the other token requires comparing
Y to the freshly issued P, which can cost the entire delay. These
are actual comparisons, since F(Y) = L(T) = L(P). They are not a
proof of P = S.

As a falsification control add a single ordinary link (P,S) with the
genuine fixedness proof of P, independent of any negative test. Then
P = S already, the search succeeds, and the above bypass works at
*every* chosen finite g. This control both halts and satisfies all
the proposed requirements on price except that at T. The ordinary
link is justified by the special one without computing T. One uses
the ordinary simultaneous recursion on program descriptions, with
normal generators built from their numerical indices. All proof
searches test finite reductions of the resulting literal terms. A
nonterminating payload computation is allowed. Stop by making later
pairs inert, without withdrawing earlier ones.

More generally, an open proof of u(z) = L_z(u(z)) of left price p,
with L_z a literal binder for every z, cannot be used to switch u
by forward reduction into a delayed Y with g > p under substitution.
Instantiate the proof and advance u alone. This would give d(Y,L_z(u)) ≤ p.
The same reasoning applies to a solver certified by an open proof
with additional parameters. A halt-dependent tag at the last operand
does not bypass it. Mere beta equality to Y has no such implication.

These arguments stop the proposed criterion from finite emission and a
large delay alone. They do not exclude an argument using the particular
negative certificates. To use the special packet one still needs to
prevent the reverse crossing above on an arbitrary approved proof.
No finite example is inferred.
