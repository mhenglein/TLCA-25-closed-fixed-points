# Can an increasing sequence of equational checks postpone a future release?

2026-12-22. Local exploration for #150. Base cb667a9. Pure finite terms.

The proposed use is to separate two self-application terms by interpreting
the list at each stage as a unary constructor, then licensing the next
instruction using the preceding stage's interpretation. A necessary step
for this version is to postpone some ordinary beta equations until later,
even though eventually all are admitted. Can this be done using an
increasing sequence of equivalence congruences, stable under arbitrary
substitution and admitting each open beta equation eventually?

First test a finite family of open equations obtained from I, K and S.
If their closure already contains every beta equation, this particular
staging condition cannot postpone any beta conversion beyond a single
stage. Test under binders in Lean outside the repository. Separately test
literal closed generators. Stop at these implications. This does not
assume that every way of checking releases needs an open congruence.

## The threshold

The answer for open equational stages is no. Even without substitution
closure, an equivalence congruence with **all instances** of the following
five equations contains beta. The combinators are literal
I = λx.x, K = λx y.x, S = λu v x.u x (v x).

    I x = x                 K x = λz.x                 K x y = x
    S x y = λz.x z (y z)    S x y z = x z (y z)

Use a fresh z in the two abstractions. With substitution closure it suffices
to have these five equations on distinct variables. Each uses at most
three elementary beta contractions on open terms. Take the maximum stage
at which those finitely many elementary steps have arrived. This one
stage already contains beta, even if at each stage only an uncomputable
collection of instances has been admitted.

Here is the stronger version without substitution closure. Let e be an
application tree with leaves variables, I, K and S. Write ⟦e⟧σ for its
literal interpretation at an arbitrary simultaneous assignment σ. The
bracket [z] maps z to I, every other atom a to K a, and u v to
S ([z]u) ([z]v). Check by structural induction that

    ⟦[z]e⟧σ t  ~  ⟦e⟧(σ,z↦t).

The application step uses the full S equation and both induction
hypotheses. The one-fewer-argument equations now give

    ⟦[z]e⟧σ  ~  λz.⟦e⟧(σ,z↦z).

In the application step use the preceding call calculation twice under
the lambda, weakening the assignment. Translate any term m to a tree
c(m) by compiling abstractions with the bracket after compiling their
bodies. The second equation gives ⟦c(m)⟧σ ~ mσ by induction, with *all*
assignments quantified at the start. In (λz.m)t replace the operator with
its compiled tree, use the first equation and uncompile the body at z↦t.
This proves an arbitrary beta equation. No substitution of equivalents
for free variables in a derivation was assumed.

In particular, allowing all contractions using the bound variable at
most twice suffices. Inspect I K S after partial application. Arbitrarily
large arguments are weakened under each remaining binder, so cannot change
its occurrence count. Even the symmetric closure of such directed steps
already includes beta. Directed confluence would therefore force joins for
every beta pair. A uniform finite occurrence cut-off k ≥ 2 breaks this:
apply the abstraction with body x applied to k more copies of x to the
closed normal term λz₁…zₖ.I. It is stuck under the restriction, although
its unrestricted beta normal form is I.

The threshold really is two. With at most one occurrence every contraction
decreases size and cannot increase the number of occurrences of any
external variable. Two overlapping legal contractions with distinct roots
have a legal outer residual after doing the inner one first. In the other
order the inner one has its ordinary residual in the body, or zero or one
residual in the argument. Substitution does not change the count for the
inner binder. These give the same result by substitution composition.
Together with disjoint commutation this proves local confluence, hence
confluence by termination. The example for k = 1 separates its conversion
from beta.

## Closed generators

A finite set of literal **closed** pairs only, placed in arbitrary contexts,
does not have the same consequence. Choose a closed normal abstraction
λx.x x ... x larger than every side of every pair. Every proper subterm
depends on the binder, so no replacement is possible in either direction.
The singleton component omits even I applied to this abstraction.
Exhausting closed beta by these literal finite stages is possible. This
says nothing about whether one can consistently add the list-erasure rule
at such stages. In particular one cannot use open substitution in that
rule's proof without checking the extra hypotheses.

## Evidence and limits

In formal/ at cb667a9 using Lean 4.33.1, lake env lean --stdin with
external scratch Ground.lean and NoSub.lean, respectively, passed.
SHA-256 of those inputs in order:

    7042fd5138838528cd418bc14500782686b13dc02b911ede6721c8675afdc2f6
    01ba6cb7996b46249046acfdbfb20ee3cacecdfc1ef6d9fd77744cfb763d1135

Stage.allBeta in the first test uses substitution closure and the five
schemes. Stage.threshold in the second assumes only equivalence, application
and lambda congruence, and root equations at occurrence count at most two.
The conclusion includes the full imported FrontierResearch.Beta at every
variable type. Both report only propext and Quot.sound. The stage corollary,
directed claims and ground example are ordinary arguments. No consistency
or separation for an actual list interpreter follows.

Next question: can a proof using a late release itself carry its own
strictly smaller validation witness, without relying on truncating
equational beta?
