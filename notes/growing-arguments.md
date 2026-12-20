# Persistent branching and independent assignments

20 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7847292825) · [Review and checks](../reviews/growing-arguments.md)

A mixed return with two surviving copies requires more than arbitrarily
large finite bursts of copying. It forces a closed family of histories
with rapid branching in every neighbourhood. It also forces independent
assignments of actual fixed inputs to have equal β-values.

## 1. Exact premise

Use [the two independent solutions and decomposition (2)](mixed-arguments.md#3-what-a-mixed-return-forces).
All equalities use pure β. H is closed, H z needs z and has no abstraction
reduct (is a zero), A is a closed fixed zero, and M(x,A)=H^p x=M(A,x)
openly for p positive. Suppose the orbit of M(S(u),S(v)) repeats with
u,v distinct free names in the driver of §2 there. Absorb the starting
exponent into M and p. Pick one multiple n of the positive period with
n≥2p. Put E=H^p. The only consequence needed is

    E(z) = W[R₁(z),…,Rₘ(z)],       W[z,…,z] = H^n z.                 (1)

Here the slots are distinct occurrences. Each Rᵢ=Nᵢ(z,A) is a zero
needing z by zero projection and fixes each H-solution B since
Nᵢ(B,A)=M(B,A)=B. Neither n nor the comparison will change below.
Finite fixed count above one gives the axes at a tag collision under the
zero hypothesis, but does not here give the open repetition. In particular
exhaustion by two closed classes classifies neither an arbitrary mixture
nor a periodic point of greater period.

## 2. Histories

Let D contract all initial β-redexes, inner first. In D^s T take the
individual live free z positions. A position is live if giving it a
fresh name makes the name occur in every reduct. Distinguishing all
positions together does not change redex choices. Join the finitely
many erasures to erase all dead positions together. A live group
therefore contains a live position and has live descendants in every
reduct. A dead group cannot have a live descendant, by joining its
erasure with that reduct using the distinct names.

Let L(T) consist of infinite sequences choosing one position per level
along actual parent maps. These are exactly the infinite sequences
one gets keeping even the dead sites initially. Indeed any erasure in
k parallel rounds implies loss by D^k by the triangle property applied
with the source letter distinguished. Each live position extends to
a sequence. Prescribing the position at s determines the prefix through
s. Such cylinders are closed and open. The space is compact by finite
branching. Its number of prefixes at s is the live count w_T(s).

A chosen parallel step T ⇒ U gives a ladder

    T ⇒ U ⇒ D T ⇒ D U ⇒ D² T ⇒ D² U ⇒ …

Give all free occurrences in T different names. Replay the selection,
then use triangle to complete it on these named terms. At U distinguish
all occurrences afresh, lifting this completion along the renaming that
recovers the previous names. Complete that lifted step, and repeat.
Renaming commutes with D. Thus the two-edge composite on names at
**every** row is exactly the parent map for D. Restricting paths to
even or odd rows gives inverse bijections since the missing entries
are parents of the next entries. Both directions cost at most one
extra level to read a prefix. Compose along any fixed conversion to
obtain a homeomorphism with fixed additive delay. There is no assertion
of path independence or matching earlier suppliers at a join.

For a zero J the substitution T[J/z] develops by developing T and J
separately at each round. No new boundary redex can occur at the start
of a round. Name each inner occurrence by its outer slot and inner
position. Substitution carries both components separately. Hence

    L(T[J/z]) = L(T) × L(J)

level by level, choosing one inner history in the chosen outer copy.
For varying Jᵢ the inner factor depends on the initial outer slot i.
This is a finite disjoint union over initial cylinders. There is no
independence claim for two siblings carried by the same outer copy.

## 3. A closed family with rapid branching

Write Z=L(E)=L(H z)^p. Apply the ladder to (1), forget the inner Rᵢ
choice, transport the outer W choice to H^n and retain its first 2p
factors. This gives an onto continuous map π=(l,r) from Z to Z².
Every relevant Rᵢ has a history, and discarded factors can be fixed
arbitrarily. For some integer c≥1 an input prefix through s+c suffices
for both output prefixes through s. Keeping all n factors first gives

    w_H(s+c)^p ≥ w_H(s)^n,       w_H(s+c) ≥ w_H(s)^2.

Compare the scalar argument in [Periodic retraction §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/0693f5e07518b3c077593c9e3d09a881e6875cd8/notes/periodic-retraction.md).
The extra information here is which branches keep splitting.

Suppose Z has two points separated at level s₀. Read binary words by
applying l for 0 and r for 1 in order. Any finite prefix-free set of
words can be given arbitrary output points simultaneously. Work from
leaves to root using surjectivity, with free choices at unused children.
Compactness extends this to infinite prefix-free sets. In particular
use all words 1^k 0 w with |w|=k, k≥1. At block k there are 2^k
independent bits by choosing either separated point. All are determined
by level h(k)=s₀+c(2k+1).

Call a subset sparse if at infinitely many k it has fewer than
2^(2^k) prefixes at h(k). No countable union of sparse sets covers Z.
Choose a new increasing k for each set and prescribe a pattern missed
there. Simultaneous realization avoids every set. Remove all cylinders
covered by countably many sparse sets. There are only countably many
cylinders. The remainder is nonempty and closed. Every cylinder meeting
it has at least 2^(2^k) prefixes **in the remainder** at h(k) for all
sufficiently large k. Otherwise the entire cylinder would be removable.

For H itself take 0<δ<1/(2c). Call a set slow if eventually its prefix
counts are below 2^(2^(δs)). Products of p slow sets are sparse at
h(k), since p·2^(δh(k)) < 2^k eventually. So L(H z) cannot be covered
by countably many slow sets either. Removing cylinders as above gives
the local lower bound at infinitely many levels on this factor. This
last assertion does not exchange infinitely many levels across factors.

## 4. Equal values for independent assignments

A finite-level colouring assigns β-classes to histories by a finite
prefix. Evaluate by filling the live positions at this level, ignoring
the jointly erasable dead positions. Denote this class by e_T. It is
well defined by common refinement and substitution along the marked
steps. In particular a ladder preserves evaluation. At any one edge
copy the source colours to the children and replay the step. Extra
redexes in or at the fillings may be left alone. To transport a
colouring backwards use the next edge forward to the next level of
the source. The two-edge identity proves consistency.

Write e=e_E. For every finite-level f on Z² with values in Fix(H),

    e(f ∘ π) = e(u ↦ e(v ↦ f(u,v))).                                  (2)

Indeed in W[Rᵢ] the colouring is constant throughout the inner histories
of each current outer occurrence. At a sufficiently advanced common
level that copy evaluates to Rᵢ(B)=B for its single assigned leaf B.
Transport W to H^n. The ignored final n−2p factors also act on the
original fixed labels. The remaining two E blocks give the right side
by literal nested substitution. Neither Rᵢ nor the ignored factors
need fix a mixed row. Evaluation itself accepts arbitrary labels.

For c₀ a nonconstant finite-level colouring by fixed classes, (2) gives

    e(c₀ ∘ l)=e(c₀),      e(c₀ ∘ r)=E(e(c₀)).

Consequently all c₀ ∘ r ∘ l^i give E(e(c₀)). They are independent by
the prefix-free words 0^i 1. Every finite list of requested colours
from the range occurs on one history. At length k the same argument
gives binomial(k,j) independent copies with value E^j(e(c₀)) using
words with j ones. Thus even one finite fibre at that required value
rules out the return. The independence concerns assignments. It does
not give different fixed classes.

## 5. A separating example

Let Ω=(λx.x x)(λx.x x), Q(x,y)=Ω x y, I=λx.x. Let qₙ(x) be the full
binary Q tree of height n with leaf x, fₙ=λx.qₙ(x), T(f)=λu.f(f u).

    D₀ = λd f z h.Q(f z, h d d T(f) z h)
    P(n,z) = I D₀ D₀ fₙ z I
    B = λd z h.Q(z,Q(h d d z h,h d d z h))
    S(z) = I B B z I
    V(z) = Q(P(1,z), S(z)).

Five developments of P(n,z) give Q(qₙ(z),P(2n,z)). The first three
supply the driver and tree, the fourth develops the tree application
and squares fₙ under the waiting binder, and the fifth supplies I.
Four developments of S give Q(z,Q(S(z),S(z))). All binders are used.
Thus at 5m the fast count is 1+Σ_{j<m} 2^(2^j). Released trees freeze.
There is one continuing fast history and countably many isolated exits.
The slow part has continuum many paths with at most 2^(⌈s/4⌉+1)
prefixes at s. Scalar doubly exponential growth and continuum many
histories together therefore miss the obstruction. Even the squaring
inequality holds with a fixed delay by the displayed counts and
monotonicity (increase the delay for the finitely many early levels).

Install the axes with a moving list. Use literal templates

    U = λd a x t.d d a a (Q(x,t))
    tₐ = (λr.Q(a,r r))(λr.Q(a,r r))
    Jₐ(z) = U U a z tₐ
    Cₐ(x,y) = U U a x (Q(y,tₐ))
    d = λs.V(J_{s s}(s s)),    A=d d,    H(z)=V(J_A(z)).

Then A=H(A), C_A(x,A)=J_A(x)=C_A(A,x) by one tail step or four
head steps. Take M=V(C_A(x,y)). J_A(z) runs endlessly at the head,
uses z once and keeps exactly one occurrence. In each turn x,t
occur linearly, a is closed and the stored tail uses rigid Q nodes.
Partial turns have the same property, since the only non-idle
redexes outside the data in U U a x t are the successive head steps
and the head steps exposed under the waiting binders. Equivalently
name z before a turn. Each later head turn uses the state and tail
arguments once, even if already performed under a waiting binder.
For a direct bound, the displays after complete turns with data
developed independently are cofinal. Each extends one development
by finishing the head turn, as U is normal apart from idle Ω. Strip
any finite path against these displays by triangle as in
[the cofinality argument](mixed-arguments.md#reading-a-common-reduct).
Every display has one z and all occurrences are live by nonerasure.
Hence L(H)=L(V) by the product rule. No mixed return is possible.

In fact J_A is injective. Extend a join to a complete display on
one side as above. Weak head factorization on the other side must
stop at a complete turn too. At the other three stops the head
binder has three, two or one remaining arguments, versus four at
the display. Internal reductions preserve the head abstraction
and the spine length at these stops. Compare the current x and
then the successive rigid Q entries of t. After k turns this list
is k copies of A followed by the original argument and then t_A.
If the two k differ, comparing through the later position identifies
both original arguments with A by t_A=Q(A,t_A). Otherwise they agree
directly. This comparison uses cancellation of Q by confluence.

Every finite colouring of V can be recovered by inspecting the
finite exits. These are dense, since each continuing call has a
later exit, and a given exit is read by cancelling finitely many Q
nodes after enough developments. For H the exit returns J_A of the
assigned label, which cancels as just proved. This also gives
injective evaluation for powers by reading each row in turn.

Finally this example has a closed injection into Fix(H). Put
Δ=λd s.H(d d s) and X(t)=Δ Δ (Ω (λu.t)), with u fresh and t closed.
Two steps give H(X(t)). Outside the marked tag the syntax uses every
binder. Treat the tag as an opaque zero. Every reduct still has a
copy by nonerasure, and every surviving copy has the form Ω (λu.t′)
for a reduct t′ of t. The outermost vacuous binders are exactly these
tag binders, since the remaining template stays nonerasing. A join
therefore identifies the two labels even if they diverge.

This example has infinite count. It does not settle whether finite
count forces a mixed return or some other identification of open
histories. The latter gap concerns β equality, even when every closed
specialization at the private names agrees.
