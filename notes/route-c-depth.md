# Recovery at every depth and failure on a closed range

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7888845959) · [Problem](../research/problem.md) · [Recovery](route-c-recovery.md)

Use the decreasing edge sets Eₙ from Recovery on any set A of closed
β-classes in place of S(F). A closed injection into A gives one
computable sequence of distinct pairs surviving every round. But an
infinite range of a closed program can have **E₁ empty**, even allowing
arbitrary finite paths. In our example every operator fixing two
members fixes all closed terms. Hence it cannot be an entire fixed set.

## One sequence

Assume D has range in A and D(t,t) = b on closed terms. It suffices
that G z = D(z,b) satisfies G z = b only for z = b. Pick c ≠ b.

Make computable closed terms aₙ by numerical self-reference. At n
check proofs of code ≤ n for aᵢ = b with i ≤ n. On success return
c. Otherwise return G aₙ₊₁. Given a proposed index e, write aₙ
as the application of the indexed program with evaluator to numeral n.
Use the numerical recursion theorem on the instructions returning
the code of the indicated term. Writing the next application text
does not execute it. Evaluate the returned closed syntax by bracket
abstraction and a fold over the SK tree.

At first success n the certified aᵢ equals Gⁿ⁻ⁱ c, impossible by
reflection. Thus all aₙ equal G aₙ₊₁, belong to A and differ from b.
Each pair {aₙ,b} is obtained from the next by one step. Induction
puts all pairs in every Eⱼ. Repetition would give a finite cycle
forbidden by [simultaneous recovery](route-c-recovery.md#simultaneous-recovery).
Stopping alone would allow cycles.

For a closed injection H into A take D(x,y) to apply H to the
classifier of ⟨x,y⟩ identifying all diagonal Church pairs and nothing
else beyond β. Projection gives reflection. Here and below the
[literal classifier](../research/claims/C021.md) realizes any computably
enumerable equivalence containing β. Print certified pairs with
reflexive default, left at 2n and right at 2n+1, using the evaluator
above. Start at zero, iterate successor, send even addresses to
the next address and odd ones to themselves for the partner.

## A comparison that hides one argument

Write δ = λx.x x and Ω = δ δ. Mask every Ω U by Ω I, including under
binders. Retain later arguments and leave bare Ω alone. Write s ≈ t
if some β reducts have equal masks.

Equal masks are preserved under application and substitution followed
by remasking. A newly formed δ or Ω is detected on both sides since
neither contains an Ω application to an extra argument. A step inside
a masked application preserves the mask, including the loop in Ω.
Every other step has a matching contraction producing equal masks by
substitution, even when copying or erasing hidden arguments. Thus
reductions can be matched from terms with equal masks. For transitivity
join the two reducts of the middle term by confluence and match both
continuations. Hence ≈ is a computably enumerable congruence containing
β. It identifies all Ω U and distinguishes different normal forms.

Take exactly [Stages.classifier](../formal/FrontierResearch/Stages.lean#L163)
with the enumeration above. Thus J s =β J t iff s ≈ t.
For this specific syntax we also need

    J s ≈ J t   implies   s ≈ t.                                     (1)

This cannot follow from the kernel alone. In fact λx.Ω (J x) has
the same β kernel and fails (1). The literal body at input s is
λa.item(0,s) with a fresh guard a. Compare reducts of the supplied
classifier bodies with equal masks, using confluence and matching to
pass the outer contractions. Use [stages](../formal/FrontierResearch/Stages.lean#L231)
and [weights](../formal/FrontierResearch/Links.lean#L50) with weight
1 on the ≈ class of s and 0 elsewhere.

* Strengthen the visible case to v (a M) **with v reaching a binder**.
  The exported View alone omits this fact. Factor a stage reduction
  into a head trace and internal reductions. Induct on trace length.
  Cut at the supply of the tail using reachRow. If consumed, fill
  gives a new stage after a complete crossing and the remaining
  trace is shorter. Otherwise cut the operator trace at the supply
  of a M using the path e from fAt to the double abstraction a3.
  If consumed, the remaining head trace is at a pending abstraction
  and must stop. Otherwise [cut](../formal/FrontierResearch/Stages.lean#L33)
  gives v₀ (a M) and a residual path v₀ →* a3, discarded at
  [line 237](../formal/FrontierResearch/Stages.lean#L237).
  Internal steps at the stage application reduce its operator and
  tail separately without crossing that boundary. In the visible
  case the operator reduces internally to v (a M′), with v₀ →* v
  and M →* M′. Join v with a3 by confluence. Every reduct of a3
  is a binder. Thus v cannot be Ω.
  Nor can v (a M) be Ω since a M is an application. Both boundaries
  and the guarded payload remain visible. Equal payload masks give
  equal weights.
* For pending λq.B and λq.C use the same fresh q. Their equal masks
  give equal body masks. Rename q to a in **both** bodies, forwarding
  both reductions as in [stageCases](../formal/FrontierResearch/Stages.lean#L294).
  This needs no inverse. Renaming free names commutes with masking by
  structural induction. It preserves application and abstraction,
  and it can neither create nor destroy δ or Ω because the bound
  indices in δ are fixed and free names stay free. The renamed bodies
  therefore have equal masks, of unchanged size. A stage cannot be Ω.
  Its visible operator is an application. A pending δ would give a a
  on opening the body, impossible since the body is again a stage
  reduct and its operator cannot be a variable.
* Hence a nonempty tail keeps its application to the remaining tail.
  An early empty tail is a name or has an operator reaching a binder,
  so keeps its shape too. Binder reachability agrees for equal masks
  by matching. A stage never reaches a binder, ruling out comparison
  with the early case. A late empty tail exposes the partner as usual.

Add the current weight to the tail sum. Each child at level k+1
contributes its payload weight minus that of the first printed entry
at k. A crossing changes the current entry to that first entry and
pushes the old one, preserving the sum. Exposing the partner contributes
zero since printed weights agree. Induct simultaneously for stages
and tails on common mask size. Compare opened stages for pending
bodies and compare children and remainders separately for nonempty
tails. All are strictly smaller by the retained boundaries. Thus the
initial weights agree, proving (1) by an ordinary extension of the
comparison.

## An infinite range with no surviving pair

Set h z = Ω (J z) and A = range(h). In **pure β**, Ω U cancels
against Ω V since every reduct retains that application with the
operand reduced. We never cancel Ω in ≈. Thus normal numerals give
distinct images, while all members of A agree in ≈.

Fix x and suppose D(t,t) = h x on all closed inputs t. Take t = Ω I I.
In a join against Ω (J x) mark only the two supplied arguments on the
D side. The right side is used only to give the endpoint shape Ω V.
Replace the two groups independently by fresh variables throughout the
left reduction. Induct on its steps. The only internal step loops, so
skip it. A disjoint step is unchanged. An enclosing redex retains its
binder since a mark cannot supply one. Capture-free substitution then
copies or drops whole marks exactly as it copies or drops the fresh
variables, also under binders. No survivor can occupy the root or lie
in the operator Ω since the mark keeps two arguments. Thus the replay
ends at Ω applied to an open operand. Abstract that operand to get
D(r,s) = Ω (P(r,s)) openly for a closed P.

If u ≈ v and D(u,v) = h y then J y = P(u,v) ≈ P(u,u) = J x
by β cancellation at each end. By (1) and the classifier h y = h x.
Every finite path generated by pairs in A lies in ≈, proving E₁ empty.
The same replay at one input shows every closed map into A identifies
≈ equivalent inputs. In particular it cannot separate Ω I and Ω δ.

Finally suppose F(h x) = h x. Mark the input in a join as before.
Internal steps now also reduce the operand. If a survivor occupies
the root, exterior replay gives F z = z at a free z. Otherwise every
survivor lies in the operand since Ω contains no reduct of Ω (J x).
Hence F z = Ω (Q z) openly. If F also fixes h y, then
J x = Q(h x) ≈ Q(h y) = J y. Again (1) forces h x = h y. Thus
two distinct fixed members force the first case.

[Checks](../experiments/route-c/depth.py) test renaming, masking through
three steps with a named reducer and stopping with and without reflection. They do
not test the classifier. The missing step is to obtain surviving pairs
from two arbitrary answers in the **full** fixed set, where one may
leave the original family.
