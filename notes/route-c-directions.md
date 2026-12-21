# A permanent tag reading can lose every bracket direction

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7898505713) · [Controls](../experiments/route-c/directions.py) · [Problem](../research/problem.md).

**Result.** One approved comparison in the unrestricted serial list
has routes on which the eventual word at the observed tag loses
arbitrarily much height. This holds simultaneously along **every**
infinite sequence of result and argument brackets. Each reading
is permanent after a finite prefix. All the routes used here fail
the display requirement. Thus the obstruction is real even for
ordered histories in actual fields, but does not prove a merger.

Use [Meeting prefix §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/meeting-prefix.md) and
[Route discrepancy §§1,4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3568b1b2ef3130e7e1dece6cf5a8d8d7de7e6072/notes/route-discrepancy.md).
Write B for the field, D for its normal tag, and B_d for changing
only that outer tag to d. The generators stay fixed. A display
reaches literal P = D D Q in finitely many fields and then takes
the old choices at P forever. Read the first r in r r in D.
At each contraction prefix the application word and R[b] to
the result, and the replaced variable word and A[b] to each
inserted root, with b the binder word. Start with distinct site
letters. A direction in a word is obtained by entering any bracket,
then any bracket in its contents, and so on, recording R or A.

## Three submissions in order

Use Church pairs with projections π₁,π₂, identity I and the
self-loop Ω. Write D(i) for changing just the observed r in D to
i r. Define

    G = λg i.⟨D(i), g g (i I)⟩,      z = G G I,      J(t) = ⟨D,t⟩.

There is a specified opening z →* J(z). Take the two heads,
contract I r under the binders and contract I I in the next call.

For a front address j, Cⱼ[u,v] is B[v] after j+1 fronts down
the old choice, replacing just the last new print by u. Thus the
old payload is v. Keep the other prints literally. Write lⱼ for
the number of B layers (ten plus padding) in the decoded print.

1. Submit W(D), where W(d) = T T d Ω and
   T = λw d h.B_d[w w d h]. Three heads give B[W(D)].
   Use the identity on the old payload. Take an approval address j.
2. Submit Y(z), where Y(t) = V V t Ω and

       V = λy t h.Cⱼ[B^lⱼ[W(π₁ t)], y y (π₂ t) h].

   On the input side take three heads and reduce π₁ z to D and
   π₂ z to z. On B[Y(z)] take the fronts and decode the print at j.
   These give the same field, with old restriction the identity.
   Take an approval address i for this submission.
3. Submit x = X(z), where X(t) = S S t Ω and

       S = λs t h.Cᵢ[B^lᵢ[Y(t)], s s J(t) h].

   Here S is a local controller. Let a take the three heads and
   let c on B[x] take the fronts, decode i and open z once in x.
   Thus the indicated old payload is U = X(J(z)), and the
   restriction b from x is exactly the register opening.

These are literal positive joins. There is no need to know the
padding of a submission while writing that submission. For the
negative trials the indicated cuts give further calls of the same
controller with last argument Ω. Indeed the old wrapper is present
at the three-head stop, already in its finished position. In the
repeated squares advance the register independently in each copy.
For Y the projection may still be pending at the cut. For X after
n register openings the two orders give J^(n+1)(z), by opening the
innermost z after prefixing J or by prefixing after the openings.
The outside front syntax does not inspect the argument. Thus at
the early cut one can leave the recursive call untouched, placing
any remaining reductions in the suffix. Before all three heads
the last Ω cannot reduce to normal Q, afterwards the root is a
binder. This gives negative tests through any required finite
horizon. In particular the old continuation at W(D) is the
excluded indicated route of the first trial.

## Read the same exit after successive shifts

For k ≥ 0 take route r(k) at x through the specified print at i,
the lᵢ old layers, then k old Y calls. Take the specified print
at j, the lⱼ old layers and the old W continuation forever.
Use the input-side fields above. In particular the first print
already contains Y with its supplied register. At each Y call
the projections select the tail or the head. W receives the kth
entry, counting from zero. After reducing it to D the interior
word is copied unchanged into every later W tag.

Let L insert the indicated old choice using b then a backwards,
as in [the recurrence](route-c-recurrence.md). At Lⁿr(k) the
register when taking the i exit is Jⁿ(z). To check the transport,
commute a register opening over a controller step. It acts in
both copies, in the supplied Y and under J in the old call.
The selected wrappers stay at exactly the same positions.
Projection of a pair takes its selected copy, discarding the
other one. Thus doing the b opening before the remaining choices
or as needed at the selected projections gives the same route.
Iterate this square. No equality of unrelated paths to U is used.

For n ≤ k the selected entry therefore comes from z after k−n
tail moves. Any prefixes from supplying that whole z stop at the
outer pair binder or the root of a projection result. They never
enter the observed interior. Each tail move obtains the next I
by contracting I I. If the operator binder has word b, the new
binder word contains **both** R[b] and A[b], from the result
and insertion at the identity variable. Supplying that I to G
and inserting it as operator only prefix its word. The last I r
puts both brackets on the observed r as well. Consequently the
eventual word contains every direction of length k−n+1.

For n > k the selected D is literal in the controller. Its
interior word is a single source letter. The first such letter
comes from the left S, and all later ones from the right S.
Thus after k+1 shifts the height is zero, from at least k+1
in every direction at the start. The comparison is independent of k.

## What this rules out

Even the ambiguity space N of the recurrence can matter on actual
β paths. The readings obey (1) there by the same substitution
argument, since they stabilize in W. All these orbits eventually
agree with one constant orbit. From the finite core onwards their
differences from it lie in N by invertibility on V/N. If N were
zero the height at that fixed core time would be uniformly bounded,
contradicting the estimate above. No nonlinear factor is needed
to explain this difference.

None of these routes is displayed. A display would transport
through the finite prefix to give a display of the excluded old
W route, by the display transport theorem. In particular, replacing
literal arrival at P by permanent stabilization, even with all
ordered substitutions checked, loses a necessary hypothesis.
The outstanding test is whether ambiguity can persist **on a
display**, where the continuation must admit that finite arrival.

Run `python3.12 -B experiments/route-c/directions.py`. The control
uses the exact D and register with two-slot fields standing in for
the front contexts and omitting padding. It checks substitutions
against a named reducer, whole ordered words on both arms, two
W openings, the change of controller copy and all binary directions
through k+1 for 0 ≤ k ≤ 8. The list installation and the negative
certificates above are ordinary arguments outside this check.
