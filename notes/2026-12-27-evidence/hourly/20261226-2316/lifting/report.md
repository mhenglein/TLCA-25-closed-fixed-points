# Lifting a finite witness through a missed solution

26 December 2026 · private read-only subtask H26-2316/A · Q001 / #149

## Question

Suppose the reduced root-active system has a full solution p=(p_I,p_J), and a
finite beta-conversion witness for the row equations at p. Can one abstract
the complementary parameter p_J in that witness to obtain a term section s
satisfying

    for every closed y,       s(y) =β A(s(y),y),
    and at the missed point,  s(p_J) =β p_I?

The requested test includes copying and reducing the complementary parameter,
not only its initial spelling. This is the attempted bridge from a missed
noncentral solution to the section route in LA/A2.

## Verdict

No such lifting follows from a finite conversion witness. There is a concrete
pure-beta two-row system with a checked finite witness at a full solution
p=(X,X), but no term section through p in either proper direction. More
strongly, under the finite-counterexample/minimal-row hypothesis used by LA/A2,
every noncentral solution is necessarily missed by every proper-block term
section. Thus an abstraction procedure that succeeded at a noncentral point
would contradict that hypothesis; the conversion witness itself cannot be the
missing implication.

This does not settle Q001. The obstruction is conditional on a hypothetical
finite nonsingleton system and the concrete lambda example has infinitely many
solutions. It rules out the proposed local lifting route and identifies the
remaining global step: derive an infinite compatible family without requiring
an interpolating section through a selected noncentral solution.

## 1. Quantified obstruction in a minimal finite system

Let Σ be a finite system of the reduced form

    v_i =β λ y_i. G_i(v,y_i)       (i in [n]),

with closed solution set S(Σ), and assume Σ is chosen with the least number
of rows among all finite nonsingleton systems in this class. Let
∅ ≠ I ⊊ [n]. A (term) I-section is a tuple of closed lambda programs s such
that

    Sec_I(s)  iff  for every closed y_J, s(y_J) satisfies all I rows
                            at (s(y_J),y_J).

For any such s, form the complementary reduced system

    y_j =β G_j(s(y_J),y_J)       (j in J=[n]\I).

The graph map y_J ↦ (s(y_J),y_J) is injective on beta classes and lands in
S(Σ). Therefore the reduced system has finitely many solutions. It has at
least one by the ordinary simultaneous fixed-point construction. Minimality
of n then forces it to have exactly one solution class. Consequently

    | { p in S(Σ) | p_I =β s(p_J) } | = 1.                 (1)

The same fixed-point construction gives a section for every singleton block.
Two sections on disjoint blocks can be imposed simultaneously: use the first
section on its block, the second on its block, and the original rows elsewhere,
then apply simultaneous recursion. The resulting full tuple is in both graph
images, which are singletons by (1). Comparing singleton sections and then a
singleton outside an arbitrary proper I shows that all proper sections share
one full tuple c. Hence the useful necessary condition is

    for every p in S(Σ), p ≠β c,
    for every ∅ ⊊ I ⊊ [n], for every term section s of I,
    p_I ≠β s(p_J).                                      (2)

This is a statement about all noncentral solutions, not only one chosen
counterexample. It is the precise obstruction to the proposed interpolation:
if a finite conversion witness at p≠c could be abstracted into a valid section
through p, (2) would be violated.

The argument uses only (i) closure of the system under simultaneous recursion,
(ii) injectivity of a graph section on solution classes, and (iii) least-row
minimality. Root activity is needed for the prior reduction to this system,
not for (1)-(2). It is therefore not a disguised proof that Q001 is
impossible.

## 2. Concrete lambda-beta witness and failed sections

Use the closed pair

    <a,b> = λr. r a b,
    J     = λg u. g g u,
    D(a,b)= J J <a,b>,

and the two zero-arity rows

    x =β D(x,y),
    y =β D(y,D(x,x)).                                  (3)

Let

    U = λd g. g g <d d g, d d g>,
    X = U U J.

The finite root calculation gives

    X →² D(X,X).

Therefore (X,X) is a full solution of (3): the first row is the displayed
conversion, and the second follows by congruence, replacing the second X in
D(X,X) by its beta-equal D(X,X). The private Lean test checks this without
the sorry axiom:

    fixed_pair : Beta X (D X X) ∧ Beta X (D X (D X X))

It also checks the first two copied reductions, with T₀=X and
Tᵢ₊₁=D(Tᵢ,Tᵢ):

    copied_reductions : Beta X T₁ ∧ Beta T₁ T₂.

The same root calculation repeats at every leaf, so this is not an artifact of
using the first spelling of the parameter. D is root-active at the head (the
J J loop survives arbitrary substitution), and residual marking of the pair
fields makes D cancellable in both arguments. A common reduct of D(a,b) and
D(a',b') therefore contains common reducts of the two fields. Also Ω is
outside the D-range: its only reduct has the one-self-application shape,
whereas every D-range reduct exposes the two-field pair below the J J head.

Now consider either possible proper-block term section through (X,X). Its
specialization M(X)=β X would satisfy, for every closed z, one of

    M(z) =β D(M(z), z),                 (first row),
    M(z) =β D(M(z), D(z,z)).           (second row).              (4)

The ordinary residual projection used in the A2 binary audit handles all
finite copies/reductions of X: if M(X)=β X, continue the conversion to Tᵢ
and project every surviving X-zero. Since no X descendant can supply a lambda
to an exterior redex, the open term M(z) is beta-equal to a finite D-tree with
leaves only X or z. This is an ordinary proof, not claimed as a new Lean
theorem here.

Evaluate (4) at z=Ω. Cancel D down the left branch of the finite D-tree. The
value must eventually be either Ω or X. The Ω case is impossible because Ω
is outside the D-range. In the X case, cancellability against X=βD(X,X)
forces the right argument to be X. For the first equation this says Ω=βX;
for the second it says D(Ω,Ω)=βX, which by the same two-field cancellation
again implies Ω=βX. Both are impossible. Thus neither proper block has a
term section through p, despite the explicit finite witness X ↔ D(X,X).

## 3. What the failed abstraction teaches

There is a limited positive replay lemma, but it has a concrete hypothesis
that the witness above violates. If a conversion is presented with disjoint
holes containing the complementary parameter, and every contracted redex in
the finite witness lies outside those holes (holes may only be copied, erased,
or carried as whole inert operands), then replacing the holes by a fresh free
z and replaying the same contractions yields a valid open equation. If the
original term is syntactically obtained by filling those holes with p_J, the
specialization at p_J recovers p_I. This is the usual hole-safe/noncrossing
criterion; it is an operational theorem, not a claim that arbitrary beta
conversion is parametric.

The D witness fails exactly at this point. To continue X to Tᵢ, the path must
enter the copied X nodes generated by the U U redex. Replacing those nodes by
an arbitrary z removes the redexes that produce the D skeleton. Keeping the
copies as D(z,z), or reducing them further, only creates a finite D-tree; the
Ω test above rules out (4). Thus “use more copies” and “reduce the parameter
farther first” do not repair the lifting implication.

## 4. Attempts and stopping point

1. **Direct witness abstraction.** Failed: beta conversion is not parametric in
   a substituted complementary term; redexes can cross or be generated by the
   term being abstracted. The hole-safe criterion is the exact extra premise.

2. **Lift after copies/reductions.** Failed on (3): X,T₁,T₂,… all provide
   arbitrarily many same-class reductions, while the D-tree/Ω argument
   excludes both section equations for every finite copied template.

3. **Use finite global count to force the lift.** Sharpened to (2): in any
   least-row finite nonsingleton counterexample there is a canonical section
   tuple c, and every p≠c is missed by every proper term section. This is a
   necessary obstruction on all noncentral solutions, but not an infinitude
   proof; frozen complementary systems may be infinite without extending to a
   full solution.

Stop here: the scoped lifting route is decisively blocked. The next useful
question is whether the finite-count hypothesis can produce infinitely many
**coupled** full tuples directly (without a section), perhaps by varying the
same recursive call in both rows. A local section/interpolation argument
cannot supply that step.

## Evidence and limits

- Required read order completed: research/problem.md, STATE.md,
  research/INDEX.md, research/registry.json, research/questions/Q001.md,
  and the supplied #149 swarm reports A2, LA and direct transport.
- Lean command (allowed slot, no build):

      python3.12 swarm/lean-slot.py \
        < hourly/20261226-2316/lifting/private.lean \
        > hourly/20261226-2316/lifting/private.log 2>&1

  Result: PASS, Lean 4.33.1 helper, no sorry; reported axioms are only
  propext and Quot.sound for fixed_pair and copied_reductions.
- SHA-256: private.lean
  7b186bb9d34297c541d1bc7b7ebc2b8f8b61d63266782d4923f4aebf9ebf03a4;
  private.log
  add66467eb76642857216fdcc8623c76db94ebc66acf1f1e494e9c3e08404771.
- No repository files, branches, builds, publication or external posts were
  changed. The ordinary D-tree section exclusion and the minimality theorem
  are research arguments, not formal proofs in this private slot.
