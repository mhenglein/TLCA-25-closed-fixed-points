# Independent test of the closed injection

[Current review](absence.md) · [Proof](../../notes/commands28/absence.md) · [Replay](../../notes/commands28/absence-replay.md)

The prefix through Call.off is MoreRoom. Appending the independent finite inference gives OtherRead. The initial proof script had an unsupported by_contra tactic, also reproduced in Splinter on an earlier implication. The corrected auxiliary statement uses Classical.byContradiction. The final MissingTag suffix strengthens it to the existence of an endpoint with no free-left witness. Precisely, Call.required gives some hard endpoint, not hardness of every one in that class. Call.hard on its own has the local premise. Call.peel is a statement starting at the chosen W pair. A general left arm from the raw endpoint need only contain a jointly instantiable step. It need not literally contain either half. Paths below refer to extracted inputs.

## Working records

# Trap28 hostile review

## Question

Does the stronger non-effective single-missed-tag result in the `Trap28`
suffix hold with the stated semantic quantifiers? In particular, check the
gate, projection through arbitrary parallel rounds, early stopping under
binders, substitution eligibility, raw hit search, `zeroMiss`, wrapper
injection, and the finite contrapositive.

## First falsifiers

1. A free root might become eligible after a child reduction because the
   substitution is not preserved by `Gate.keep`.
2. `MeterProject.project` might stop at a binder before carrying the source
   endpoint, or project only the chosen path rather than every round.
3. `Hit` might fail beta saturation, so `argumentSearch`/`zeroMiss` would not
   produce a class-wide miss.
4. `build F g` might preserve fixedness but not β-injectivity.
5. The finite corollary might overread `not easy` as a statement about every
   arbitrary fixedness diagram rather than only a comparison with a free left
   arm.

## Checks

Run the pinned `MoreRoom.src` through Lean stdin with one thread,
`-DwarningAsError=true`, and `-j1`. Then append and independently replay the
finite contrapositive `not Infinite F -> every tag has an End endpoint in the
class of X F t`. Record the exact source hash, output hash, and whether any
semantic qualification remains.

## Stop

Stop at a counterexample, a failed readback, or a clear conditional verdict;
do not modify the repository or publish anything.

---

# Trap28 hostile review: verdict

## Result

**PASS, with one semantic qualification.** The Trap28 suffix is internally
consistent under its explicit Frame interface. The requested stdin replay
compiled with no errors or warnings under the pinned source. I found no
incorrect hidden assumption in the gate, projection, early-stop,
substitution, raw-hit, zeroMiss, or injection steps.

The result is not a theorem for arbitrary closed F: the conclusion
off requires a Frame F (End c). The source proves that interface for the
literal classifier (plain) and its rigid omega coat (rigid), but not for an
arbitrary operator with no C021 projection.

## Gate and descendant quantifiers

The semantic gate is

~~~text
Paired(m,n) := exists sigma,
  Beta (sub sigma m) target.half and Beta (sub sigma n) target.half
Gate false m n := not Paired(m,n).
~~~

This is the stated “some closing substitution makes both children equivalent
to the protected W(t),” not a syntactic equality test. Gate.rename,
Gate.subst, and especially Gate.keep prove preservation under arbitrary
renaming, substitution, and parallel child reductions. Pulse.diamond and
strip then commute an arbitrary round with an independent reduction.

For W(F,m) and W(F,n) with both m =beta t and n =beta t, toll forces
the root level to be paid. It uses changed to transport the tag conversion
through W and onClosed to show that a closing substitution cannot change the
closed wrapper. Thus independently reduced descendants are covered; the
proof does not silently assume identical literal children.

## Projection and early stop

MeterProject.project takes any Compare i path through the classifier
body, including reductions below binders. stopBudget factors a round path
into either a visible tail or a pending binder. In the pending case the
recursive call is on a strictly smaller nodes measure; the selected source
is retained in Source and Stored. stageStep, itemStep, and tailStep cover
the visible, pending, item, and tail cases. The final descend is well-founded
on nodes.

The plain and rigid frame proofs supply both required endpoints:

~~~text
stop   : F y cannot reduce to W(F,t) W(F,u)
project: Compare i (F x) (F y) -> Compare i x z,
         with z = y or z in End(c).
~~~

rigid first strips the omega coat using omegaLeft/omegaRight, then delegates
to plain. This is the exact place where the C021 projection hypothesis enters;
it cannot be generalized to an arbitrary F from this file.

## Hit search and zero diagonal

The raw endpoint predicate is

~~~text
Hit(F,B,t) := exists y, B y and Beta (X(F,t)) y.
~~~

hitSearch searches both entry and twice endpoints through finite classifier
certificates. hitSat proves beta saturation in the tag. Hence argumentSearch
is eligible to search exists x, Hit(F,B,g x), and room can apply
ZeroReturn.Search.zeroMiss after adding the binder-avoidance test. The output
is a closed zero g with

~~~text
forall x, not Hit(F,B,g x).
~~~

No effective grant rule is assumed here; the construction uses classical
choice exactly where the axiom readback reports it.

build(F,g) x has a reduction to X(F,g x), so every build(F,g) x is fixed.
localIff converts the absence of Hit into the required local exclusion.
roomMap obtains beta-injectivity from distinct and
ZeroReturn.Sequence.cancelBoth; many then gives infinitely many pairwise
beta-inequivalent fixed classes outside B.

## Independently checked finite corollary

I appended and replayed the following statement against the full source:

~~~text
theorem finiteHitCorollary (f : Frame F (End c)) (fin : not Infinite F) :
    forall t, exists y, End c y and Beta (X F t) y
~~~

It compiled. The proof is exactly the contrapositive of off: a missed tag
would yield Outside F (End c) q, and many would contradict finiteness.
This confirms the finite-row implication without relying only on the named
theorem's intended reading.

The correct stronger interpretation is:

* for every tag in a finite F satisfying the Frame interface, some endpoint
  lies in the X(F,t) beta-class;
* hard says that endpoint has no zero-round/free-left easy comparison;
* for a general finite comparison diagram, peel exposes a paid root whose
  two children are W(F,m), W(F,n) with m,n =beta t, and lowers the
  comparison index.

It should not be paraphrased as a global finite-count/dichotomy theorem, or as
an assertion about every arbitrary fixedness path without first translating
that path into the Compare/Frame hypotheses.

## Evidence

The source hash matches the requested value:

~~~text
MoreRoom.src  620bf1098f9dc74104ec67197b17c25ef9893d987fa03562221fac7453c72fc3
MoreRoom.log  275b0607e7be8af0fd2155f711282c7516c64b5f1ae67b77e9e62b05334f957c
plan.md       7885473040c9180cceb6a473bae2f45a00b9d9c702e278a35a938e66c83f38d1
corollary.append
              28a555a9feb3a80b38404a53029f9a17cf61641d8cd34a3c9e7ada9db698aee1
~~~

The final corollary replay used LEAN_NUM_THREADS=1,
-DwarningAsError=true, and -j1, and exited 0. No repository, GitHub,
branch, or public file was changed.
