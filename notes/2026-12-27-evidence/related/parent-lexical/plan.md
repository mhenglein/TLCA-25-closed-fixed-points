# Which list binder paid for a packet?

26 December, session coordinator, main 2d6fe3160a8816a06a16f183d0a870122a509a89.
Private #150 comment 8104985902. Exact terms and all trials in
notes/resolution/heights.md and padded-minimum.md, old transfers of
weighted-trials §4 but without their admission restriction.

Question. Can a surviving lexical binder pay for every new packet while
the old rebase does not create that payment? If yes, force a permanent
old trajectory, rule it out by the existing key test, and use the count
reduction C027. Off-key coverage must hold for all fixed solutions. The
hidden-state counterexample in ordered-histories attaches arbitrary
ground word growth, but does not itself enlarge the number of specific
surviving ancestors of one lambda. Test the final letter first. Check
the deletion/substitution risk by Lean. Directly try an old comparison
where ancestry changes from absent to present. If necessary test the
same dependence on other prefix words and repeated charges. Stop on a
decisive counterexample or after five to eight unproductive attempts.

Attempt 1. Initially associate to each variable/binder/application all
strict lexical ancestors that are lambda nodes. Keep only the origin of
that node after rewriting. Insertion takes the argument root, discards
the variable and does not add a dependence to the new enclosing scope.
No dependency survives the elimination of its own binder. Transport
tags with their binder under renaming, duplication and scope extension.
At any endpoint this records those enclosing binders that were already
enclosing the chosen node in the original syntax and whose lineage was
retained. In particular at a lambda count only the names in its exterior.
Use the right internal M binder of the literal terminal P. It carries
the same old tags through any continuation, since its copies inside B
move as whole terms. A fresh packet produced under a list binder a
cannot have a literal M outside its lexical scope in the original field.

This needs two checks besides substitution. At an actual old comparison
T0=C[U] the history from A on U must at least match what is transferred
on B. And before the packet is selected its *own* a must be paid even on
the A side. Neither is free. Every closed lambda term has a presentation
by just S and K. At an exposed list binder descending from S or K the
binder must have been the last of the two or three consecutive binders.
Otherwise the next lambda is still visible, whereas a list body cannot
have an abstraction reduct. A last binder has no lexical lambda
descendant at all. No such input gives an automatic payment relative
to the exposed binder. Conversely a chain of hidden frames in an old
argument can gain a charge on B.

Test the latter at an arbitrary closed field constructor J, using
    L(u) = λa.a I u
    L0(u) = (λd a.a d u) I
    T = λw.L(w w)                  C = T T
    R = λs u.J(s s (L0(u)))        X = R R C.
Here J(-) may be the literal field, its input closed, or an arbitrary
application by the unary operator at any given key. The left arm
unrolls R and makes L0 into L. The right operand works only at C.
Both have U=R R (L C). History on the I in its first frame has no
dependency on a on A, and does have one on B. In n such projected
moves the first n frames can be generated with all dependencies on
the right and none on the left. Need not merely assume a loss bound
on a single frame. Conversely this does not prove that the *class*
has no comparison with the desired order. It even has such a
representative with respect to the displayed discrepancy alone,
by using L throughout R.

Lean question. Is deletion of a discharged name a confluent annotation,
and does this increase occur on a fixedness proof with its original
closed argument on both sides? Check a single bit of ancestry for a
specific distinguished binder, supporting copies under other binders,
and the actual comparison, including the length-n repeated version.

Delete.lean, SHA-256 87bd01a10ccd18d143ef47a1d7e6b1db263fecd69ebed2fd7d6456fc3f9dc9d7.
From formal/ at 2d6fe31, Lean 4.33.1 with -DwarningAsError=true -j1
on stdin. PASS after fixing implicit binders in Q, the optional lift
in fs, instantiation of the intermediate comparison and an induction
hypothesis in Chain.pre. No remaining errors, axioms propext and
Quot.sound. P.ordinary erases to actual parallel beta and tile gives
the labelled diamond. A label on a lambda mentions at most one
surrounding binding. At an actual supply, id on Option A forgets the
bound name, the new binder under more lambdas is kept by liftP, and a
copied argument is renamed without acquiring the ambient name. L0
contains an initial d tag on the a lambda to demonstrate discharge.
closed gives the two paths at arbitrary closed J and arbitrary n, same
erasure on the final argument, yet unequal labels for n positive.
The equality for each frame is also evident by unfolding frames.
The path test does not estimate the cost of a new charged print.

## Attempts 2-4. Intervals as alternative witnesses

The first old-field marker one might try is a literal constant
λv.λw.w whose two binders arrive related under a fresh print but are
supplied as disjoint subterms by P. The former relation can be lost
by an earlier spelling. Conversely an attempt to price the number
of changed earlier markers across just the old comparison encounters
the same hidden repetition as above. The next test uses a strictly
stronger conflict on one path into many successive old operands.

Question. Is the number of opposed interval choices on such a path
bounded by the size of the written fixedness proof? Three unit edges
can be grouped 12 or 23, mutually exclusive at one compatible endpoint.
A first idea (attempt 3) is to bound the number of changes by right
depth at U, since the width would have to remain visible there. Compare
late-intervals and split-degree on prior work under duplicated binders.
These warn that an interval may only be present in a different ordering
of the very same work, with copies of one pre-step. They show loss of
many cuts. For attempt 4 try to force actual opposed cuts simultaneously,
before and after a single rebase, on one arbitrary length reading to
the literal bottom in the unchanged normal list with all approvals.
If the construction requires a specially chosen enumeration, check
whether a positive finite comparison test of arbitrary total size can
avoid these opposed markers. Limit any conclusion to the actual readings
constructed, especially relative to the minimum. Verify the grouping by
explicit terms and a weighted control independent of the existence of
merger. Keep the unfiltered question distinct.
