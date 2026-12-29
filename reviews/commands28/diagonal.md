# J28 diagonal attack — independent result

28 December 2026 · [question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145136721) · [S28 program](../../notes/descent28/two.md) · checked at
`985df09ef2076c06ef981e93a3d441f71cff5f11` (descendant of the requested
`0a6150eb4a42a319a9fdc12347564047fb71721c`).  This is a read-only independent
investigation.  The exact commands and outputs are in [checks](checks.md).

## Verdict

**No forced merger found.**  I found no closed term `Z` with a finite proof of
`Q A Z =β Z` that is independent of the later assignment and is forced to be
assigned to the opposite one of `A` and `B`.  Five routes stop at
the same circularity.

* the example of an independent proof supplies no reason that its label must be wrong.
* a term that waits for its own proof can avoid the contradiction by never
  obtaining that proof.
* the simultaneous waits considered here supply no independent first proof event.
* numerical recursion gives a program fixed point. A fixed finite proof record is a separate demand.
* a proof-search interpreter does not give the beta checker a reflection or
  quotation principle for a later assignment.

This is **UNKNOWN for the universal question**.  It only rules out the tested
diagonal templates as currently specified.

## Target reduction

Assume `A ≠β B` and let `p` be a total computable assignment on finite records
proving `Q A v =β v`.  If a valid record for a fixed `v` is sent to the wrong
label, the installed link duplicates one of the permanent links and directly
gives `A =β B`.  The only branch that can evade this is that `p` labels every
record consistently with the actual class.  A successful diagonal must therefore
produce a valid record whose actual class is the opposite of `p`'s answer, not
merely a term that would do so after seeing that answer.

## Route 1 — independent Curry witness (tested)

Take `F := Q A` and `Z := point F`.  `pointFixed F` is a genuine finite beta
proof of `F Z =β Z`, and it does not inspect `p`.  The row calculation gives
`Z =β A ∨ Z =β B`. The assignment can return the corresponding label.  There
is no contradiction in the branch where it does so.  Lean confirms precisely
this weak conclusion (`curryWitness` and `noDiagonalFromWitness` in
[checks](checks.md)).  The proof of a fixed term is not itself a proof that the term is
in the opposite class.

## Route 2 — wait for the proof, then return the opposite

Define a closed waiting term `W` that dovetails finite records until it sees a
record `π : Q A W =β W`, asks `p(π)`, and then returns the opposite command.
If `W` had such a record, the search would terminate. For the first such record the returned opposite command would conflict with its assigned label.  If `p` is
wrong, the installed record already gives `A =β B`.  Thus the construction only
shows that a separating, correctly assigning rule would leave `W` without a finite fixedness proof.  It does not produce the requested genuine proof.  This is the
standard “wait” trap in the issue comment.

## Route 3 — simultaneous self-applications

Use two waiting terms `W₀,W₁`, each returning the opposite label after seeing a
proof for itself or the other term.  A nonempty enumeration of records has a first event.  If that event depends on the other wait, the dependency cycle has no
first event. If a wait has an independent event, the construction reduces to
Route 2.  Adding the Curry witness supplies one seed, but then that seed can be
labelled correctly (Route 1), and the other branch has no independent proof.
Simultaneous recursion creates syntax for the two terms. It does not create a
finite beta certificate for either waiting branch.

## Route 4 — parameter recursion and proof templates

For a proposed index `e`, one can write a program that computes a candidate
proof template and asks `p` which output to emit.  The desired diagonal has the
record-level equation

```text
π = π_A(e)  if p(π) = B,
π = π_B(e)  if p(π) = A.
```

Kleene's recursion theorem supplies an `e` whose *partial program behaviour*
agrees with the compiled program.  It does not supply a numerical fixed point
of this arbitrary total map on finite records, nor does it make the proof
checker identify `π` with one of those templates.  The two candidate templates
can both be classified correctly, so the Boolean equation need not have a
solution.  Treating the recursion-theorem index as the proof record would be a
new assumption about the compiler.

## Route 5 — provability, interpreters, and the real compiler

Internalizing “there exists a finite proof” as a lambda program only gives a
c.e. search.  On the no-proof branch it runs forever; it does not certify the
opposite class.  An interpreter can execute `p` on an encoded candidate, but
the S28 checker validates a literal finite de Bruijn syntax and a finite list
of beta contractions.  It does not execute a later proof-producing program or
reflect the assignment into that certificate.  The numerical syntax totalizer
used by the real compiler yields finite endpoint texts even for a nonhalting
machine, but the missing step remains a fixed point in the *finite proof
record*, not in the endpoint program.  No such bridge is present in the
current compiler assumptions.

## Consequence and next decisive test

The attempted universal contradiction remains open.  To advance it, one needs
one of the following genuinely new ingredients:

1. an effective-inseparability theorem for the two c.e. languages of finite
   `Q A` fixedness records, explicitly tied to the actual compiler.
2. a concrete total assignment rule and a proof that it separates every valid
   record.
3. a compiler-level theorem that turns program-index recursion into equality
   of a literal finite proof record.

Until then, “the diagonal waits for a proof and returns the opposite” can only show that this particular wait has no fixedness certificate if the labels stay apart.
