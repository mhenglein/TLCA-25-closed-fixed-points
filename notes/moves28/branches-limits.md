# Genuine branches, arbitrary closed equality and loss of a mark

29 December 2026 · [Proof](branches.md) · [Review](../../reviews/moves28/branches.md)

## An erased signal

The [independent test](../../results/moves28/branches/Signal-archive.json) compared K I Ω and K I u. These expressions are related by replacing a literal Ω by u. They both reduce to I. Thus the existence of a marked occurrence does not imply that some mark is always visible after reduction.

The comparison used here starts from S q(⟨u,s⟩), which is equal to **u applied to two arguments** by the open first projection and the run calculation. The surviving u was already present on the left. A mark replacing a loop on the right is a different occurrence. A join exposes the left variable head and transport preserves that particular prefix. The size of this auxiliary join is immaterial. The decrease for the recursion is obtained directly from the list endpoints and removal of the literal wrappers.

## A consequence for equality of closed calls

Let R,S both use selectors. If R A(s) =β S A(t), the two terms have a common reduct r. A genuine reading requires a term **reducing to** k w where the operator and packet also separately reduce to k and w. A reduct of R A(s) reached after consuming the packet can fail this condition. The [branch theorem](branches.md) excludes a common source of genuine readings with distinct labels. It does not show that r is such a source.

Consider the open lifts R ⟨u,s⟩ and S ⟨u,t⟩. The two closed paths to r lift through insertion of Ω for u, giving open endpoints whose specializations both equal r. If one open endpoint could be obtained from the other by replacing some literal Ω subterms with u, `descend` would force equal labels. Specializing to the same term only says each endpoint is obtainable this way from r. It does not order them. For instance ⟨u,Ω⟩ and ⟨Ω,u⟩ both specialize to ⟨Ω,Ω⟩, yet neither arises from the other by the permitted replacements. This syntax example is not claimed to be a pair of run endpoints.

A finite total in [the selector family](twin.md) would still force equality of every supplied call with z. To exclude it, one can seek a constraint on all the lifted endpoints at a single common reduct or force a comparable pair by a different argument. A proof for this family alone would still leave arbitrary closed F to classify.
