# LX blind checkpoint, 2026-12-26, attempt 1

Base 779e9762f19ac47d5ebc4315a6453ad8c396325a. No LA/LB work consulted.

Suppose closed F has exactly the distinct closed beta classes represented by L = (a_0,...,a_{k-1}), k >= 2. Can we force a new closed solution by contradicting each possible identification?

Route. Build a self-coded closed waiter t. On its own literal code, enumerate finite conversions t = a_i fairly. At the first success return a_{(i+1) mod k}. Two successes for different indices are impossible by transitivity. Even one is impossible by correctness of the return and separation. This implements only positive search. Now prove F t = t on the necessarily silent branch by a *finite* conversion. Coverage then forces a success, contradiction. Lists of length three must use a derangement, not a swap fixing the third entry.

First falsification. With three separated fixed points and F a constructor guarding a recursive argument, a bare silent search has no head normal form while F t does. Test whether a finite guarded prefix or an open recursion equation can repair this, including when all canonical choices collapse (C022) and each solution generates every closed term (C006).

Premise to remove. Silence does not provide any beta equation. Find a finite fixedness certificate compatible with every possible positive exit, or isolate why this synchronization cannot be assumed. No inequality oracle, extensional equality or on-line quotation.

## First verdict before peer work

The silent bare waiter and every fixed finite constructor prefix fail on C022, whose outputs expose a box. Its canonical law cannot rescue a switch avoiding the canonical class. The old waiting/default obstruction is already recorded in notes/astra-dec21/stopped.md §2 and notes/resolution/default-histories.md. Do not retry those variants.

New falsifier, attempt 2. At every silent stage unfold a literal guard with an unbounded counter. On C022, do exact common reduct comparisons descend past every guard even if the bounded tests themselves reduce under lambdas? Pending versus pending would give equality after replacing the final argument with K. Exposed versus exposed should shorten by C021 unless a listed endpoint occurs. Exclude these using the diagonal at the canonical member. Test the exact implication in Lean using Canonical and Shorten. Try a root-active, universally generating guard as a separate stress control.
