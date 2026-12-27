# X2 / S26-2040 | conditional review

Given a closed F with exactly three closed fixed classes modulo beta, exhaustively represented by A,B,D, does that data suffice for a uniform closed H whose fixed set is a singleton at every closed c unequal to K and contains two distinct classes at K?

Route: audit the two-row selector and then the actual equality tester with all three parameters. For each, prove closure and coverage of arbitrary fixed inputs, count the resulting classes at both sorts of keys, and check the C027 spectrum implication. First falsification: use a beta-expanded K and inspect the reverse singleton for a non-K key, including unsolvables. Remove the assumption that a positive equality witness can itself choose or collapse the remaining classes uniformly while excluding all extra fixed points. No existence of F is claimed.

## First assessment before consulting other verdicts

The direct selector needs an all-input exclusion (third letter and outside). A detached tester on a pair with F as first coordinate cannot eliminate a letter, since each admitted first coordinate has a fixed continuation. A positive cover as in the archived exceptional-row note can leave TWO letters at K and still give the full spectrum for an exhaustive triple. With a proper cover of size two, use a variable row admitting the third letter on any prescribed finite set of prefix histories. Full trees of depth n realize [2^n,3^n] by pruning one potential third child at a time at the last level and induction. This yields counts, not by itself the exceptional family. A singleton cover still gives H. Check whether this improvement or a further reduction already occurs nearby, and test the single-tester feedback risk.
