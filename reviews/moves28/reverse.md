# Review of the varying-program test

29 December 2026 · [Proof](../../notes/moves28/reverse.md) · [Limits](../../notes/moves28/reverse-limits.md) · [Replay](../../notes/moves28/reverse-replay.md)

The [first review](../../results/moves28/reverse/Reverse-archive.json) checked the role of the two flags. On the left `pending` uses either flag. On the right `take` is a false-mode program with a closed selector. The separate proposed counterexample in the preliminary note is **rejected**. Its open left side retains four arguments and cannot be the three-argument target. The [calculation](../../notes/moves28/reverse-limits.md) takes precedence over that verdict. Equating the programs would require matching h with g and z with a in the argument order of `run`.

The [second review](../../results/moves28/reverse/ReverseRead-archive.json) checked the source hash, the independent existential choices and the absence of a common program hypothesis or any test of p(A(s)). The comments on a hypothetical proof using pointwise factorization are superseded by the direct one-probe argument. Neither of the two-probe hypotheses follows here from a single packet equation.

The parent traced the calls from `test` to `single`. The conversion at p(M) is used before selecting a common reduct. Every list descent from there uses actual reductions from k B and R M. The old term on the varying side is always exactly k B. No cost bound is transported across the initial conversion. `escape` is one-sided and conditional on rigidity and the representative with the two required alternatives. It is not a classification of all open interpolations.

Verdict for Switchback3 under its stated premises **PASS**. The unrestricted interpolation question is open.
