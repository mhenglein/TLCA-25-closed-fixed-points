# Checks on the periodic map into zeros

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748162627) · [Argument](../notes/periodic-codes.md)

**Status.** Ordinary proof. The two classes cover the fixed part of the specified union. The third family injects all closed β-classes and establishes an infinite unrestricted count for this very operator. The open cubic law alone gives a retraction onto cycles, without making each such cycle a singleton. There is no inference from a count of chosen fixed point combinators to a count of solutions.

**Independent checks.** Read-only proof reviewers considered the following failure modes.

* In the first version it was necessary to add the comparison of H with every operator pending one argument. A join between a pending term and an exposed layer would otherwise bypass the separation. Compare application endpoints by D and binder endpoints by opening one name. The one-step operator reducts must be forward reducts, since conversion alone does not preserve the size bound.
* The arity comparison was checked at n=0 and at both bare halves which could meet variable heads. The last free variable on the side with the repeated unchanged call suffices throughout. No dependence condition on updates in (1) is being assumed.
* The printer review required a literal parameter b b for the list and guarded returns at every binder step. In particular a guard which delivered another computation after consuming π would need further stop cases. The identity case at the selector gives a smaller *actual* join. A final read-through of §§1–5 found no further gap. The use of the ordered leaves includes coincident syntax with different purported colors.

**Syntax tests.** Run `python3.12 -B experiments/periodic-codes/trace.py`. The [program](../experiments/periodic-codes/trace.py) reuses the [literal list with four identity parameters](../experiments/guarded-arguments/trace.py), and [independent named and de Bruijn contractions](../experiments/regular-separation/probe.py). The [fixture](../results/periodic-codes/trace.json) has SHA-256 `c38550a8c69e8f2312ad935cc0bd8d8008b6be6ed4da9d4f955a10885118e6ef`.

The 232 contractions test H,F,K at a free name for both the literal list and a small pairing label. With the pairing label they also check the first two partial applications of each permutation and eight fully supplied calls, including Ω and Ω K. The guard tests unroll selected branches for arities zero through four with 45 returns, including the syntactic cleanup under binders and the actual update without cleanup. They test the address prefix, copying, erasure and a recursive argument used as data. This does not test the self-referential syntax checker, the unbounded compiler or the full descent.

**Lean probe.** Single worker Lean 4.33.1 through stdin, `import Init`. Does the final inference need distinct syntax or transitivity of bounded joins? For presentations V with colors in C and arbitrary relation j indexed by natural numbers, let Cert n have constructors for a j m leaf with m < n and for two subcertificates with a matching-color link between them. Assume every j n gives matching colors or Cert n. Then every j n gives matching colors. Strong induction on n followed by structural induction on Cert checked as `Colors.agree` without axioms. The syntax and the extraction hypotheses were not formalized here.

**Remaining gap.** For a positive example one needs to control every presentation of a fixed answer, even an entirely new way of returning the recursive call. To exclude finite counts one needs a reason that some such escape remains for *every* operator with two fixed classes.
