# Review of finite tables and the depth test

18 December 2026 · [Investigation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829692809) · [Table](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831896898) · [Pointwise claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832101795) · [Complete histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832200121) · [Argument](../notes/repeated-arguments.md). Branch `codex/tlca25-captured-arguments-20261217` after [8f7e66c6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/8f7e66c646e2889daca029941fc27329f0c47af6), main base b93cc680. The proofs are informal except for the auxiliary Lean results specified below.

## What was challenged

1. A direct reuse of the [retained-argument theorem](../notes/retained-arguments.md) on the diagonal would settle the problem. The two hidden operands after K and K′ differ. A program using the one shared visible field cannot give the off-diagonal pair in the open lifting equation. Failure at that one presentation by itself would leave every alternative lifting open. The table example goes further. There is no alternative closed function into all power images through the two chosen solutions.
2. The proof uses no inference from equality after all closed applications to β-equality. At Xᵢ, separation is on **actual origins** with unequal colours through the [ordered projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions). A fixed class need not have a cheap representative for the directed test. Crediting the reverse comparison instead would release the wrong names. The charges at infinitely many indices require the open decoder on a completed numeral. Decoding the entire variable syntax Xᵢ *after* the binder and taking the maximum cost over all i is unjustified.
3. An independent challenge to §5 asked whether the existing wrappers might disappear when an application in a payload is erased. The complete-block equations and the damaged-tail induction make the distinction explicit. Each existing **whole wrapper** moves exactly once. No such claim is made for a mark inside a field. A second reading confirmed that distinction. The levels determine the number of instructions of each colour with multiplicity. One does not pair origins by running a projection backwards. The one extra occurrence gives an inequality even if more i tokens appear by changing other fields.
4. At a closed zero c the masked program may be stuck. One cannot simply assume an intact program because a binder was reached. The [extra inspection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/closed-images.md#3-checking-the-normal-program-before-use) is used at pending stops and the first damaged operator. The controls below fail if that inspection is removed. A cut can also hit a strict subterm of Ω. If a mark survives in literal b(j), a closed reduct of c must occur there. If all marks disappear, replay with the original data. Both alternatives are necessary. The exceptions Ω and b(j) in (1) are intentional.
5. The count in §7 is of actual β-classes with complete β-histories, even for T without any effective presentation. It uses the graph of **all** agreements of leaf data in T. Adding an equation between a zero and Xᵢ would violate the hypothesis, since Xᵢ has a binder reduct. In the all-tables construction any pair of b's may merge p and all the names. For the two-element example use just the indicated edge. The proof at this checkpoint does not settle the fibre containing p.
6. For arbitrary leaf data, replacing finitely many tests with infinitely many tests in a cover argument is invalid. The single c.e. predicate for the union of names is essential. A challenge to the computable-transversal argument correctly ruled out filtering an arbitrary list for first appearances using positive equality tests. Instead §6 uses a single self-referential term defined **before** choosing the indices. Any first collision gives the program two incompatible instructions at a prescribed pair of numerals, so there is never a collision. The β searches for indices then terminate under the whole-range promise. This step is needed only in §8, not in (1).
7. The construction still has closed injections at all least periods. The obstruction removed is the hope that arbitrary finite interpolation or an exact finite count inside a selected inert class alone would supply a program into fixed values or a global count. The next question is [the fibre at the tagged centre](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832336015), where arbitrary release leaves obstruct this argument.

## Reproduction

Use Python 3.12.5 and Lean 4.33.1. From the repository root run

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/repeated_check.py | diff -u results/captured-arguments/repeated.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.Directed.Project FrontierResearch.Directed.Delay
python3.12 -B ../experiments/captured-arguments/repeated_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Finite controls](../experiments/captured-arguments/repeated_check.py) and [output](../results/captured-arguments/repeated.json).

* The syntax is de Bruijn. For 26 tables there are 90 assignments, 356 front and 90 back blocks including the template paths. The test follows the actual five and three contractions, checks successor normalization, decodes 446 packets and compares terms after closing the local binder. The two normal printers use finite cells on the literal identity-stack indices. This verifies the exterior computation, not the self-referential list or cost of installing it.
* Seven accumulations with Scott indices up to 34 check the exact packet at the first binder with a mock one-step decoder. The two hidden operands in §1 have only identity steps and are distinct.
* A closure machine retains the original syntax path of each demanded node. At 51 stored stops for three small guarded programs, replace **all** unvisited parts with a neutral letter and read back the resulting binder. The intended packet is recovered. There are 75,478 demanded positions counted over these stops. At all nine final prefix boundaries every node of the old program is visited. In each of nine controls without U a change survives. No claim about arbitrary guard text follows from the sample.

[Lean stdin](../experiments/captured-arguments/repeated_lean.py) gives eleven axiom reports, at most propext, Classical.choice and Quot.sound.

* `uniform`, `sync`, `towers` use actual open reductions, parallel substitution and common round budgets. `strip`, `releaseStep`, `separate` use the repository's directed comparisons. They require the local charged crossings and the release certificate or immediate descent. They do not assume a finite palette or bounded release length.
* `selectChild`, `depth`, `escape` test the finite-cover proof with exceptions, a single predicate for all names and ambient equations represented by successful offers. They require the inspection, cover selection and child charge, with the whole-range obstruction a separate input to `escape`.
* `pointwise` and `atAll` derive §5's numerical conclusion from the multiplicity and old-field alternatives of `Pairing`. Each left occurrence has its own possible successor. Preservation of a single preferred child would not suffice. No computation of colour equality is required. The lists in this check are positions in one comparison with a Boolean predicate of belonging to one mathematical colour.
* The actual list projection, inspection with masks, choice and waiting constructions, graph, dark equivalence and transfer of the unlisted injections remain ordinary mathematics. The Lean checks test consequences under the stated interfaces. They create no library files.

SHA-256 hashes follow.

```text
2ceca9da09761f44118d899ea7ab14ef9f1c8947c7b1f32796f40dac8508ec97  repeated_check.py
a3f18c3585ea44b563680e43743b28a410c3bd98839d23723d08bc2f52ddd6a1  repeated_lean.py
b44b185f325c1ca1579527558b2621da6f8e6b4f58a809fc645071c6a8892ece  repeated.json
```
