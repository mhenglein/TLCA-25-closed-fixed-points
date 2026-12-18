# Review of occurrences in the parameter list

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7843041006) · [Argument](../notes/parameter-residues.md) · base 9a97649ee3316fe7a803dc81ae66d794c4f36170 on `codex/tlca-25-20261214`

The target of this attempt was an operator with two classes distinguished by how often a parameter is used. The negative result is for the direct calls in §3. The finite count hypothesis forces each into some printed class. Only when all prints agree does this force all those calls to agree. No assumption of separation is used to get the upper bound one in the first control or the lower bound ℵ₀ in the other.

## Dependency checks

* An independent reader checked the last-argument descent, including arbitrary reductions before the last head step. A separate check of the untagged version required keeping the smaller common reduct open. The specialization to the initial state is used only to rule out a raw match. The range argument on (3) uses the actual closed family λt a.Zₐ(t a). Its common answer can differ from the common answer in the variation of (4).
* [A139](../notes/fixed-traces.md) supplies the second position and the variation at an unlisted point. In [Guarded arguments](../notes/guarded-arguments.md) the ends are closed, excluding a match with an argument needing a variable. Here the ends can use the same a. The additional variable r in the second position under the half binders is needed.
* A route reviewer required indexing by the path to a reduct. At a printed input identical syntax can have the old slot in different places, as with the two expansions of the same diagonal. A labelled join preserves all finite choices. Push existing colours forward and allow unrestricted new colours only at the new starting reduct. In the upper bound the two advanced halves agree as unlabelled syntax. Their individual weights must be carried separately. The closed-half assumption applies in §5.
* A reader of the controls checked the distinction between **every** reduct carrying the tag and **cofinal** presentations bounding the binder length. The generators in the second control need formal p,q in the raw outputs. The finite-language memory test uses prefixes of different lengths, including zero.

## Replay

Run at the repository root. No random choices, network requests or third-party Python dependencies are involved.

```sh
python3.12 -B experiments/parameter-residues/trace.py | diff -u experiments/parameter-residues/expected.txt -
export LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/parameter-residues/trace.py --stdin | lake env lean --stdin
```

The [trace](../experiments/parameter-residues/trace.py) has SHA-256 `39a12322b34f71123afabb2edebe285479864a15577e73a37c3d0ec3848913a4`. It imports the [de Bruijn replay](../experiments/regular-separation/probe.py) and [fresh-name checker](../experiments/fixed-descent/control.py) at the base above. Each contraction has to agree in both. An initial expected length of four for o I I V V p q b was too long. Church zero selects I in two steps and I consumes V in one, so the fourth step already opens V V. The corrected run in Python 3.12.4 matched the [expected output](../experiments/parameter-residues/expected.txt) exactly. It checks d=1,2 in the second control, six front or back print entries at zero, all 127 stack words of length at most six, four displayed levels on the binary old tree and every rotor colouring through size four. Total 6,203 contractions. It does not run the first control's self-reference or decide any equality by timeout.

Lean 4.33.1 on stdin checks transport through a finite composition given the child commutations, preservation of a bit reading under that composition, and the lower bound on memory given the stack answers. PASS. The first two declarations list propext and the last lists no axioms. This is separate from the ordinary proofs of the λ assumptions, path transport, cofinality and counts.

[TLCA 25](../research/problem.md) stays open. The test missing for an interpreted field is at the open half binder before execution of a normal instruction.
