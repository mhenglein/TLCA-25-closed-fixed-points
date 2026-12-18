# Review of late collisions

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827352283) · [Argument](../notes/late-arguments.md) · [Different operators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830847633) · branch `codex/tlca25-captured-arguments-20261217` in the revision containing this file, after [948e26ab](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/948e26ab15a802134c0261571bf9a6f724745a3d/notes/zero-heads.md). Main base b93cc680. Informal mathematics with separate finite tests and Lean checks.

## What could go wrong

* **Opposite calls can nest.** Using unchanged left tags after a right cut would discard dependence on the right free variable. The W lists keep this dependence. Phase 3 can contain a label below its h binder. The opposite pendings are closed, and their replacements contain no local names. Equal positions are ruled out by parsing the pending, irrespective of extra calls inside a label. The marked generation bound includes released and erased calls.
* **No matching of histories across β.** The two paths supply positions in one literal endpoint. The new cut uses a different, forward path to a normal form. Only an identification of free letters has to be lifted back along a path. Redex patterns do not depend on such an identification. The five-step counterexample to backwards alignment does not furnish this kind of renaming.
* **One source is a real condition.** Recoloring a normal form with two x's can use two unrelated labels, even when every individual filling is fixed. The identity L(X)=X on a single fixed X does not evaluate a mixed filling. Open stabilization with one source and closed constancy of a late power under a separate finite-range premise are distinct conclusions.
* **Delay at a free argument.** A test on just the closed numerals would not suffice. The inserted guards give normal templates at a variable. In C(b) every test reads the same input. It is the test index which advances as one goes right. In the recovery D(C(b)) each old test sees one extra successor. The last wipes out b regardless of its behavior. This detail is necessary for a literal restart after a development.
* **Limits of the computability argument.** A change of halting time changes the syntax of the input program. The specification is a total computable bound on all texts, required to be correct only under the indicated promise. On halting the finite-count variant also needs an operator of the chosen count. We have no such operator above one. The unconditional injection example uses G z=Ω z. The separate complete collision problem uses the [certified systems proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7eb71ed61b0afbcdc5c53d0781356755fc48c89d/notes/normal-programs.md) and its distinct family of solutions. Neither argument assumes a bound on how fast a printed term reaches a normal form.
* **Common fixed value.** Even on halting, eventual independence of s need not make the open power constant in x. Only closed fillings identify the initial argument of J with the default under J. Nor can the absence of s be inferred by testing closed states. The every-reduct property of the specific forest is used with a free s.

* **Further independent objections.** The application to arbitrary repeated x at *all* powers uses the symmetric common-k argument, not one-source recoloring. The raw-label transfer uses the inverse map on fixed points, not cancellation of a suffix. We made both implications explicit, and distinguished the closed coefficient of the supplied fixed value from the free-input coefficients of the open layout. No threshold or theorem changed.

## Reproduction

From the repository root with Python 3.12.5 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/late_check.py | diff -u results/captured-arguments/late.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.Probes FrontierResearch.Recurrence
python3.12 -B ../experiments/captured-arguments/late_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[De Bruijn test](../experiments/captured-arguments/late_check.py) · [output](../results/captured-arguments/late.json). The finite test instantiates (4) by a successor countdown or a never-success loop, using guarded syntax, rather than interpreting arbitrary machines. It checks the partial tests at free fuel, the literal linear normal forms and the change of suffix in ∇ X for m=1 through 4. The cutoff takes 28, 128, 320, 633 single steps in the chosen order. Two developments expose the unique Ω and only self-steps remain. Finishing the row after its initial development takes 33, 66, 99, 132 steps counting the final development as one round. An earlier leftmost attempt tried to normalize the decoded divergent term and exceeded the search budget. The test now checks a particular path, keeping Q I until the requested endpoint.

The endless case checks six initial powers. A separate finite forest with simple endpoints from the retained test checks the visible field at 24 stages and three normal wrappers. These computations do not test the kernel or the programming of the infinite lists.

[Lean stdin](../experiments/captured-arguments/late_lean.py) · 32 axiom reports, at most propext and Quot.sound. These are theorems on the repository syntax.

* With Pⱼ representing Tⱼ(q) Q and m the **last undecided index** (time m+1 in the note), the path lemmas assume the local test reductions, with quantification at the binder depths actually used. `prefixPath`, `cutoff`, `underBinder` and `lastStage` derive the finite open calculations. `recreate` and `restart` allow an arbitrary old suffix, producing a prescribed new one.
* `single` and `oneSource` locate the one original site before **all** fillings, by lifting a path through renaming and counting occurrences through arbitrary binders. `stabilizes` gives the equal-operator conclusion with the open power equation, fixed fillings and opposite reading supplied.
* The compilation of tests, two marked cuts, kernel arguments, injection, undecidability and full conjecture are outside the Lean checks. The experiments leave the formal project and publication freeze unchanged.

SHA-256 hashes follow.

```text
a7a1a4b50e04674693b96a2bbcad2454ca51b5f0b68478caa074a5fe16844d0d  late_check.py
8ccc20022b309de576805c82b0720635f0964802a4be0efb804d34d25347d053  late_lean.py
ced23c5e49e2b6e6edcbe2f9b5a7b07d1fd05740869978f8051815f1ec9a1f92  late.json
```
