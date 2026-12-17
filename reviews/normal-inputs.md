# Review of normalization before substitution

17 December 2026 · [Proof](../notes/normal-inputs.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817027447) · codex/tlca-25-20261214 from a26d00f5560bb6756c8b520001590833b109c0ed. Reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Independent checks

* A review of the crossing rule obtained a second proof by marking the entire application as a binding constructor. Its two interpretations before and after firing commute with substitution and cannot act as a binder. Every internal step in the first reading therefore lifts to the marked syntax. In the second reading it replays in all retained copies. At a normal endpoint one needs the box on the inserted argument too. Without that box substitution could create new redexes. Erasing the readings gives the required reduction by firing nested marks first.
* A stronger claim that one can still reach the same terminal fails already at λx.Q x applied to D. Two independent checks found the obstruction to a bound of two. The second e of the inner Q can block the third D just after the third Q has acted. For the upper bound one must consider normalization beneath a blocked second binder, not only successful complete openings. With r free the result on the old branch cannot go past r I r.
* The review of whole fields required the common-reduct version of projection. It used only the existence of a finished open continuation, not literal reduction of every spelling to the original field. A choice in the specialized display persists through that continuation and cannot enter a closed payload from the outside. The crossing arguments use normality of **every** possible output while the address stays free.
* The substitution hypothesis was attacked by changing parameterization. The Church example keeps ordinary Church numerals on closed inputs and makes use of their open first successor. Thus normality at n and its syntactic successors is a genuine restriction. The last arity test for the spine guard leaves unbounded closed specialization of nonnormal operands unresolved.

## Reproduction

Use the pinned environment with one Lean thread.

```sh
python3.12 experiments/normal-inputs/trace.py | diff - results/normal-inputs/check.json
cd formal
python3.12 ../experiments/normal-inputs/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/normal-inputs/trace.py) dbe16c10318388e253e75800c611aad3e7d166b094f65cb67ef0d77ed36f1fc1
* [List](../experiments/earlier-releases/trace.py) fa4041bd3f64afab69a0ddbd438967ad827bc2225d0398e3690e31f1f70f0409
* [First driver](../experiments/certified-histories/trace.py) 4062d25874e7b8d8333b0a6f2f7629adbe569ea36c158bdfd07f42110a18aec1
* [Second driver](../experiments/history-cycles/trace.py) 3cc72e88dfae28b8bb726440aa2520020ddf90c380d0c9e15776489420ee9edf
* [Evaluator](../experiments/regular-separation/probe.py) d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
* [Independent checker](../experiments/fixed-descent/control.py) 1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
* [Results](../results/normal-inputs/check.json) ccf50683f1081f227c310f36704ff7703623dc3139d5feeb08d0ef02a981930e

Python 3.12.4 PASS. For the negative selector, 36 actual contractions including 13 to normalize Y, checked against fresh names. The script verifies the two fillings, exact normality of the function and the last opening. The additional Boolean calculation runs through 8,192 patterns of the old path after the first Q can act. The two sites guarding I and its result are grouped since both must allow the next Q. There are 7,936 one-choice bounds, 252 two-choice bounds, three with three choices and one repeated state. This checks the calculation in the reduced circuit. It does not independently establish the abstraction of arbitrary decorations to those patterns.

Lean 4.33.1 stdin PASS. Does a crossing at arbitrary depth survive projecting a normalizing path? Can one postpone a sequence of crossings after any common reduct and continue it to an arbitrary further completion? NormalInputs.across, postpone and Many.complete check these steps with the repository's T, sub, Par, Red and dev. Boxes use a free variable k, lifted under binders. Cross is structural with an option to cross any positive number of these applications, including simultaneous nested changes. NF checks all subterms and rules out any application of a literal binder. The key exact computation is Cross.full using devPlug. Axiom readback gives propext and Quot.sound only. Initial attempts needed explicit types, qualified constructors, polymorphism of NF under a binder and corrections to rewriting. The erasure interpretation, lifting of unboxed input paths, list arguments and gate bound are ordinary proofs. No new Lean file or library build.
