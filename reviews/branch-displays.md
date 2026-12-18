# Review of the two-child comparison

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7852767366) · [Note](../notes/branch-displays.md) · [Replay](../experiments/branch-displays/replay.py)

Base 83d329f1d45e66bb46173ab0fc261d3b3f475018 on codex/tlca-25-20261214. The lambda arguments are ordinary proofs. The two cost bounds follow under the displayed assumptions, with no claim that a finite count above one meets or violates them.

## Independent challenges

* One reader checked the simultaneous endpoint projection, including partially supplied generators and a register reduced before insertion. The advancing argument and the tag have to be taken **at** the d supply. The final guard stops have 7,8,7,6 arguments. Only the ordinary left generator pays the birth price. The reader pointed out that requiring literal J inside a normal Scott raw would make the proposed installation problematic. The final version uses (1) by reduction only for the width bound. The initial pair comparison in §4 carries *both* of its prices onward.
* Another checked the weighted descent first without width, then the combined proof. A prepared child may be in position before its payload guard fires. The claim that every such payload was a forward reduct of the raw back expression was too strong. In the emptiness argument use conversion and confluence, as now written. The guard was never needed on the left of the timed projection. The same reader suggested the growing example in §5. A one-step comparison can be repeated with new reverse prices even though no constant reverse cap works to arbitrary depth.
* An independent analysis of the stream test gave the asymmetric shifts and the obstruction to exact synchrony when they differ. A second reading checked the guarded exponent, the single-ray minimum and the order of the deferred computation. The final statement specifies the local height in (9) and excludes the decoded seed from the information available to a proposed bound.

The finite tests of delay and of the stream were separate. The actual Scott proof uses no tagged-list terminal, display classifier or decision procedure for β. The stream test needs the earlier two-pass terminal, normalization projection, head reading and effective installation. At no point was a certificate authorizing its seed obtained.

## Executed checks

Python 3.12.4, no randomness. From the repository root run

```sh
python3.12 -B experiments/branch-displays/replay.py
```

* PASS on 18 instances of the actual Scott half, including a divergent tag, c from 0 through 2 and delays 1,2,6. The de Bruijn and named contractions agree on 54 paid steps and 108 further supplies and guard steps. The tail control exposed 36 intended child spines. These checks cover the displayed paths only.
* PASS on 491,520 price paths with 416,416 admissible prefixes and 1,080,642 hypothetical cheaper raw matches. These are small integer inequalities, independent of existence of any β-join.
* PASS on 1,440 exit cases by a separate optimization over stop or both children, with explicit lists of exponents. There were 396 equal-advance cases with every exit at n. In 1,026 cases there was slack permitting other exit depths. This checks the optimization assuming the reduction costs, without constructing a large printer.

The Lean question was whether the abstract one-step alternative and minimum in §4 imply **both** inequalities at every permitted walk, including when one weight is zero. With the pinned environment and one thread run from `formal/`

```sh
python3.12 -B ../experiments/branch-displays/replay.py --stdin | lake env lean --stdin
```

PASS on Lean 4.33.1. `BranchPrices.bound` reports only `propext`, `Classical.choice` and `Quot.sound`. Here seen is the surviving comparison at a given offset, edge is a join with a chosen child, and raw is the comparison at an entry. Read the existential remaining budget as A+P−rn. The formal argument assumes the initial comparison, the local motion and either match, and minimality. It does not construct the actual calls or prove the reduction or coverage arguments.

The relevant file hashes are

```
d49c7033c71265d822165d9d18776648b46aa99c04a2d19f90b31f65020437f4  notes/branch-displays.md
180cbcc09bbeefa9e3e2465839d0012ad9f44d3ccdf1352be106f9f8b46c7943  experiments/branch-displays/replay.py
```

The exact revision and the clean reproduction outcome are recorded on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150). No library, paper or PDF build was needed.
