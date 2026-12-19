# Independent coverage check at size 13

19 December 2026 · [#169](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/169) · base `4d725effc4f3fd9dad91b8aa456a972ed5e3eb7b`

The [coverage check](coverage.py) counts prefix completions by pending child slots, without splitting the size between subtrees. At a function slot a normal term cannot start with a binder. Each other slot permits a binder. A variable has exactly as many choices as the current depth. An application appends two slots, with the function filled first. This gives a separate count of both populations.

The check validates scope and size, excludes duplicate raw terms and compares normal forms as actual trees across three enumerations. **580,466 closed terms = 138,606 normal + 441,860 non-normal.** These checks cover the population. They do not prove each classifier sound.

## Alternative order of tests on the normal terms

Take the operator audit first, then the later tests in need.py, then the template, then the original census on just the 34 left. This reuses existing predicates in a different order. It does not independently reprove those predicates.

| First successful route | Count |
| --- | ---: |
| Constant or erasure at power 2 or 3 | 35,168 + 1,918 + 160 |
| Head, safe or active arguments | 54,134 + 33,306 + 11,687 |
| Later tests | 1,758 |
| Template | 441 |
| T-EVAL | 25 |
| K-INCL or VCALL | 3 + 2 |
| Manual | 4 |

The four residuals are entries 20 and 27 ([normalization of iterates](../../notes/iterate-normalization.md)), 50 ([need, §5](../../notes/need-of-z.md)) and 87 ([five erasing calls, row 1](../../notes/five-erasing-calls.md)). The first two passed 19 bounded checks and the last passed the block replay. Those checks do not establish the infinite inductions. For 50 the five head calculations passed. The diagnostic confirms BT under need, but does not establish need. In §5 the implication from persistence in Bₙ to persistence in Gₙ uses confluence. If a reduct of Gₙ lost w, a common reduct with Bₙ could not recover the free variable. In the divergent case the final Dₖ₋₁ is untouched during the head steps after the second contraction. The induction then uses standardization and persistence on that argument. This checks the logic of the handoff, conditional on standardization and the BT theorem. The second-power joins for 90 and 111 occur at rounds (6,6) and (4,4). All four manual cases have proposed infinitude proofs. Subject to the proofs and tests, this gives 37,271 one-class and 101,335 infinite-class normal terms.

## Non-normal terms

The existing redex census replayed with 172,469 one-class and 269,391 infinite-class terms. Its SHA-256 over verdicts was `f1ad5f9929c833affe3771c072e4d64b1586532893cdb1fb92dc98a9683a97ec`. The tag checks and mutation controls passed. The consistency run found zero conflicts on the 822 direct cases and the six alternate tests on 172,166 transferred one-class cases. It does not try every certificate on every term.

## Commands

Run from the repository root. The redex replay used Python 3.9.6. The other commands below used Python 3.12.5.

```sh
out=$(mktemp -d)
python3.12 -B experiments/small-census/need.py --sizes 13-13 --shard 0/1 --out "$out/need13"
python3.12 -B experiments/review13-dec19/coverage.py "$out/need13"
python3.12 -B experiments/small-census/need.py --hand
python3.12 -B experiments/small-census/need.py --operator 'λx y.y (x (λz u.y)) (x x)' --explain
python3.12 -B experiments/small-census/nbe.py
python3.12 -B experiments/five-erasing-calls/replay.py
python3 -B experiments/small-census/redexes13.py
python3 -B experiments/small-census/redexes13.py --tags
python3 -B experiments/small-census/redexes13.py --controls
python3 -B experiments/small-census/redexes13.py --every
```

The local need13 file had SHA-256 `4bc3a3c389a7ad7fd1d6ad2c6a84d40823fb844e14919a6ae19bbcb3d6662753`. No Lean verification. The minimum size of 14 remains conditional.
