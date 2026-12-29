# Replay the fresh-link tests

28 December 2026 · [Proof](fresh.md) · [Limits](fresh-limits.md) · [Review](../../reviews/moves28/fresh.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `25986a09fb79bcce5895287fb207072266771b3b`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/freshchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/freshchecks.py --extract Fresh12 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/freshchecks.py) reads the complete [source](Fresh12.md). Other sources are reconstructed by [line edits](../../results/moves28/fresh/trials.json). Each edit describes a half-open zero-based interval of the original lines and replacement lines. Apply in reverse order. Use `--extract NAME` with any name in the [manifest](../../results/moves28/fresh/checksums.tsv), which records input and transcript hashes. JSON string encoding handles empty output or trailing spaces.

All 18 entries require exact transcript comparison. Ten require strict stdin elaboration, fresh compilation and leanchecker replay. Eight require the saved failure. Fresh4 used a reserved word and failed to expose a renaming. Fresh7 through Fresh10 concern the decreasing argument for recursion, including an unavailable arithmetic field. Open7 is the previous version of the independent open-link calculation. MkBad and IdBad are the first control inputs. Failed attempts imply no mathematical negation.

The four [worker archives](../../results/moves28/fresh) include the independent equation and review, the marker control and the certificate audit. Each file is stored as lines including line endings, with a hash. Private paths are normalized. The early FreeLink worker edited a scratch file in place. The first six diagnostics survive, but the six original inputs were overwritten. The file finally named trial1.src reproduces the seventh diagnostic exactly. It is Open7 in the manifest. Open8 is the completed version. The two control diagnostics in the manifest are fresh replays of the preserved inputs. Original worker summaries and logs are kept separately. Fresh1–Fresh12 are all retained.

From a clean committed checkout use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` for the E001–E003 reproduction and repository gate. This is separate from the Lean replay. No full-library formal gate is claimed.
