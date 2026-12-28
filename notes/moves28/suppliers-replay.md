# Replay the supplier and cover calculations

28 December 2026 · [Argument](suppliers.md) · [Selector](Outlet4.md) · [Zero arguments](Pull10.md) · [Review](../../reviews/moves28/suppliers.md)

Use the checkout containing these files. Base 2d6fe3160a8816a06a16f183d0a870122a509a89, parent c30de2bbb679598510ea36fd2bc501a3ac8cf66f, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. The test machine used Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and Python 3.12.5. The proof and all inputs are deterministic. No seed, elapsed-time assumption or external service is involved.

From the repository root run

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/supplierchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

For just the zero-argument input after the dependency build run

```sh
python3.12 -IB experiments/moves28/supplierchecks.py --extract Pull10 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [manifest](../../results/moves28/suppliers/checksums.tsv) records hashes of all 21 complete inputs and stdin transcripts. [The runner](../../experiments/moves28/supplierchecks.py) reads the fenced fragments here and prepends the entire verified [K28 input](../keys28/ClosedKeys.md) to Role4 and Outlet4, and the [P28 input](../interior28/LitRen2.md) to Pull6 and Pull10. It reconstructs the other inputs by applying [line replacements](../../results/moves28/suppliers/trials.json) in order. Use `--extract NAME` to print each exact input. The three extra supplier controls in [the supplemental review](../../reviews/moves28/last-test.md) are named Role1, Role2 and Role3 respectively.

Six inputs require successful strict stdin, compilation to a fresh temporary file and independent kernel replay with leanchecker. Four intermediate inputs require strict stdin success. The eleven other inputs must reproduce a diagnostic and an unsuccessful exit. Every stdin transcript must match its recorded bytes. A JSON string is used for logs that would otherwise introduce trailing spaces. Failed attempts are retained as history and excluded from mathematical evidence. The proof of the collision theorem used in §3 is ordinary. There is no Lean theorem here inferring a cover from an arbitrary collision.

For the repository reproduction use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed pin with a new output directory as in the repository guide. E001–E003 and the research gate run separately from the Lean inputs. No full-library formal gate is claimed.
