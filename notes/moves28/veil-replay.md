# Replay the injection for every closed selector

29 December 2026 · [Proof](veil.md) · [Limits](veil-limits.md) · [Review](../../reviews/moves28/veil.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `985bf1064e7205f21f8d0e7979c05b71f9d55ed4`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/veilchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/veilchecks.py --extract Veil20 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/veilchecks.py) restores the Canonical import, [Fresh12](Fresh12.md), one blank line, [Sail9](Sail9.md), one blank line and [Veil20](Veil20.md). [Line edits](../../results/moves28/veil/trials.json) to a named parent reconstruct the other inputs. Apply zero-based half-open replacements in reverse order. The [manifest](../../results/moves28/veil/checksums.tsv) records hashes of all inputs and transcripts. The three independent archives in [results](../../results/moves28/veil) store reviewer notes and tests as hashed lines with private paths normalized.

There are 29 exact transcript comparisons. Nineteen successful inputs require fresh strict compilation and leanchecker replay. The remaining ten reproduce expected diagnostics.

* Veil1–8 develop the substitution relation, packet inversion and swap. Veil1, 2, 4, 5 and 7 failed at induction arguments, binder inference or constructor names. Veil9–11 check the two probes, stream step and forced head exposure. Veil12 and 13 used unavailable names for a substitution helper. Veil14–20 use the existing Loom.subRow and proceed through the concrete construction, early and late cases, literal peeling, residual descent, tag recovery and supplier.
* VProbe1, 2, 3 and 4 append to Veil8. The first and third reproduce the failed type and dependent-induction attempts. VProbe11 appends the two endpoint compositions to Veil11. Each assembled transcript matches the archived original.
* VOne, a standalone one-probe control with no print statements, has an empty strict transcript and is kernel checked. VTwo reproduces the failed two-probe shortcut. VPacket appends the erasing control to Veil8. VRead appends the independent readback to Veil20. Two early readback attempts outside the formal directory lacked the library search path. Both failures are archived separately. The successful archived transcript matches VRead.

Run `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from targeted Lean replay. No full-library formal gate is claimed.
