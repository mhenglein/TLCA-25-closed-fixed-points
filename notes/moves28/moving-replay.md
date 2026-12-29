# Replay the moving parameter bound

29 December 2026 · [Proof](moving-depth.md) · [Limits](moving-limits.md) · [Review](../../reviews/moves28/moving.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `e5c25762a246920082ab5175567d731bc203c5df`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Python 3.12.5. No random seed, time bound or finite search result is used.

```sh
export LEAN_NUM_THREADS=1
python3.12 -IB experiments/moves28/movingchecks.py --build
python3.12 -B -m unittest discover -s tests -v
python3.12 -B scripts/check.py
```

After building, replay the combined input alone with

```sh
python3.12 -IB experiments/moves28/movingchecks.py --extract Shifted7 |
  (cd formal && lake env lean -DwarningAsError=true -j1 --stdin)
```

The [runner](../../experiments/moves28/movingchecks.py) reconstructs [Pivot10](Pivot10.md) as in [its replay](axes-replay.md). It appends [Shifted7](Shifted7.md) with one blank line. The [manifest](../../results/moves28/moving/checksums.tsv) records hashes of all eleven inputs and transcripts. The [other inputs](../../results/moves28/moving/trials.json) are zero-based, half-open line edits against a named parent. Apply changes in reverse order.

* Shifted1 uses an unavailable tactic, a recursive statement with its endpoint fixed and a bad inequality step. Shifted2 and Shifted3 expose the missing size bound in the recursive call. Shifted4 retains the original endpoint equation, proves strict decrease and checks the first exponent.
* Shifted5 checks the general depth bound. Shifted6 reverses the fixed equation and attempts reflexivity by the wrong tactic. Shifted7 verifies the closed comparison, open application and forced centre.
* The [first review](../../results/moves28/moving/Moving-archive.json) added MoveEdgeBad, MoveEdge and MovePow, each appended separately to Shifted7. The [second](../../results/moves28/moving/MovingBreak-archive.json) supplied Shifted4Plus, a rejected generalization of Shifted4. Full review inputs and logs for these four checks are in the same manifest and trial reconstruction as the main tests.

The second review also tried a grammar test. To run its retained version from the repository root use

```sh
python3.12 -IB - <<'PY' | python3.12 -IB -
import json
from pathlib import Path
p = Path("results/moves28/moving/MovingBreak-archive.json")
print("".join(json.loads(p.read_text())["merge_search.py"]["text"]), end="")
PY
```

The retained program SHA-256 is `4b31be5af2df524e1bf36ec4712e086f39f640f802c48033d670de5072d1a4f9`. The 228 counted candidates yielded no hit. A larger run had been interrupted. See [scope](moving-limits.md).

Use `python3.12 -B scripts/reproduce.py --output /path/to/new/directory` from a clean committed checkout for E001–E003 and the repository gate. This is separate from the targeted Lean replay. No full-library formal gate is claimed.
