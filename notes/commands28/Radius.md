# Integer radius control · Lean input

28 December 2026 · [Reproduction](inert-replay.md)

[Review](../../reviews/commands28/three-rows.md). This is only the arithmetic at eighths. It does not construct a metric.

SHA-256 `63753d58fbd90a46563a365636d5b4fb68fa9baf8d53901295a343ed6127f91c`

```lean
import FrontierResearch

/- A scaled arithmetic control for the three radius bounds in J28.
   Units are eighths of the path scale: d(k,z) <= 8 and distinct
   fixed classes are separated by >= 7 (eta = 1/8). -/
example (D r1 r2 r3 : Nat)
    (hd : D ≤ 8) (h1 : 2*r1 ≤ D) (h2 : 4*r2 ≤ D)
    (h3 : 4*r3 ≤ 3*D) :
    r1 < 7 ∧ r2 < 7 ∧ r3 < 7 := by
  omega
```
