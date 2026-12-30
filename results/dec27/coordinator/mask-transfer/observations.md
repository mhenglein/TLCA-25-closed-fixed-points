# Recorded observations

Historical outputs for coordinator/mask-transfer. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean.log

````text
theorem MaskTransfer.Grid.transfer : ∀ (g : Grid) (w : g.W 0) (μ : Nat),
  g.Observed w 0 → g.Excluded w μ 0 → ∀ (j : Nat), g.Observed w j ∧ g.Excluded w μ j :=
fun g w μ obs floor j =>
  Nat.recAux ⟨obs, floor⟩
    (fun j ih =>
      have compare := fun s =>
        have h := ih.left (g.preA (j + 1) s);
        Eq.mp
          (congrArg (fun _a => g.cost (j + 1) _a s ≤ g.cost (j + 1) (g.A (j + 1) (g.assigned w (j + 1))) s)
            (g.tile j (g.assigned w j)))
          (Eq.mp
            (congrArg (fun _a => g.cost (j + 1) (g.A (j + 1) (g.B j (g.assigned w j))) s ≤ _a)
              (g.evalA (j + 1) (g.assigned w (j + 1)) s))
            (Eq.mp
              (congrArg (fun _a => _a ≤ g.price (j + 1) (g.assigned w (j + 1)) (g.preA (j + 1) s))
                (g.evalA (j + 1) (g.B j (g.assigned w j)) s))
              h));
      ⟨fun r =>
        have h := compare (g.inOld (j + 1) r);
        Eq.mp
          (congrArg
            (fun _a =>
              g.price (j + 1 + 1) _a r ≤ g.price (j + 1 + 1) (g.child (j + 1) (g.A (j + 1) (g.assigned w (j + 1)))) r)
            (g.restrictD j (g.A j (g.assigned w j))))
          (Eq.mp
            (congrArg (fun _a => g.price (j + 1 + 1) (g.child (j + 1) (g.D j (g.A j (g.assigned w j)))) r ≤ _a)
              (g.evalOld (j + 1) (g.A (j + 1) (g.assigned w (j + 1))) r))
            (Eq.mp
              (congrArg (fun _a => _a ≤ g.cost (j + 1) (g.A (j + 1) (g.assigned w (j + 1))) (g.inOld (j + 1) r))
                (g.evalOld (j + 1) (g.D j (g.A j (g.assigned w j))) r))
              h)),
        fun s hs =>
        have h := ih.right (g.preD j s) (g.persists j s hs);
        Nat.lt_of_lt_of_le (Eq.mp (congrArg (fun _a => μ < _a) (g.evalD j (g.A j (g.assigned w j)) s)) h) (compare s)⟩)
    j
'MaskTransfer.Grid.transfer' does not depend on any axioms
'MaskTransfer.Grid.noCheaper' does not depend on any axioms
````
