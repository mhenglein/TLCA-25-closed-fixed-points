# Recorded observations

Historical outputs for coordinator/rotation-audit. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## initial.log

````text
<stdin>:18:6: error: Invalid rewrite argument: Expected an equality or iff proof or definition name, but `run back (t + 1)
  ?a✝` is a value of type
  α
theorem RotationAudit.onePath : ∀ {α : Type} (back : α → α) (color : α → Bool),
  (∀ (a : α), color (back a) = !color a) → ∀ (t : Nat) (a b : α), run back t a = run back (t + 1) b → a ≠ b :=
fun {α} back color flip t a b sameOrigin eq => sorry eq
theorem RotationAudit.ceiling : ∀ (L h X t : Nat),
  h + t ≤ L → 1 ≤ h → X ≤ h → 1 + min (L - 1) (min (h - 1) X) ≤ X → X = h ∧ run (fun a => min L (a + 1)) t X = h + t :=
fun L h X t bound pos above below =>
  have e := Decidable.byContradiction fun a => ceiling._proof_1_1 L h X t bound pos above below a;
  ⟨e,
    Nat.recAux (motive := fun t => h + t ≤ L → run (fun a => min L (a + 1)) t X = h + t) (fun bound => e)
      (fun t ih bound =>
        Eq.mpr (id (congrArg (fun _a => _a = h + (t + 1)) (run.eq_2 (fun a => min L (a + 1)) X t)))
          (Eq.mpr
            (id
              (congrArg (fun _a => min L (_a + 1) = h + (t + 1))
                (ih (Decidable.byContradiction fun a => ceiling._proof_1_5 L h X e t bound a))))
            (Decidable.byContradiction fun a => ceiling._proof_1_6 L h X e t bound a)))
      t bound⟩
'RotationAudit.onePath' depends on axioms: [sorryAx]
'RotationAudit.ceiling' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## lean.log

````text
theorem RotationAudit.onePath : ∀ {α : Type} (back : α → α) (color : α → Bool),
  (∀ (a : α), color (back a) = !color a) → ∀ (t : Nat) (a b : α), run back t a = run back (t + 1) b → a ≠ b :=
fun {α} back color flip t a b sameOrigin eq =>
  Eq.ndrec (motive := fun b => run back t a = run back (t + 1) b → False)
    (fun sameOrigin =>
      have bad := congrArg color sameOrigin;
      id
        (fun bad =>
          Bool.casesOn (motive := fun t_1 => color (run back t a) = t_1 → False) (color (run back t a))
            (fun h =>
              Eq.ndrec (motive := fun x => color (run back t a) = x → False)
                (fun h =>
                  False.elim
                    (Eq.mp
                      (Eq.trans (congr (congrArg Eq h) (Eq.trans (congrArg not h) Bool.not_false)) Bool.false_eq_true)
                      (Eq.mp (congrArg (fun _a => color (run back t a) = _a) (flip (run back t a))) bad)))
                (Eq.symm h) (Eq.refl (color (run back t a))))
            (fun h =>
              Eq.ndrec (motive := fun x => color (run back t a) = x → False)
                (fun h =>
                  False.elim
                    (Eq.mp
                      (Eq.trans (congr (congrArg Eq h) (Eq.trans (congrArg not h) Bool.not_true)) Bool.true_eq_false)
                      (Eq.mp (congrArg (fun _a => color (run back t a) = _a) (flip (run back t a))) bad)))
                (Eq.symm h) (Eq.refl (color (run back t a))))
            (Eq.refl (color (run back t a))))
        bad)
    eq sameOrigin
theorem RotationAudit.ceiling : ∀ (L h X t : Nat),
  h + t ≤ L → 1 ≤ h → X ≤ h → 1 + min (L - 1) (min (h - 1) X) ≤ X → X = h ∧ run (fun a => min L (a + 1)) t X = h + t :=
fun L h X t bound pos above below =>
  have e := Decidable.byContradiction fun a => ceiling._proof_1_1 L h X t bound pos above below a;
  ⟨e,
    Nat.recAux (motive := fun t => h + t ≤ L → run (fun a => min L (a + 1)) t X = h + t) (fun bound => e)
      (fun t ih bound =>
        Eq.mpr (id (congrArg (fun _a => _a = h + (t + 1)) (run.eq_2 (fun a => min L (a + 1)) X t)))
          (Eq.mpr
            (id
              (congrArg (fun _a => min L (_a + 1) = h + (t + 1))
                (ih (Decidable.byContradiction fun a => ceiling._proof_1_5 L h X e t bound a))))
            (Decidable.byContradiction fun a => ceiling._proof_1_6 L h X e t bound a)))
      t bound⟩
'RotationAudit.onePath' depends on axioms: [propext]
'RotationAudit.ceiling' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## trace.log

````text
REJECT capture v by h
PASS one step 239 nodes {'out': 5, 'O': 78, 'A': 78, 'B': 78}
outside [('', '000bbb01bbb1'), ('0', '000bbb01bbb10'), ('00', '000bbb01bbb100'), ('1', '000bbb01bbb11'), ('1b', '000bbb01bbb11b')]
REJECT stop at substituted variable instead of root
REJECT inert suffix to other identical D
REJECT one address bit shifted at spine root
REJECT capture v by h
PASS t=1..4 consecutive terminal pairs, including root, all descendants
Different paths overlap at B: long 000 gives short 01, long 01 gives long 01
REJECT off-by-one extra return
````
