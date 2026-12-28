# J28 diagonal attack — exact checks

28 December 2026, 09:21 UTC.  The shared read-only worktree was clean at
`985df09ef2076c06ef981e93a3d441f71cff5f11`, a descendant of the requested
`0a6150eb4a42a319a9fdc12347564047fb71721c` (base
`2d6fe3160a8816a06a16f183d0a870122a509a89`).  No repository files were
changed by this attack.

## Lean route 1 · independent Curry witness

Run from `formal/`

```sh
lake env lean --stdin <<'EOF'
import FrontierResearch
namespace J28Route1
open FrontierResearch T
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F A B : Closed}
theorem curryWitness : Fixed F (point F) := pointFixed F
theorem noDiagonalFromWitness
    (row : ∀ Z : Closed, Fixed F Z → Beta Z A ∨ Beta Z B)
    (assign : Bool)
    (h : Fixed F (point F)) :
    (Beta (point F) A ∨ Beta (point F) B) := row _ h
#print axioms curryWitness
#print axioms noDiagonalFromWitness
end J28Route1
EOF
```

Observed output

```text
<stdin>:10:5: warning: Variable name `assign` is not explicitly referenced.

Hint: The binding can be removed or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _assign

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'J28Route1.curryWitness' depends on axioms: [propext, Quot.sound]
'J28Route1.noDiagonalFromWitness' does not depend on any axioms
```

The warning is intentional evidence that the assignment bit is not used: a
fixed Curry witness only gives the disjunction of its two possible classes.

## Lean route 2 · wrong assignment and duplicate labels

Run the following command

```sh
lake env lean --stdin <<'EOF'
import FrontierResearch
namespace J28Route2
open FrontierResearch T
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F A B Z : Closed}
theorem assignedA (fixed : Beta (F ·ₗ Z) Z)
    (link : Beta (F ·ₗ Z) A) : Beta Z A := fixed.symm.trans link
theorem assignedB (fixed : Beta (F ·ₗ Z) Z)
    (link : Beta (F ·ₗ Z) B) : Beta Z B := fixed.symm.trans link
theorem duplicateLabels (toA : Beta (F ·ₗ Z) A)
    (toB : Beta (F ·ₗ Z) B) : Beta A B := toA.symm.trans toB
#print axioms assignedA
#print axioms assignedB
#print axioms duplicateLabels
end J28Route2
EOF
```

Observed output

```text
'J28Route2.assignedA' does not depend on any axioms
'J28Route2.assignedB' does not depend on any axioms
'J28Route2.duplicateLabels' does not depend on any axioms
```

This verifies the easy branch of every attempted diagonal. A genuinely
mislabelled fixed record, or one record assigned to both labels, immediately
merges `A` and `B`.  It does not show that a mislabelled record must exist.

## S28 direct controls

Run the following command

```sh
python3 experiments/descent28/controls.py
```

Observed output

```text
T collision, path [()]
T collision, path [(), (0, 1)]
PASS four fixed self-applications and their first unfoldings
chain separate [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
chain merged [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
finite ground congruences 16 separated 2 comparisons 10000
```

These are finite algebra and beta-reduction controls only. They do not prove
separation of the actual S28 outputs.

## Power review compile

D is an external temporary directory. Extract [Power](../../notes/commands28/Power.md) there as Power.lean using the [replay command](../../notes/commands28/README.md#reproduction). Run from formal.

Run the following command

```sh
lake env lean "$D/Power.lean"
```

Observed output

```text
'AtCommand.down' depends on axioms: [propext, Quot.sound]
'AtCommand.onto' depends on axioms: [propext, Quot.sound]
'AtCommand.one' depends on axioms: [propext, Quot.sound]
'AtCommand.joint' depends on axioms: [propext, Quot.sound]
'AtCommand.existsList' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtCommand.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtCommand.many' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtCommand.universal' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtCommand.install' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtCommand.boost' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtCommand.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
```
