# Recorded observations

Historical outputs for coordinator/pattern. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## attempt1.log

````text
'D26.both' depends on axioms: [propext, Quot.sound]
'D26.boundary' does not depend on any axioms
'Replay26.replay' depends on axioms: [propext, Quot.sound]
'Replay26.unionActive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Check26.merge' depends on axioms: [propext]
'Check26.step' depends on axioms: [propext, Quot.sound]
'Check26.coincidence' depends on axioms: [propext, Classical.choice, Quot.sound]
Check26.coincidence {A : Type} (st : Stable A) (p q : P A) (e : A) (a : Active (inert e p)) (b : Active (inert e q))
  (eq : Beta (D26.get true p) (D26.get true q)) :
  ∃ r, Red (D26.get false p) (D26.get true r) ∧ Red (D26.get false q) (D26.get false r) ∧ Active (inert e r)
'Check26.commonPattern' depends on axioms: [propext, Classical.choice, Quot.sound]
Check26.commonPattern {A : Type} (p q : P A) (e : A) (a : Good (inert e p)) (b : Good (inert e q))
  (eq : Beta (D26.get true p) (D26.get true q)) :
  ∃ r, Red (D26.get false p) (D26.get true r) ∧ Red (D26.get false q) (D26.get false r) ∧ Good (inert e r)
<stdin>:535:14: error: Type mismatch
  this
has type
  Par ((ren some m.lam).app (var none)) (sub (plug (var none)) (ren (Option.map some) m))
but is expected to have type
  Par ((ren some (sub (plug (var none)) (ren (Option.map some) m)).lam).app (var none))
    (sub (plug (var none)) (ren (Option.map some) m))
'R1Pattern.restoreTwo' depends on axioms: [propext, sorryAx, Quot.sound]
'R1Pattern.regroup' depends on axioms: [propext, Quot.sound]
R1Pattern.restoreTwo {A : Type} (m : T (Option (Option A))) :
  Red (((ren some (ren some m.lam.lam)).app (var (some none))).app (var none)) m
R1Pattern.regroup {A B C : Type} {row : T A} {old : T B} {newH : T C} (a : B → T A) (c : C → T B)
  (givenRow : Beta row (sub a old)) (change : Beta old (sub c newH)) : Beta row (sub (fun x => sub a (c x)) newH)
````

<a id="out-2"></a>
## replay.log

````text
'D26.both' depends on axioms: [propext, Quot.sound]
'D26.boundary' does not depend on any axioms
'Replay26.replay' depends on axioms: [propext, Quot.sound]
'Replay26.unionActive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Check26.merge' depends on axioms: [propext]
'Check26.step' depends on axioms: [propext, Quot.sound]
'Check26.coincidence' depends on axioms: [propext, Classical.choice, Quot.sound]
Check26.coincidence {A : Type} (st : Stable A) (p q : P A) (e : A) (a : Active (inert e p)) (b : Active (inert e q))
  (eq : Beta (D26.get true p) (D26.get true q)) :
  ∃ r, Red (D26.get false p) (D26.get true r) ∧ Red (D26.get false q) (D26.get false r) ∧ Active (inert e r)
'Check26.commonPattern' depends on axioms: [propext, Classical.choice, Quot.sound]
Check26.commonPattern {A : Type} (p q : P A) (e : A) (a : Good (inert e p)) (b : Good (inert e q))
  (eq : Beta (D26.get true p) (D26.get true q)) :
  ∃ r, Red (D26.get false p) (D26.get true r) ∧ Red (D26.get false q) (D26.get false r) ∧ Good (inert e r)
'R1Pattern.restoreTwo' depends on axioms: [propext, Quot.sound]
'R1Pattern.regroup' depends on axioms: [propext, Quot.sound]
R1Pattern.restoreTwo {A : Type} (m : T (Option (Option A))) :
  Red (((ren some (ren some m.lam.lam)).app (var (some none))).app (var none)) m
R1Pattern.regroup {A B C : Type} {row : T A} {old : T B} {newH : T C} (a : B → T A) (c : C → T B)
  (givenRow : Beta row (sub a old)) (change : Beta old (sub c newH)) : Beta row (sub (fun x => sub a (c x)) newH)
````
