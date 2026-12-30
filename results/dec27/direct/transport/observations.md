# Recorded observations

Historical outputs for direct/transport. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## CommonPattern.log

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
````

<a id="out-2"></a>
## failed1.log

````text
<stdin>:15:26: error: Application type mismatch: The argument
  u
has type
  P (Option A)
but is expected to have type
  P A
in the application
  get b u
<stdin>:21:26: error: Application type mismatch: The argument
  some e
has type
  Option A
but is expected to have type
  A
in the application
  inert (some e)
<stdin>:27:25: error: Application type mismatch: The argument
  Option.map f
has type
  Option A → Option B
but is expected to have type
  A → B
in the application
  move (Option.map f)
<stdin>:37:25: error: Application type mismatch: The argument
  liftP s
has type
  Option A → P (Option B)
but is expected to have type
  A → P B
in the application
  fill (liftP s)
<stdin>:45:13: error: unsolved goals
case lam
A : Type
b : Bool
A✝ : Type
a✝ : P (Option A✝)
ih : ∀ {B : Type} (f : Option A✝ → B), get b (move f a✝) = ren f (get b a✝)
B : Type
f : A✝ → B
⊢ sorry.lam = (ren (Option.map f) sorry).lam
<stdin>:44:30: error: declaration uses `sorry`
<stdin>:44:30: error: declaration uses `sorry`
<stdin>:44:34: error: declaration uses `sorry`
<stdin>:44:34: error: declaration uses `sorry`
<stdin>:45:40: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp only [get, move, ren]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:52:30: error: declaration uses `sorry`
<stdin>:52:30: error: declaration uses `sorry`
<stdin>:52:36: error: declaration uses `sorry`
<stdin>:52:36: error: declaration uses `sorry`
<stdin>:48:8: error: declaration uses `sorry`
<stdin>:60:30: error: declaration uses `sorry`
<stdin>:60:30: error: declaration uses `sorry`
<stdin>:60:34: error: declaration uses `sorry`
<stdin>:60:34: error: declaration uses `sorry`
<stdin>:56:8: error: declaration uses `sorry`
<stdin>:74:30: error: declaration uses `sorry`
<stdin>:74:30: error: declaration uses `sorry`
<stdin>:74:36: error: declaration uses `sorry`
<stdin>:74:36: error: declaration uses `sorry`
<stdin>:70:8: error: declaration uses `sorry`
'D26.both' depends on axioms: [propext, sorryAx, Quot.sound]
'D26.boundary' depends on axioms: [sorryAx]
````

<a id="out-3"></a>
## j0.log

````text
'D26.both' depends on axioms: [propext, Quot.sound]
'D26.boundary' does not depend on any axioms
'Replay26.replay' depends on axioms: [propext, Quot.sound]
'Replay26.unionActive' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:280:17: error: Invalid simp theorem: Expected a proposition, but found
  (x_0 : Type) → Bool → P x_0 → T x_0
<stdin>:280:6: error: `simp` made no progress
<stdin>:291:17: error: Ambiguous term
  get
Possible interpretations:
  D26.get : Bool → P ?m.397 → T ?m.397

  MonadState.get : ?m.398 ?m.397
<stdin>:291:6: error: `simp` made no progress
<stdin>:301:17: error: Ambiguous term
  get
Possible interpretations:
  D26.get : Bool → P ?m.572 → T ?m.572

  MonadState.get : ?m.573 ?m.572
<stdin>:301:6: error: `simp` made no progress
<stdin>:308:2: error: Unnecessary `generalizing` argument: Variable `out` is generalized automatically
<stdin>:319:8: error: Ambiguous term
  get
Possible interpretations:
  D26.get : Bool → P ?m.452 → T ?m.452

  MonadState.get : ?m.453 ?m.452
'Check26.merge' depends on axioms: [sorryAx]
````

<a id="out-4"></a>
## j1.log

````text
'D26.both' depends on axioms: [propext, Quot.sound]
'D26.boundary' does not depend on any axioms
'Replay26.replay' depends on axioms: [propext, Quot.sound]
'Replay26.unionActive' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:294:22: error(lean.unknownIdentifier): Unknown identifier `congrArg₂`
<stdin>:294:44: error(lean.unknownIdentifier): Unknown identifier `congrArg₂`
<stdin>:326:31: error(lean.unknownIdentifier): Unknown identifier `congrArg₂`
<stdin>:332:80: error: Application type mismatch: The argument
  Par.refl ?m.904
has type
  Par ?m.904 ?m.904
but is expected to have type
  Par (var e) (inert e (P.hole ?m.881 (y.app (D26.get false b))))
in the application
  ⟨Union.shrink e (inert e b) (inert e b), Par.refl ?m.904⟩
'Check26.merge' depends on axioms: [propext, sorryAx]
'Check26.step' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-5"></a>
## j2.log

````text
'D26.both' depends on axioms: [propext, Quot.sound]
'D26.boundary' does not depend on any axioms
'Replay26.replay' depends on axioms: [propext, Quot.sound]
'Replay26.unionActive' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:294:28: error: Application type mismatch: The argument
  congrArg app hf
has type
  (D26.get true f).app = (D26.get false a).app
but is expected to have type
  D26.get true = D26.get false
in the application
  congr (congrArg app hf)
<stdin>:294:57: error: Application type mismatch: The argument
  congrArg app kf
has type
  (D26.get false f).app = (D26.get false c).app
but is expected to have type
  D26.get false = D26.get false
in the application
  congr (congrArg app kf)
'Check26.merge' depends on axioms: [propext, sorryAx]
'Check26.step' depends on axioms: [propext, Quot.sound]
````

<a id="out-6"></a>
## join.log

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
````

<a id="out-7"></a>
## old-replay1.log

````text
<stdin>:84:15: error: Dependent elimination failed: Failed to solve equation
  sub (plug a✝²) b✝ = x✝.app a✝¹
'Replay26.replay' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-8"></a>
## old-replay2.log

````text
'Replay26.replay' depends on axioms: [propext, Quot.sound]
<stdin>:126:7: error: unexpected token 'prefix'; expected identifier
<stdin>:153:19: error: unexpected token 'prefix'; expected term
<stdin>:153:11: error: Tactic `rcases` failed: `x✝ : ?m.115` is not an inductive datatype
<stdin>:153:26: error: unexpected identifier; expected ':'
'Replay26.unionActive' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-9"></a>
## replay.log

````text
'Replay26.replay' depends on axioms: [propext, Quot.sound]
'Replay26.unionActive' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-10"></a>
## scopes.log

````text
'D26.both' depends on axioms: [propext, Quot.sound]
'D26.boundary' does not depend on any axioms
````

<a id="out-11"></a>
## stable-before.log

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
<stdin>:484:24: error(lean.invalidField): Invalid field `confluent`: The environment does not contain `FrontierResearch.WeakHead.Below.confluent`, so it is not possible to project the field `confluent` from an expression
  l
of type `Below m✝ p✝`
<stdin>:484:11: error: Tactic `rcases` failed: `x✝ : ?m.443` is not an inductive datatype
'Check26.commonPattern' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
Check26.commonPattern {A : Type} (p q : P A) (e : A) (a : Good (inert e p)) (b : Good (inert e q))
  (eq : Beta (D26.get true p) (D26.get true q)) :
  ∃ r, Red (D26.get false p) (D26.get true r) ∧ Red (D26.get false q) (D26.get false r) ∧ Good (inert e r)
````

<a id="out-12"></a>
## stable.log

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
````
