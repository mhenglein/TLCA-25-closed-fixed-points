# Recorded observations

Historical outputs for coordinator/proof-colour. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Paint-repeat.log

````text
'CallColour.fixed' depends on axioms: [propext, Quot.sound]
'CallColour.Mirror.back' depends on axioms: [propext, Quot.sound]
'CallColour.kernel' depends on axioms: [propext, Quot.sound]
'CallColour.transfer' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## Slot-repeat.log

````text
'PowerTest.Form.inst' depends on axioms: [propext, Quot.sound]
'PowerTest.Form.down' depends on axioms: [propext, Quot.sound]
'PowerTest.Form.two' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## a0.log

````text
<stdin>:51:30: error: Application type mismatch: The argument
  Option.map r
has type
  Option A → Option B
but is expected to have type
  A → B
in the application
  shift (Option.map r)
<stdin>:58:31: error: Application type mismatch: The argument
  upP e
has type
  Option A → Paint (Option B)
but is expected to have type
  A → Paint B
in the application
  substP (upP e)
<stdin>:66:38: error: Application type mismatch: The argument
  u
has type
  Paint (Option A)
but is expected to have type
  Paint A
in the application
  put n u
<stdin>:66:57: error: Application type mismatch: The argument
  u
has type
  Paint (Option A)
but is expected to have type
  Paint A
in the application
  put n u
<stdin>:72:15: error: unsolved goals
case lam.false
A : Type
n : Nat
V✝ : Type
a✝ : Paint (Option V✝)
ih : ∀ {B : Type} (f : Option V✝ → B), put n (shift f a✝) = ren f (put n a✝)
B : Type
f : V✝ → B
⊢ sorry () = ren (Option.map f) (sorry ())

case lam.true
A : Type
n : Nat
V✝ : Type
a✝ : Paint (Option V✝)
ih : ∀ {B : Type} (f : Option V✝ → B), put n (shift f a✝) = ren f (put n a✝)
B : Type
f : V✝ → B
⊢ wrap (sorry ()) = wrap (ren (Option.map f) (sorry ()))
<stdin>:71:41: error: declaration uses `sorry`
<stdin>:71:41: error: declaration uses `sorry`
<stdin>:71:47: error: declaration uses `sorry`
<stdin>:71:47: error: declaration uses `sorry`
<stdin>:72:58: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp [shift, put, ren, wrapRen]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:78:15: error: unsolved goals
case lam.false
A : Type
n : Nat
V✝ : Type
a✝ : Paint (Option V✝)
ih : ∀ {B : Type} (e : Option V✝ → Paint B), put n (substP e a✝) = sub (fun x => put n (e x)) (put n a✝)
B : Type
e : V✝ → Paint B
u : (fun x => put n (upP e x)) = up fun x => put n (e x)
⊢ sorry () = sub (up fun x => put n (e x)) (sorry ())

case lam.true
A : Type
n : Nat
V✝ : Type
a✝ : Paint (Option V✝)
ih : ∀ {B : Type} (e : Option V✝ → Paint B), put n (substP e a✝) = sub (fun x => put n (e x)) (put n a✝)
B : Type
e : V✝ → Paint B
u : (fun x => put n (upP e x)) = up fun x => put n (e x)
⊢ wrap (sorry ()) = wrap (sub (up fun x => put n (e x)) (sorry ()))
<stdin>:77:41: error: declaration uses `sorry`
<stdin>:77:41: error: declaration uses `sorry`
<stdin>:77:48: error: declaration uses `sorry`
<stdin>:77:48: error: declaration uses `sorry`
<stdin>:84:45: error: This simp argument is unused:
  ih

Hint: Omit it from the simp argument list.
  [apply] simp [substP, put, sub, wrapSub, u]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:84:48: error: This simp argument is unused:
  u

Hint: Omit it from the simp argument list.
  [apply] simp [substP, put, sub, wrapSub, ih]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:118:6: error: Type mismatch
  Red.lam ih
has type
  Red (put n x✝).lam (put n y✝).lam
but is expected to have type
  Red (put n (Paint.lam false x✝)) (put n (Paint.lam false y✝))
<stdin>:119:6: error: Type mismatch
  Red.lam (Red.map (fun {a b} p => Par.rename p some) (Red.lam ih))
has type
  Red (ren some (put n x✝).lam).lam (ren some (put n y✝).lam).lam
but is expected to have type
  Red (put n (Paint.lam true x✝)) (put n (Paint.lam true y✝))
<stdin>:126:6: error: Type mismatch
  wrapped ?m.222 ?m.223 ?m.224
has type
  Red (call ?m.224 (wrap ?m.222) ?m.223) (sub (plug ?m.223) ?m.222)
but is expected to have type
  Red (put n (Paint.app true (Paint.lam true x) y)) (sub (plug (put n y)) (put n x))
<stdin>:131:28: error: Application type mismatch: The argument
  t
has type
  T (Option A)
but is expected to have type
  T A
in the application
  tint k t
<stdin>:132:67: error: unsolved goals
case lam
A : Type
n : Nat
A✝ : Type
a✝ : T (Option A✝)
a_ih✝ : put n (tint false a✝) = a✝
⊢ sorry () = a✝
<stdin>:133:28: error: declaration uses `sorry`
<stdin>:133:28: error: declaration uses `sorry`
<stdin>:133:33: error: declaration uses `sorry`
<stdin>:133:33: error: declaration uses `sorry`
````

<a id="out-4"></a>
## a1.log

````text
[No output recorded]
````

<a id="out-5"></a>
## a2.log

````text
<stdin>:252:14: error: Dependent elimination failed: Failed to solve equation
  ren (Option.map some) n✝¹ = ren (Option.map some) t✝
````

<a id="out-6"></a>
## a3.log

````text
[No output recorded]
````

<a id="out-7"></a>
## a4.log

````text
<stdin>:280:2: error: Alternative `var` has not been provided
<stdin>:280:2: error: Alternative `abs` has not been provided
<stdin>:289:2: error: Unnecessary `generalizing` argument: Variable `p` is generalized automatically
<stdin>:297:10: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  wrap t✝
in the target expression
  Mirror j s✝ t✝

case abs.abs
A : Type
i j : Nat
m x : T A
V✝ : Type
s✝¹ t✝¹ : T (Option V✝)
a✝ : Mirror i s✝¹ t✝¹
ih : ∀ {p : T (Option V✝)}, Mirror j p t✝¹ → s✝¹ = p ∧ (i ≠ j → Thin s✝¹)
s✝ t✝ : T (Option V✝)
q : Mirror j s✝ t✝
he : wrap t✝¹ = wrap t✝
⊢ s✝¹.lam = s✝.lam ∧ (i ≠ j → Thin s✝¹.lam)
<stdin>:295:4: error: Alternative `var` has not been provided
<stdin>:295:4: error: Alternative `app` has not been provided
<stdin>:295:4: error: Alternative `pause` has not been provided
<stdin>:302:11: error(lean.unknownIdentifier): Unknown identifier `congrArg₂`
<stdin>:308:13: error(lean.unknownIdentifier): Unknown identifier `congrArg₂`
````

<a id="out-8"></a>
## a5.log

````text
[No output recorded]
````

<a id="out-9"></a>
## a6.log

````text
<stdin>:412:15: error(lean.unknownIdentifier): Unknown identifier `or_iff_not_imp_left.mpr`
<stdin>:420:13: error: Invalid argument name `m` for function `Iff.mpr`

Hint: Perhaps you meant one of the following parameter names:
  • `a`: m̵a̲
  • `b`: m̵b̲
'CallColour.fixed' depends on axioms: [propext, Quot.sound]
'CallColour.Mirror.back' depends on axioms: [propext, Quot.sound]
'CallColour.kernel' depends on axioms: [propext, sorryAx, Quot.sound]
'CallColour.transfer' depends on axioms: [sorryAx]
````

<a id="out-10"></a>
## a7.log

````text
'CallColour.fixed' depends on axioms: [propext, Quot.sound]
'CallColour.Mirror.back' depends on axioms: [propext, Quot.sound]
'CallColour.kernel' depends on axioms: [propext, Quot.sound]
'CallColour.transfer' depends on axioms: [propext, Quot.sound]
````

<a id="out-11"></a>
## checks.txt

````text
27 December 2026. C0 local check after R1 independent report. Formal root 2d6fe3160a8816a06a16f183d0a870122a509a89, tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Main unchanged. Local stdin probes, no build, no repository edits.
From proof-colour for each of Paint.lean, Slot.lean, ../power-review/lift.lean
    nice -n 16 python3.12 -B ../../lean-slot.py < INPUT
This runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal. All three exit 0. Declarations printed in *-repeat.log, propext and Quot.sound. a0 to a6, slot0 and slot1 were draft compilation failures, retained. These concern Lean elaboration and script details. Only the final files are the checked statements.
    python3.12 -B colours.py > graph-repeat.log
    cmp graph.log graph-repeat.log
Both exit 0. No external packages, no random choices. See controls.md §5 for limits.
Python 3.12.5
v4.33.1
git version 2.50.1 (Apple Git-155)
````

<a id="out-12"></a>
## graph-repeat.log

````text
live n=1 () n=2 (('x', 'x0'),)
erasing n=0 forced, canonical free ('x', 'x0', 'x001', 'x1', 'x101') tags 0..11 collapse
live paths 136 all forced or purely administrative
````

<a id="out-13"></a>
## graph.log

````text
live n=1 () n=2 (('x', 'x0'),)
erasing n=0 forced, canonical free ('x', 'x0', 'x001', 'x1', 'x101') tags 0..11 collapse
live paths 136 all forced or purely administrative
````

<a id="out-14"></a>
## lift-repeat.log

````text
theorem powerReviewReplay : ∀ {A B : Type} (m : T A) (merge : A → B) {j : T B},
  Red (ren merge m) j → ∃ k, Red m k ∧ j = ren merge k ∧ ∀ {C : Type} (fill : A → T C), Red (sub fill m) (sub fill k) :=
fun {A B} m merge {j} h =>
  Exists.casesOn (Recurrence.unrename m h) fun k h =>
    And.casesOn h fun d eq =>
      Exists.intro k ⟨d, ⟨eq, fun {C} fill => Red.map (fun {a b} p => Par.subst p fun a => Par.refl (fill a)) d⟩⟩
'powerReviewReplay' depends on axioms: [propext, Quot.sound]
````

<a id="out-15"></a>
## slot0.log

````text
<stdin>:86:42: error: Application type mismatch: The argument
  x
has type
  T A
but is expected to have type
  T (Option A)
in the application
  Enough (above v) x
<stdin>:87:29: error: Application type mismatch: The argument
  x
has type
  T A
but is expected to have type
  T (Option A)
in the application
  wrap x
<stdin>:88:36: error(lean.unknownIdentifier): Unknown identifier `x`
````

<a id="out-16"></a>
## slot1.log

````text
<stdin>:186:37: error(lean.invalidField): Invalid field `further`: The environment does not contain `PowerTest.Form.further`, so it is not possible to project the field `further` from an expression
  g
of type
  Form false (above v) (prior c) l
<stdin>:200:49: error: Application type mismatch: The argument
  var ?m.8
has type
  Form ?m.3 ?m.5 ?m.6 (T.var ?m.7)
of sort `Prop` but is expected to have type
  T A
of sort `Type 1` in the application
  app ⋯
<stdin>:200:62: error: Application type mismatch: The argument
  t
has type
  A
of sort `Type` but is expected to have type
  ?m.11 ?m.13
of sort `Prop` in the application
  var t
<stdin>:204:46: error: Application type mismatch: The argument
  var ?m.12
has type
  Form ?m.6 ?m.8 ?m.9 (T.var ?m.10)
of sort `Prop` but is expected to have type
  T (Option A)
of sort `Type 1` in the application
  app ⋯
<stdin>:204:62: error: Application type mismatch: The argument
  none
has type
  Option ?m.18
of sort `Type ?u.28` but is expected to have type
  ?m.15 ?m.17
of sort `Prop` in the application
  var none
<stdin>:215:39: error: Application type mismatch: The argument
  var ?m.116
has type
  Form ?m.110 ?m.112 ?m.113 (T.var ?m.114)
of sort `Prop` but is expected to have type
  T (Option ?m.109)
of sort `Type 1` in the application
  lam ⋯
<stdin>:215:44: error: Application type mismatch: The argument
  none
has type
  Option ?m.115
of sort `Type ?u.31` but is expected to have type
  ?m.112 ?m.114
of sort `Prop` in the application
  var none
<stdin>:212:2: error: Alternative `var` has not been provided
<stdin>:212:2: error: Alternative `call` has not been provided
<stdin>:212:2: error: Alternative `pause` has not been provided
<stdin>:212:2: error: Alternative `leaf` has not been provided
<stdin>:235:46: error: Type mismatch
  r a h
has type
  d a
but is expected to have type
  Enough d (?m.234 a)
<stdin>:235:23: error: Application type mismatch: The argument
  var
has type
  ?m.230 ?m.232 → Form ?m.228 ?m.230 ?m.231 (T.var ?m.232)
of sort `Prop` but is expected to have type
  V✝ → T V✝
of sort `Type 1` in the application
  Enough.inst b var
<stdin>:249:31: error(lean.invalidField): Invalid field `noLeaf`: The environment does not contain `PowerTest.Form.noLeaf`, so it is not possible to project the field `noLeaf` from an expression
  q
of type
  Form false v' c' ((x✝.app ((T.var none).app (T.var none))).lam.app y✝)
'PowerTest.Form.inst' depends on axioms: [propext, Quot.sound]
'PowerTest.Form.down' depends on axioms: [propext, sorryAx, Quot.sound]
'PowerTest.Form.two' depends on axioms: [sorryAx]
````

<a id="out-17"></a>
## slot2.log

````text
'PowerTest.Form.inst' depends on axioms: [propext, Quot.sound]
'PowerTest.Form.down' depends on axioms: [propext, Quot.sound]
'PowerTest.Form.two' depends on axioms: [propext, Quot.sound]
````
