# Recorded observations

Historical outputs for coordinator/eyes-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## window.log

````text
<stdin>:18:31: error: Application type mismatch: The argument
  b
has type
  T (Option A)
but is expected to have type
  T A
in the application
  see i b
<stdin>:24:31: error: Application type mismatch: The argument
  Option.map f
has type
  Option A → Option B
but is expected to have type
  A → B
in the application
  renameView (Option.map f)
<stdin>:30:45: error: declaration uses `sorry`
<stdin>:30:45: error: declaration uses `sorry`
<stdin>:30:50: error: declaration uses `sorry`
<stdin>:30:50: error: declaration uses `sorry`
<stdin>:26:8: error: declaration uses `sorry`
<stdin>:34:10: error: Only parameters appearing in the declaration header may have their binders kinds be overridden

Hint: If this is not intended to be an override, use a binder with a type: for example, `(x : _)`
<stdin>:39:21: error: Function expected at
  Outside
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  A

Hint: The identifier `Outside` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:45:36: error: Function expected at
  Outside
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  A

Hint: The identifier `Outside` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:51:21: error: Function expected at
  Outside
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  A

Hint: The identifier `Outside` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:59:24: error: Function expected at
  Outside
but this term has type
  ?m.1

Note: Expected a function because this term is being applied to the argument
  A

Hint: The identifier `Outside` is unknown, and Lean's `autoImplicit` option causes an unknown identifier to be treated as an implicitly bound variable with an unknown type. However, the unknown type cannot be a function, and a function is what Lean expects here. This is often the result of a typo or a missing `import` or `open` statement.
<stdin>:61:57: error: unsolved goals
A B : Type
d : Nat
x✝ : Sort u_1
Outside : x✝
e : sorry
j a : Nat
⊢ ∃ read, ∀ (x : T A), see (d + j + a + 1) (fill x e) = read (see (j + a + 1) x)
<stdin>:66:7: error(lean.unknownIdentifier): Unknown constant `globalView`
<stdin>:67:14: error(lean.unknownIdentifier): Unknown constant `globalView`
````

<a id="out-2"></a>
## window2.log

````text
theorem EyesReview.globalView : ∀ {A B : Type} {d : Nat} (e : Outside A B d) (j a : Nat),
  ∃ read, ∀ (x : T A), see (d + j + a + 1) (fill x e) = read (see (j + a + 1) x) :=
fun {A B} {d} e j a =>
  Exists.intro (fun p => decode (j + a + 1) p e) fun x =>
    Eq.mpr
      (id
        (congrArg (fun _a => see _a (fill x e) = (fun p => decode (j + a + 1) p e) (see (j + a + 1) x))
          (have this := Decidable.byContradiction fun a_1 => globalView._proof_1_1 j a a_1;
          this)))
      (project e x (j + a + 1))
'EyesReview.globalView' depends on axioms: [propext, Quot.sound]
````
