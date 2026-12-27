# Recorded observations

Historical outputs for coordinator/reader. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Renew-0.log

````text
<stdin>:35:36: error: Type mismatch
  fire
has type
  Red ((ren some s).lam ◃ t) (sub (plug t) (ren some s))
but is expected to have type
  Red ((ren some (sub (plug t) (ren some s))).lam ◃ t) (sub (plug t) (ren some s))
<stdin>:97:4: error: Unnecessary `generalizing` argument: Variable `t` is generalized automatically
<stdin>:99:41: error: Function expected at
  ih
but this term has type
  let t := push (push (D i ◃ I) (i + 1) ◃ s) 4;
  wait t (i + 4) = wait (wait t 3) (i + 1)

Note: Expected a function because this term is being applied to the argument
  t
<stdin>:128:7: error: unexpected token 'prefix'; expected identifier
<stdin>:136:19: error: unexpected token 'prefix'; expected ')' or term
<stdin>:135:51: error: unsolved goals
A : Type
s t u v g q : T A
k : Nat
e : Red (q ◃ I) (cloak k g)
f : Red (s ◃ I) (tail k k)
⊢ Red ?m.17 (cloak k g ◃ U k q s t)

A : Type
s t u v g q : T A
k : Nat
e : Red (q ◃ I) (cloak k g)
f : Red (s ◃ I) (tail k k)
⊢ T A
<stdin>:136:25: error: unexpected token '_'; expected ':'
````

<a id="out-2"></a>
## Renew-1.log

````text
[No output recorded]
````

<a id="out-3"></a>
## Renew-2.log

````text
'LookTest.firstCall' depends on axioms: [propext, Quot.sound]
'LookTest.rotate' depends on axioms: [propext, Quot.sound]
'LookTest.fixed' depends on axioms: [propext, Quot.sound]
'LookTest.sameHead' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-4"></a>
## renew-final.log

````text
'LookTest.firstCall' depends on axioms: [propext, Quot.sound]
'LookTest.rotate' depends on axioms: [propext, Quot.sound]
'LookTest.fixed' depends on axioms: [propext, Quot.sound]
'LookTest.sameHead' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-5"></a>
## sibling-0.log

````text
PASS | 25 sibling pairs, exact beta paths, local maxima 1, global maxima 2
PASS | 9 guarded calls, exact successor, discarded supplies, 108 prefix comparisons
````

<a id="out-6"></a>
## sibling-final.log

````text
PASS | 25 sibling pairs, exact beta paths, local maxima 1, global maxima 2
PASS | 9 guarded calls, exact successor, discarded supplies, 108 prefix comparisons
````

<a id="out-7"></a>
## window-final.log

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
