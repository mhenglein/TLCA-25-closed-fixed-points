# Recorded observations

Historical outputs for coordinator/mask-coverage. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean.log

````text
'FrontierResearch.MaskCoverage.actual' depends on axioms: [propext, Quot.sound]
'FrontierResearch.MaskCoverage.off' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.MaskCoverage.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## names.log

````text
FrontierResearch.Injective.box {A : Type} (x y : T A) : T A
def FrontierResearch.Injective.box : {A : Type} → T A → T A → T A :=
fun {A} x y => (((var none).app (ren some x)).app (ren some y)).lam
FrontierResearch.Injective.boxCongr {A : Type} {X Y Z W : T A} (a : Beta X Y) (b : Beta Z W) :
  Beta (Injective.box X Z) (Injective.box Y W)
FrontierResearch.Injective.project {X Y Z W : Closed} (h : Beta (Injective.box X Z) (Injective.box Y W)) :
  Beta X Y ∧ Beta Z W
FrontierResearch.rigidBeta {A : Type} {m n : T A} (r : Rigid m) (s : Rigid n) (h : Beta m n) : m = n
FrontierResearch.rigidSpine {A : Type} (x : A) (i : Nat) : Rigid (spine x i)
<stdin>:9:7: error(lean.unknownIdentifier): Unknown identifier `numeral`
<stdin>:10:7: error(lean.unknownIdentifier): Unknown identifier `distinct`
FrontierResearch.const {A : Type} (m : T A) : T A
FrontierResearch.constApply {A : Type} (m n : T A) : Beta ((const m).app n) m
FrontierResearch.ident : Closed
FrontierResearch.identFixed (X : Closed) : Fixed ident X
FrontierResearch.Beta.app {A : Type} {m n p q : T A} : Beta m p → Beta n q → Beta (m.app n) (p.app q)
FrontierResearch.Beta.lam {A : Type} {m n : T (Option A)} : Beta m n → Beta m.lam n.lam
def FrontierResearch.delta : {A : Type} → T A → T A :=
fun {A} F => ((ren some F).app ((var none).app (var none))).lam
theorem FrontierResearch.cancel : ∀ {A : Type} (m n : T A), sub (plug n) (ren some m) = m :=
fun {A} m n => Eq.trans (subRen m some (plug n)) (subId m)
inductive FrontierResearch.T : Type → Type 1
number of parameters: 0
constructors:
FrontierResearch.T.var : {A : Type} → A → T A
FrontierResearch.T.app : {A : Type} → T A → T A → T A
FrontierResearch.T.lam : {A : Type} → T (Option A) → T A
````

<a id="out-3"></a>
## names2.log

````text
FrontierResearch.Factor.weaken {A B : Type} {m n : T A} (h : Beta m n) (r : A → B) : Beta (ren r m) (ren r n)
FrontierResearch.Injective.subBox {A B : Type} (s : A → T B) (x y : T A) :
  sub s (Injective.box x y) = Injective.box (sub s x) (sub s y)
<stdin>:5:7: error(lean.unknownIdentifier): Unknown identifier `subConst`
def FrontierResearch.Rigid : {A : Type} → T A → Prop :=
fun {A} m => ∀ {n : T A}, Par m n → n = m
def FrontierResearch.ident : Closed :=
(var none).lam
def FrontierResearch.up : {A B : Type} → (A → T B) → Option A → T (Option B) :=
fun {A B} s x =>
  match x with
  | none => var none
  | some x => ren some (s x)
def FrontierResearch.plug : {A : Type} → T A → Option A → T A :=
fun {A} n x =>
  match x with
  | none => n
  | some x => var x
List.append_cancel_left.{u_1} {α : Type u_1} {as bs cs : List α} (h : as ++ bs = as ++ cs) : bs = cs
````

<a id="out-4"></a>
## shift-failure.log

````text
<stdin>:43:2: error: Type mismatch
  Beta.refl
has type
  Beta ?m.37 ?m.37
but is expected to have type
  Beta
    (sub (plug (S C)) (sub (up (plug (R H J))) (ren some (ren some H))) ·ₗ
        box (S C ·ₗ (var none).lam) (sub (plug (S C)) (sub (up (plug (R H J))) (ren some (ren some J)))) ·ₗ
      (R H J ·ₗ R H J ·ₗ
        (var none ·ₗ
            sub (up (plug (S C))) (sub (up (up (plug (R H J)))) (ren some (const (var none ·ₗ (var none).lam))))).lam))
    (H ·ₗ box (S C ·ₗ ident) J ·ₗ (R H J ·ₗ R H J ·ₗ S (const (S C ·ₗ ident))))
'FrontierResearch.MaskCoverage.actual' depends on axioms: [propext, sorryAx, Quot.sound]
'FrontierResearch.MaskCoverage.off' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.MaskCoverage.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
````
