# Recorded observations

Historical outputs for coordinator/path-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## audit.log

````text
3 2 0 2 91 {'absent': 36, 'arity': 46, 'two': 43} {'absent': 11, 'arity': 13, 'two': 19}
3 2 1 3 91 {'absent': 36, 'arity': 46, 'two': 43} {'absent': 13, 'arity': 15, 'two': 23}
2 1 0 1 29 {'absent': 9, 'arity': 22, 'two': 20} {'absent': 5, 'arity': 11, 'two': 15}
1 1 0 0 4 {'absent': 2, 'arity': 9, 'two': 6} {'absent': 5, 'arity': 9, 'two': 9}
1 1 0 1 4 {'absent': 2, 'arity': 9, 'two': 6} {'absent': 6, 'arity': 12, 'two': 12}
2 3 0 0 63 {'absent': 26, 'arity': 40, 'two': 26} {'absent': 8, 'arity': 8, 'two': 12}
2 3 1 3 63 {'absent': 26, 'arity': 40, 'two': 26} {'absent': 19, 'arity': 16, 'two': 20}
3 4 0 0 169 {'absent': 111, 'arity': 63, 'last': 31, 'two': 88} {'absent': 11, 'arity': 6, 'last': 2, 'two': 12}
3 4 2 4 169 {'absent': 111, 'arity': 63, 'last': 31, 'two': 88} {'absent': 29, 'arity': 12, 'last': 6, 'two': 24}
5 4 0 0 371 {'absent': 258, 'arity': 82, 'last': 83, 'two': 178} {'absent': 13, 'arity': 5, 'last': 3, 'two': 12}
5 4 4 4 371 {'absent': 258, 'arity': 82, 'last': 83, 'two': 178} {'absent': 31, 'arity': 11, 'last': 7, 'two': 24}
5 5 0 0 468 {'absent': 351, 'arity': 164, 'last': 30, 'two': 216} {'absent': 15, 'arity': 7, 'last': 1, 'two': 12}
5 5 4 5 468 {'absent': 351, 'arity': 164, 'last': 30, 'two': 216} {'absent': 42, 'arity': 19, 'last': 1, 'two': 28}
6 2 0 0 265 {'absent': 146, 'arity': 116, 'two': 121} {'absent': 10, 'arity': 8, 'two': 12}
6 2 5 2 265 {'absent': 146, 'arity': 116, 'two': 121} {'absent': 16, 'arity': 14, 'two': 16}
classified 5265 {'absent': 2103, 'arity': 1228, 'last': 308, 'two': 1626}
````

<a id="out-2"></a>
## lean.log

````text
'PaidMarker.machine' depends on axioms: [propext, Quot.sound]
'PaidMarker.exclude' depends on axioms: [propext, Quot.sound]
"4.33.1"
def FrontierResearch.Rigid : {A : Type} → FrontierResearch.T A → Prop :=
fun {A} m => ∀ {n : FrontierResearch.T A}, FrontierResearch.Par m n → n = m
def PaidMarker.Safe : {A : Type} → PaidMarker.Mark → FrontierResearch.T A → FrontierResearch.T A → Prop :=
fun {A} k m n =>
  ∀ (s : A → FrontierResearch.Closed),
    FrontierResearch.Beta (FrontierResearch.sub s m) k.op →
      FrontierResearch.Beta (FrontierResearch.sub s n) k.arg → False
def PaidMarker.exterior : FrontierResearch.Closed → (PaidMarker.Field → Prop) → Prop :=
fun B F =>
  ∀ {f : PaidMarker.Field} {x : FrontierResearch.Closed} {y : FrontierResearch.T Empty},
    F f → PaidMarker.Free (PaidMarker.bmark B) (f x) y → ∃ g z, F g ∧ PaidMarker.Free (PaidMarker.bmark B) x z ∧ y = g z
def PaidMarker.Meet : {A : Type} → PaidMarker.Mark → Nat → FrontierResearch.T A → FrontierResearch.T A → Prop :=
fun {A} k i m n => ∃ q, PaidMarker.Path k i m q ∧ FrontierResearch.Red n q
def PaidMarker.Attain : FrontierResearch.Closed → (PaidMarker.Field → Prop) → Nat → FrontierResearch.Closed → Prop :=
fun B F i x => ∃ z, FrontierResearch.Red x z ∧ PaidMarker.Reading B F i z
inductive PaidMarker.Reading : FrontierResearch.Closed →
  (PaidMarker.Field → Prop) → Nat → FrontierResearch.Closed → Prop
number of parameters: 2
constructors:
PaidMarker.Reading.bottom : ∀ {B : FrontierResearch.Closed} {F : PaidMarker.Field → Prop},
  PaidMarker.Reading B F 0 (FrontierResearch.T.app B B)
PaidMarker.Reading.layer : ∀ {B : FrontierResearch.Closed} {F : PaidMarker.Field → Prop} {i : Nat}
  {f : PaidMarker.Field} {z : FrontierResearch.Closed},
  F f → PaidMarker.Reading B F i z → PaidMarker.Reading B F (i + 1) (f z)
@PaidMarker.Path.rectangle : ∀ {A : Type} {k : PaidMarker.Mark} {m n p : FrontierResearch.T A} {i : Nat},
  PaidMarker.Path k i m n → FrontierResearch.Red m p → ∃ q, PaidMarker.Path k i p q ∧ FrontierResearch.Red n q
@PaidMarker.transfer : ∀ {i : Nat} {X Y D : FrontierResearch.Closed} {F : PaidMarker.Field → Prop},
  PaidMarker.exterior D F →
    FrontierResearch.Rigid D →
      PaidMarker.Meet (PaidMarker.bmark D) 0 X Y → PaidMarker.Attain D F i X → PaidMarker.Attain D F i Y
@PaidMarker.machine : ∀ {i : Nat} {X Z D E : FrontierResearch.Closed} {h : Nat} {F : PaidMarker.Field → Prop},
  PaidMarker.exterior D F →
    FrontierResearch.Rigid D →
      FrontierResearch.Red X Z →
        PaidMarker.Path (PaidMarker.bmark D) 0 (FrontierResearch.T.app E X) Z →
          ∀ (c : FrontierResearch.T Unit),
            PaidMarker.Attain D F i (PaidMarker.use c (PaidMarker.it E h X)) →
              PaidMarker.Attain D F i (PaidMarker.use c X)
@PaidMarker.exclude : ∀ {i : Nat} {X D : FrontierResearch.Closed} {F : PaidMarker.Field → Prop},
  PaidMarker.exterior D F →
    FrontierResearch.Rigid D →
      ∀ (field : PaidMarker.Field),
        (∀ (j : Nat), j ≤ i → PaidMarker.Attain D F j (field X) → ∃ l, l < j ∧ PaidMarker.Attain D F l X) →
          PaidMarker.Meet (PaidMarker.bmark D) 0 X (field X) → ¬PaidMarker.Attain D F i X
'PaidMarker.Path.rectangle' depends on axioms: [propext, Quot.sound]
````
