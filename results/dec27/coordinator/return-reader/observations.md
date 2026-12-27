# Recorded observations

Historical outputs for coordinator/return-reader. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Replay.log

````text
'PaidMarker.Stage.fails' depends on axioms: [propext, Quot.sound]
'PaidMarker.Stage.distinct' depends on axioms: [propext, Quot.sound]
'PaidMarker.Stage.noCycle' depends on axioms: [propext, Quot.sound]
'PaidMarker.Stage.resetPoint' does not depend on any axioms
"4.33.1"
def PaidMarker.Safe : {A : Type} → Mark → T A → T A → Prop :=
fun {A} k m n => ∀ (s : A → Closed), Beta (sub s m) k.op → Beta (sub s n) k.arg → False
def PaidMarker.Meet : {A : Type} → Mark → Nat → T A → T A → Prop :=
fun {A} k i m n => ∃ q, Path k i m q ∧ Red n q
structure PaidMarker.Stage.Real (r : Stage) : Prop
number of parameters: 1
fields:
  PaidMarker.Stage.Real.read : ∀ {i : Nat} {a b : Closed},
      Meet r.k i (r.list a) (r.list b) → Meet r.k i a b ∨ ∃ e, r.raw e ∧ Meet r.k i a e
  PaidMarker.Stage.Real.deliver : ∀ {e : Closed}, r.raw e → Path r.k 0 e ident ∨ ∃ q, r.Packet q ∧ Path r.k 0 e q
  PaidMarker.Stage.Real.fallback : ∀ (d : Closed), Meet r.k 0 (r.default d) (r.F d (r.default d))
  PaidMarker.Stage.Real.approved : ∀ (j : Nat),
      r.valid j → ∃ p, p ≤ r.M (r.delay j) ∧ Meet r.k p (r.input j) (r.F (r.key j) (r.input j))
  PaidMarker.Stage.Real.unroll : ∀ (j : Nat), Path r.k 0 (r.ray j) (r.field r.c (r.ray (j + 1)) (r.signal j))
  PaidMarker.Stage.Real.price : ∀ {j i : Nat}, Meet r.k i (r.signal j) r.constant → (j + 1) * (r.M j + j + 1) ≤ i
  PaidMarker.Stage.Real.earlier : ∀ {j m i : Nat},
      m < j → Meet r.k i (r.signal j) (r.signal m) → (j + 1) * (r.M j + j + 1) ≤ i
  PaidMarker.Stage.Real.equiv : ∀ (j : Nat), Beta (r.signal j) r.constant
constructor:
  PaidMarker.Stage.Real.mk {r : Stage}
    (read :
      ∀ {i : Nat} {a b : Closed}, Meet r.k i (r.list a) (r.list b) → Meet r.k i a b ∨ ∃ e, r.raw e ∧ Meet r.k i a e)
    (deliver : ∀ {e : Closed}, r.raw e → Path r.k 0 e ident ∨ ∃ q, r.Packet q ∧ Path r.k 0 e q)
    (fallback : ∀ (d : Closed), Meet r.k 0 (r.default d) (r.F d (r.default d)))
    (approved : ∀ (j : Nat), r.valid j → ∃ p, p ≤ r.M (r.delay j) ∧ Meet r.k p (r.input j) (r.F (r.key j) (r.input j)))
    (unroll : ∀ (j : Nat), Path r.k 0 (r.ray j) (r.field r.c (r.ray (j + 1)) (r.signal j)))
    (price : ∀ {j i : Nat}, Meet r.k i (r.signal j) r.constant → (j + 1) * (r.M j + j + 1) ≤ i)
    (earlier : ∀ {j m i : Nat}, m < j → Meet r.k i (r.signal j) (r.signal m) → (j + 1) * (r.M j + j + 1) ≤ i)
    (equiv : ∀ (j : Nat), Beta (r.signal j) r.constant) : r.Real
structure PaidMarker.Stage.Family (r : Stage) : Type 1
number of parameters: 1
fields:
  PaidMarker.Stage.Family.bound : Nat
  PaidMarker.Stage.Family.mem : Closed → Prop
  PaidMarker.Stage.Family.step : ∀ {x : Closed},
      self.mem x → ∃ y p, self.mem y ∧ p ≤ self.bound ∧ Meet r.k p x (r.F r.c y)
constructor:
  PaidMarker.Stage.Family.mk {r : Stage} (bound : Nat) (mem : Closed → Prop)
    (step : ∀ {x : Closed}, mem x → ∃ y p, mem y ∧ p ≤ bound ∧ Meet r.k p x (r.F r.c y)) : r.Family
inductive PaidMarker.Stage.At : {r : Stage} → r.Family → Nat → Closed → Prop
number of parameters: 3
constructors:
PaidMarker.Stage.At.given : ∀ {r : Stage} {s : r.Family} {n : Nat} {x : Closed}, s.mem x → At s n x
PaidMarker.Stage.At.back : ∀ {r : Stage} {s : r.Family} {n : Nat} (d : Closed), At s n (r.default d)
PaidMarker.Stage.At.trial : ∀ {r : Stage} {s : r.Family} {n : Nat} (j m : Nat),
  r.valid j → r.delay j ≤ n + m → At s n (r.branch j m)
PaidMarker.Stage.At.other : ∀ {r : Stage} {s : r.Family} {n : Nat} (m : Nat), m < n → At s n (r.ray m)
@Packet.switchSlot : ∀ {i : Nat} {x y : Closed} {r : Stage} {n : Nat},
  r.Packet x → r.start ≤ n → Meet r.k i (pk r.c y) x → ∀ (s : r.Family), ∃ w, At s (n + 1) w ∧ Meet r.k i y w
@At.step : ∀ {x : Closed} {r : Stage} {n : Nat} {s : r.Family},
  r.Real → At s n x → ∃ d y t l, At s (n + 1) y ∧ r.Legal n t ∧ l ≤ r.M n + s.bound ∧ Meet r.k l x (r.field d y t)
@move : ∀ {i : Nat} {x : Closed} {r : Stage} {n : Nat} {s : r.Family},
  r.Real →
    r.start ≤ n →
      At s n x →
        Meet r.k i (r.ray n) x →
          ∃ l y,
            l ≤ i + (r.M n + s.bound) ∧ (n + 1) * (r.M n + n + 1) ≤ l ∧ At s (n + 1) y ∧ Meet r.k l (r.ray (n + 1)) y
@pushes : ∀ {i : Nat} {x : Closed} {r : Stage} {n : Nat} {s : r.Family},
  r.Real →
    r.start ≤ n →
      At s n x →
        Meet r.k i (r.ray n) x →
          ∀ (t : Nat), ∃ j y, j ≤ i + t * (r.M (n + t) + s.bound) ∧ At s (n + t) y ∧ Meet r.k j (r.ray (n + t)) y
@fails : ∀ {x : Closed} {r : Stage} {n : Nat} {s : r.Family}, r.Real → r.start ≤ n → At s n x → Beta (r.ray n) x → False
@distinct : ∀ {r : Stage} {n m : Nat}, r.Real → r.start ≤ n → m < n → Beta (r.ray n) (r.ray m) → False
@noCycle : ∀ {x : Closed} {r : Stage} {n : Nat},
  r.Real → r.start ≤ n → ∀ {t : Nat}, Beta (r.ray n) x → Beta x (r.iter r.c (t + 1) x) → False
@preceding : ∀ {r : Stage}, r.Real → ∀ (n : Nat), Beta (r.ray n) (r.F r.c (r.ray (n + 1)))
@resetPoint : ∀ {r : Stage},
  r.Real → Beta (r.list (pk r.c (r.ray 1))) (r.list (pk r.c (r.ray 0))) → Beta (r.ray 0) (r.F r.c (r.ray 0))
@resetKeys : ∀ {r : Stage},
  r.Real →
    ∀ {i j : Nat} {a b y u : Closed},
      Meet r.k i (pk a (r.field b y u)) (pk r.c (r.ray j)) → Meet r.k i a r.c ∧ Meet r.k i b r.c
@resetBoundary : ∀ {r : Stage}, r.Real → Beta (r.list (pk r.c (r.ray 1))) (r.list (pk r.c (r.ray 0))) → 0 < r.start
'PaidMarker.Stage.resetKeys' depends on axioms: [propext, Quot.sound]
'PaidMarker.Stage.resetBoundary' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## attempt1.log

````text
'PaidMarker.Stage.fails' depends on axioms: [propext, Quot.sound]
'PaidMarker.Stage.distinct' depends on axioms: [propext, Quot.sound]
'PaidMarker.Stage.noCycle' depends on axioms: [propext, Quot.sound]
'PaidMarker.Stage.resetPoint' does not depend on any axioms
"4.33.1"
def PaidMarker.Safe : {A : Type} → Mark → T A → T A → Prop :=
fun {A} k m n => ∀ (s : A → Closed), Beta (sub s m) k.op → Beta (sub s n) k.arg → False
def PaidMarker.Meet : {A : Type} → Mark → Nat → T A → T A → Prop :=
fun {A} k i m n => ∃ q, Path k i m q ∧ Red n q
structure PaidMarker.Stage.Real (r : Stage) : Prop
number of parameters: 1
fields:
  PaidMarker.Stage.Real.read : ∀ {i : Nat} {a b : Closed},
      Meet r.k i (r.list a) (r.list b) → Meet r.k i a b ∨ ∃ e, r.raw e ∧ Meet r.k i a e
  PaidMarker.Stage.Real.deliver : ∀ {e : Closed}, r.raw e → Path r.k 0 e ident ∨ ∃ q, r.Packet q ∧ Path r.k 0 e q
  PaidMarker.Stage.Real.fallback : ∀ (d : Closed), Meet r.k 0 (r.default d) (r.F d (r.default d))
  PaidMarker.Stage.Real.approved : ∀ (j : Nat),
      r.valid j → ∃ p, p ≤ r.M (r.delay j) ∧ Meet r.k p (r.input j) (r.F (r.key j) (r.input j))
  PaidMarker.Stage.Real.unroll : ∀ (j : Nat), Path r.k 0 (r.ray j) (r.field r.c (r.ray (j + 1)) (r.signal j))
  PaidMarker.Stage.Real.price : ∀ {j i : Nat}, Meet r.k i (r.signal j) r.constant → (j + 1) * (r.M j + j + 1) ≤ i
  PaidMarker.Stage.Real.earlier : ∀ {j m i : Nat},
      m < j → Meet r.k i (r.signal j) (r.signal m) → (j + 1) * (r.M j + j + 1) ≤ i
  PaidMarker.Stage.Real.equiv : ∀ (j : Nat), Beta (r.signal j) r.constant
constructor:
  PaidMarker.Stage.Real.mk {r : Stage}
    (read :
      ∀ {i : Nat} {a b : Closed}, Meet r.k i (r.list a) (r.list b) → Meet r.k i a b ∨ ∃ e, r.raw e ∧ Meet r.k i a e)
    (deliver : ∀ {e : Closed}, r.raw e → Path r.k 0 e ident ∨ ∃ q, r.Packet q ∧ Path r.k 0 e q)
    (fallback : ∀ (d : Closed), Meet r.k 0 (r.default d) (r.F d (r.default d)))
    (approved : ∀ (j : Nat), r.valid j → ∃ p, p ≤ r.M (r.delay j) ∧ Meet r.k p (r.input j) (r.F (r.key j) (r.input j)))
    (unroll : ∀ (j : Nat), Path r.k 0 (r.ray j) (r.field r.c (r.ray (j + 1)) (r.signal j)))
    (price : ∀ {j i : Nat}, Meet r.k i (r.signal j) r.constant → (j + 1) * (r.M j + j + 1) ≤ i)
    (earlier : ∀ {j m i : Nat}, m < j → Meet r.k i (r.signal j) (r.signal m) → (j + 1) * (r.M j + j + 1) ≤ i)
    (equiv : ∀ (j : Nat), Beta (r.signal j) r.constant) : r.Real
structure PaidMarker.Stage.Family (r : Stage) : Type 1
number of parameters: 1
fields:
  PaidMarker.Stage.Family.bound : Nat
  PaidMarker.Stage.Family.mem : Closed → Prop
  PaidMarker.Stage.Family.step : ∀ {x : Closed},
      self.mem x → ∃ y p, self.mem y ∧ p ≤ self.bound ∧ Meet r.k p x (r.F r.c y)
constructor:
  PaidMarker.Stage.Family.mk {r : Stage} (bound : Nat) (mem : Closed → Prop)
    (step : ∀ {x : Closed}, mem x → ∃ y p, mem y ∧ p ≤ bound ∧ Meet r.k p x (r.F r.c y)) : r.Family
inductive PaidMarker.Stage.At : {r : Stage} → r.Family → Nat → Closed → Prop
number of parameters: 3
constructors:
PaidMarker.Stage.At.given : ∀ {r : Stage} {s : r.Family} {n : Nat} {x : Closed}, s.mem x → At s n x
PaidMarker.Stage.At.back : ∀ {r : Stage} {s : r.Family} {n : Nat} (d : Closed), At s n (r.default d)
PaidMarker.Stage.At.trial : ∀ {r : Stage} {s : r.Family} {n : Nat} (j m : Nat),
  r.valid j → r.delay j ≤ n + m → At s n (r.branch j m)
PaidMarker.Stage.At.other : ∀ {r : Stage} {s : r.Family} {n : Nat} (m : Nat), m < n → At s n (r.ray m)
@Packet.switchSlot : ∀ {i : Nat} {x y : Closed} {r : Stage} {n : Nat},
  r.Packet x → r.start ≤ n → Meet r.k i (pk r.c y) x → ∀ (s : r.Family), ∃ w, At s (n + 1) w ∧ Meet r.k i y w
@At.step : ∀ {x : Closed} {r : Stage} {n : Nat} {s : r.Family},
  r.Real → At s n x → ∃ d y t l, At s (n + 1) y ∧ r.Legal n t ∧ l ≤ r.M n + s.bound ∧ Meet r.k l x (r.field d y t)
@move : ∀ {i : Nat} {x : Closed} {r : Stage} {n : Nat} {s : r.Family},
  r.Real →
    r.start ≤ n →
      At s n x →
        Meet r.k i (r.ray n) x →
          ∃ l y,
            l ≤ i + (r.M n + s.bound) ∧ (n + 1) * (r.M n + n + 1) ≤ l ∧ At s (n + 1) y ∧ Meet r.k l (r.ray (n + 1)) y
@pushes : ∀ {i : Nat} {x : Closed} {r : Stage} {n : Nat} {s : r.Family},
  r.Real →
    r.start ≤ n →
      At s n x →
        Meet r.k i (r.ray n) x →
          ∀ (t : Nat), ∃ j y, j ≤ i + t * (r.M (n + t) + s.bound) ∧ At s (n + t) y ∧ Meet r.k j (r.ray (n + t)) y
@fails : ∀ {x : Closed} {r : Stage} {n : Nat} {s : r.Family}, r.Real → r.start ≤ n → At s n x → Beta (r.ray n) x → False
@distinct : ∀ {r : Stage} {n m : Nat}, r.Real → r.start ≤ n → m < n → Beta (r.ray n) (r.ray m) → False
@noCycle : ∀ {x : Closed} {r : Stage} {n : Nat},
  r.Real → r.start ≤ n → ∀ {t : Nat}, Beta (r.ray n) x → Beta x (r.iter r.c (t + 1) x) → False
@preceding : ∀ {r : Stage}, r.Real → ∀ (n : Nat), Beta (r.ray n) (r.F r.c (r.ray (n + 1)))
@resetPoint : ∀ {r : Stage},
  r.Real → Beta (r.list (pk r.c (r.ray 1))) (r.list (pk r.c (r.ray 0))) → Beta (r.ray 0) (r.F r.c (r.ray 0))
<stdin>:549:44: error: Function expected at
  Beta.refl
but this term has type
  Beta ?m.29 ?m.29

Note: Expected a function because this term is being applied to the argument
  _
@resetKeys : ∀ {r : Stage},
  r.Real →
    ∀ {i j : Nat} {a b y u : Closed},
      Meet r.k i (pk a (r.field b y u)) (pk r.c (r.ray j)) → Meet r.k i a r.c ∧ Meet r.k i b r.c
@resetBoundary : ∀ {r : Stage}, r.Real → Beta (r.list (pk r.c (r.ray 1))) (r.list (pk r.c (r.ray 0))) → 0 < r.start
'PaidMarker.Stage.resetKeys' depends on axioms: [propext, Quot.sound]
'PaidMarker.Stage.resetBoundary' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-3"></a>
## controls.log

````text
481536 finite transitions, both failure controls pass
````

<a id="out-4"></a>
## literal.log

````text
six literal unrolls PASS, wrong child and wrong decoder index rejected
three back, five front PASS under delivery interface, reversed delivery fails literal match
switch at 0 first possible submitted step at 37
switch at 1 first possible submitted step at 38
switch at 7 first possible submitted step at 44
reset boundary and expensive switch PASS
````
