# Recorded observations

Historical outputs for coordinator/key-peak. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## LocksRead.log

````text
'PairedKey.closedTwin' depends on axioms: [propext, Classical.choice, Quot.sound]
'PairedKey.sharedNF' depends on axioms: [propext]
'PairedKey.joint' depends on axioms: [propext, Quot.sound]
"4.33.1"
def PaidMarker.Safe : {A : Type} → Mark → T A → T A → Prop :=
fun {A} k m n => ∀ (s : A → Closed), Beta (sub s m) k.op → Beta (sub s n) k.arg → False
inductive PaidMarker.Path : {A : Type} → Mark → Nat → T A → T A → Prop
number of parameters: 2
constructors:
PaidMarker.Path.done : ∀ {A : Type} {k : Mark} {m : T A}, Path k 0 m m
PaidMarker.Path.zero : ∀ {A : Type} {k : Mark} {i : Nat} {m n p : T A}, Free k m n → Path k i n p → Path k i m p
PaidMarker.Path.pay : ∀ {A : Type} {k : Mark} {i : Nat} {m n p : T A}, Par m n → Path k i n p → Path k (i + 1) m p
def PaidMarker.Meet : {A : Type} → Mark → Nat → T A → T A → Prop :=
fun {A} k i m n => ∃ q, Path k i m q ∧ Red n q
structure PairedKey.Setup (B E : Closed) : Prop
number of parameters: 2
fields:
  PairedKey.Setup.normalB : Factor.normal B = true
  PairedKey.Setup.normalE : Factor.normal E = true
  PairedKey.Setup.callable : ∃ t, B = t.lam
  PairedKey.Setup.run : Red (app B E) (var none).lam
constructor:
  PairedKey.Setup.mk {B E : Closed} (normalB : Factor.normal B = true) (normalE : Factor.normal E = true)
    (callable : ∃ t, B = t.lam) (run : Red (app B E) (var none).lam) : PairedKey.Setup B E
@WeakHead.factor : ∀ {A : Type} {m n : T A}, Red m n → ∃ t, WeakHead.Path m t ∧ WeakHead.Below t n
@Currency.expose : ∀ {A B : Type} {x : T A} {f : A → T B} {w : T B} {j : B},
  Red (sub f x) w → Currency.Row j w → ∃ i m, WeakHead.Path x m ∧ Currency.Row i m
@Currency.inheritSlot : ∀ {A : Type} {t : Currency.Two A} {c : T (Option A)} {d : T A} {w : T (Option A)},
  Red (sub (Currency.takeY c) t) w →
    Red (sub (Currency.takeX d) t) Currency.r₀ →
      Factor.normal w = true → (∃ b, w = b.lam) ∨ w = Currency.r₀ → ¬Red (ren some d) Currency.r₀ → Red c w
@Currency.marker : ∀ {A : Type} {a : A} {b : T A} {s : Bool} (m : Currency.Two A) (c : T (Option A)) (d : T A),
  Factor.normal b = true →
    (∃ t, b = t.lam) →
      Red d b →
        Red (sub (Currency.takeY c) m) (Currency.mark a b s) →
          Red (sub (Currency.takeX d) m) (Currency.mark a b !s) → False
@Currency.cross : ∀ {A : Type} {x : T A} {a : A} {b : T A},
  Factor.normal b = true → (∃ t, b = t.lam) → Red x (Currency.side a b true) → Red x (Currency.side a b false) → False
@PairedKey.drop : ∀ {A : Type} {k : Mark} {i : Nat} {b : T (Option A)} {m x : T A},
  Factor.normal b = true →
    Factor.normal m = true → ¬Safe k b.lam m → Meet k (i + 1) (b.lam.app m) x → Meet k i (sub (plug m) b) x
@PairedKey.extract : ∀ {k : Mark} {i j : Nat} {a b c d t : O},
  Meet k i ((out a).app b) t → Meet k j ((out c).app d) t → ∃ u, Meet k i b u ∧ Meet k j d u
@PairedKey.closedTwin : ∀ {B E : Closed},
  PairedKey.Setup B E →
    ∀ (n : Nat) {d : Closed},
      Meet (PairedKey.bill B) n (PairedKey.pending B E true n).lam d →
        Meet (PairedKey.bill B) n (PairedKey.pending B E false n).lam d → False
@PairedKey.equalEnd : ∀ {B E : Closed},
  PairedKey.Setup B E → ∀ (a : Bool) (n : Nat), Red (PairedKey.pending B E a n) (PairedKey.shared B n)
@PairedKey.sharedNF : ∀ {B E : Closed},
  PairedKey.Setup B E → ∀ (j : Nat), Factor.normal (lam (PairedKey.shared B j)) = true
@PairedKey.joint : ∀ {B E : Closed},
  PairedKey.Setup B E → ∀ (n : Nat), Beta (PairedKey.pending B E true n).lam (PairedKey.pending B E false n).lam
'Currency.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
@auditOpen : ∀ {A : Type} {B E : Closed},
  Setup B E →
    ∀ (n : Nat) {q : T A},
      Meet (bill B) n (sealed (pending B E true n).lam) q → Meet (bill B) n (sealed (pending B E false n).lam) q → False
'PairedKey.auditOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## controls.log

````text
exact charge and normalization traces 80
nested and disjoint controls 38
unprotected parallel schedules 31
````

<a id="out-3"></a>
## setup_limit.log

````text
I,I forced L paid 4 ['b', 'brll', 'brl', 'br']
I,I forced R paid 4 ['b', 'brll', 'brl', 'br']
retained B shape, protected route L paid 2 ['b', 'br']
retained B shape, protected route R paid 2 ['b', 'br']
````
