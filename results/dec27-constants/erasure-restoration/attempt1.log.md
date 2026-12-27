# erasure-restoration / attempt1.log

Historical output in the original run.

```text
"4.33.1"
def FrontierResearch.OpenLabels.Wait.Zero : Closed → Prop :=
fun x => ∀ (b : T (Option Empty)), ¬Red x b.lam
class _root_.Zero.{u} (α : Type u) : Type u
number of parameters: 1
fields:
  Zero.zero : α
constructor:
  Zero.mk.{u} {α : Type u} (zero : α) : _root_.Zero α
def FrontierResearch.Relevant.Uses : {A : Type} → A → T A → Prop :=
fun {A} x x_1 => T.brecOn (motive := fun {A} x => A → Prop) x_1 (@Uses._f) x
inductive FrontierResearch.OpenLabels.Fill.Fills : {A : Type} → (A → Option Closed) → T A → T A → Prop
number of parameters: 0
constructors:
FrontierResearch.OpenLabels.Fill.Fills.v : ∀ {A : Type} {s : A → Option Closed} {a : A},
  s a = none → Fills s (var a) (var a)
FrontierResearch.OpenLabels.Fill.Fills.atZero : ∀ {A : Type} {s : A → Option Closed} {a : A} {X Y : Closed},
  s a = some X → OpenLabels.Wait.Zero X → Red X Y → Fills s (var a) (closedIn Y)
FrontierResearch.OpenLabels.Fill.Fills.ap : ∀ {A : Type} {s : A → Option Closed} {m n p q : T A},
  Fills s m n → Fills s p q → Fills s (m.app p) (n.app q)
FrontierResearch.OpenLabels.Fill.Fills.abs : ∀ {A : Type} {s : A → Option Closed} {m n : T (Option A)},
  Fills (lift s) m n → Fills s m.lam n.lam
@pull : ∀ {A : Type} {m n p : T A} {s : A → Option Closed}, Fills s m n → Red n p → ∃ t, Red m t ∧ Fills s t p
def FrontierResearch.OneState.insert : {A : Type} → (A → Closed) → Option A → T (Option A) :=
fun {A} Z x =>
  match x with
  | none => var none
  | some i => closedIn (Z i)
def FrontierResearch.OneState.Loses : {A : Type} → A → T A → Prop :=
fun {A} b x => ∃ u, Red x u ∧ ¬Uses b u
@seen : ∀ {A : Type} {s : A → Option Closed} {m n : T A}, Fills s m n → ∀ (b : A), s b = none → Uses b m → Uses b n
@restore : ∀ {A : Type} {s : A → Option Closed} {m n : T A}, Fills s m n → ∀ (b : A), s b = none → Loses b n → Loses b m
@oneState : ∀ {A : Type} (x : T (Option A)) (Z : A → Closed),
  (∀ (i : A), OpenLabels.Wait.Zero (Z i)) → Loses none (sub (insert Z) x) → Loses none x
'FrontierResearch.OneState.oneState' depends on axioms: [propext, Quot.sound]
@diagonal : ∀ {A : Type u_1} {p : A → A → A},
  (∀ (a b c : A), p (p a b) c = p a (p b c)) →
    ∀ {x y : A} (d : List A),
      (∀ (z : A), z ∈ d → z = x) → shell p x y d = x → p (p (shell p x y d) y) y = y → x = y ∧ p x x = x
@realize : ∀ {A : Type u_1} {p : A → A → A} {x : A} (d : List A),
  (∀ (z : A), z ∈ d → z = x) → p x x = x → shell p x x d = x ∧ p (p (shell p x x d) x) x = x
@contiguous : ∀ {A : Type u_1} {p : A → A → A},
  (∀ (a b c : A), p (p a b) c = p a (p b c)) → ∀ (x y : A) (d : List A), ∃ t, shell p x y d = pre p d t
@collapse : ∀ {A : Type u_1} {p : A → A → A},
  (∀ (a b c : A), p (p a b) c = p a (p b c)) →
    ∀ (J : A → Prop),
      (∀ (a b : A), J a → J (p a b)) →
        ∀ (x y : A) (d : List A) (v : A),
          J (pre p d v) → J (shell p x y (d ++ [v])) ∧ J (p (p (shell p x y (d ++ [v])) y) y)
'SemigroupProof.diagonal' depends on axioms: [propext]
'SemigroupProof.realize' depends on axioms: [propext]
'SemigroupProof.collapse' depends on axioms: [propext]
<stdin>:190:25: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  mul (pos mul ?x ?d) ?x
in the target expression
  mul (mul (pos mul x (d + 2)) (pos mul y d)) (mul y y) = mul (pos mul x (d + 2)) (pos mul y (d + 2))

S : Type v
mul : S → S → S
ha : ∀ (a b c : S), mul (mul a b) c = mul a (mul b c)
x y : S
d : Nat
⊢ mul (mul (pos mul x (d + 2)) (pos mul y d)) (mul y y) = mul (pos mul x (d + 2)) (pos mul y (d + 2))
@exactPairs : ∀ {S : Type u_1} {mul : S → S → S},
  (∀ (a b c : S), mul (mul a b) c = mul a (mul b c)) →
    ∀ (x y : S) (d : Nat),
      mul (pos mul x (d + 2)) (pos mul y d) = x ∧ mul (pos mul x (d + 2)) (pos mul y (d + 2)) = y ↔ x = y ∧ mul x x = x
'SemigroupProof.exactPairs' depends on axioms: [propext, sorryAx]

```
