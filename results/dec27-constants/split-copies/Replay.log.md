# split-copies / Replay.log

Historical output in the original run.

```text
"4.33.1"
structure Contact.Split.{u} {α : Type u} (p : α → α → α) (i j k : α) : Type u
number of parameters: 5
fields:
  Contact.Split.L : α → α → α → α
  Contact.Split.R : α → α → α → α
  Contact.Split.E : α → α → α → α → α → α → α → α → α → α → α → α → α → α → α
  Contact.Split.ldiag : ∀ (a b : α), self.L a a b = p a b
  Contact.Split.rdiag : ∀ (a b : α), self.R a b b = p a b
  Contact.Split.l : ∀ (a x b y c : α), self.E a b y c a x b y c i j j k k = self.L (p a b) (p x y) c
  Contact.Split.r : ∀ (a b y d c : α), self.E a b y c i i j j k a b y d c = self.R a (p b d) (p y c)
constructor:
  Contact.Split.mk.{u} {α : Type u} {p : α → α → α} {i j k : α} (L R : α → α → α → α)
    (E : α → α → α → α → α → α → α → α → α → α → α → α → α → α → α) (ldiag : ∀ (a b : α), L a a b = p a b)
    (rdiag : ∀ (a b : α), R a b b = p a b) (l : ∀ (a x b y c : α), E a b y c a x b y c i j j k k = L (p a b) (p x y) c)
    (r : ∀ (a b y d c : α), E a b y c i i j j k a b y d c = R a (p b d) (p y c)) : Split p i j k
structure Contact.UnitLaws.{u} {α : Type u} (p : α → α → α) (r : α → α) (e : α) : Prop
number of parameters: 4
fields:
  Contact.UnitLaws.re : r e = e
  Contact.UnitLaws.ep : ∀ (a : α), p e a = r a
  Contact.UnitLaws.pe : ∀ (a : α), p a e = r a
  Contact.UnitLaws.rr : ∀ (a : α), r (r a) = r a
constructor:
  Contact.UnitLaws.mk.{u} {α : Type u} {p : α → α → α} {r : α → α} {e : α} (re : r e = e) (ep : ∀ (a : α), p e a = r a)
    (pe : ∀ (a : α), p a e = r a) (rr : ∀ (a : α), r (r a) = r a) : UnitLaws p r e
@Split.three : ∀ {α : Type u_1} {p : α → α → α} {r : α → α} {e z t : α} (S : Split p t t t),
  Law p r e z →
    S.upper e e t t = e ∧
      (∀ (x : α), S.upper e t e x = S.L e (r x) e) ∧ S.lower z e z t = S.L e z e ∧ S.lower z t t z = z
@Split.four : ∀ {α : Type u_1} {p : α → α → α} {r : α → α} {e z t : α} (S : Split p t t t),
  Law p r e z → ∀ (x : α), S.lowAt e (r x) e (r x) t t = S.L e (r x) e ∧ S.lowAt e (r x) t t e (r x) = r x
@Split.leg1 : ∀ {α : Type u_1} {p : α → α → α} {r : α → α} {e t : α} {T : α → α → Prop} {x y : α} (S : Split p t e e),
  UnitLaws p r e → r x = x → r y = y → Use3 T (S.first x) → T t x → T t y → T x t → T x (S.L x y e)
@Split.leg2 : ∀ {α : Type u_1} {p : α → α → α} {r : α → α} {e t : α} {T : α → α → Prop} {x y : α} (S : Split p e t e),
  UnitLaws p r e → r x = x → r y = y → Use4 T (S.second x y) → T x t → T y t → T t x → T t y → T (S.L x y e) (S.R e x y)
@Split.leg3 : ∀ {α : Type u_1} {p : α → α → α} {r : α → α} {e t : α} {T : α → α → Prop} {x y : α} (S : Split p e e t),
  UnitLaws p r e → r x = x → r y = y → Use3 T (S.third y) → T t y → T x t → T y t → T (S.R e x y) y
@twoPass : ∀ {α : Type u_1} {ι : Type} (T : ι → α → α → Prop) {a b l q : α},
  (∀ (i : ι), Two (Two (T i)) a b) →
    Bridge (fun i => Two (T i)) a b l q →
      (∃ u v, Bridge T a l u v) →
        (∃ u v, Bridge T l q u v) →
          (∃ u v, Bridge T q b u v) →
            ∀ (i j k d f g w s t : ι),
              Three (Three (T i) (T j) (T k)) (Three (T d) (T f) (T g)) (Three (T w) (T s) (T t)) a b
@noNine : ∀ {α : Type u_1} {T S M P : Nat → Rel α} {U : List Nat → Rel α},
  Rules T S M P U →
    ∀ {a b : α},
      ¬Three (Seq S [0, 1, 2, 3, 4, 5, 6, 7, 8]) (U [0, 1, 2, 3, 4, 5, 6, 7, 8]) (Seq P [0, 1, 2, 3, 4, 5, 6, 7, 8]) a
            b →
        ∀ {l q : α},
          (∀ (i : Nat), Two (Two (T i)) a b) →
            Bridge (fun i => Two (T i)) a b l q →
              (∃ u v, Bridge T a l u v) → (∃ u v, Bridge T l q u v) → (∃ u v, Bridge T q b u v) → False
'Contact.Split.three' does not depend on any axioms
'Contact.Split.four' does not depend on any axioms
'Contact.Split.leg1' does not depend on any axioms
'Contact.Split.leg2' does not depend on any axioms
'Contact.Split.leg3' does not depend on any axioms
'Contact.twoPass' does not depend on any axioms
'Contact.noNine' depends on axioms: [propext]
@onlyNine : ∀ {α : Type u_1} {T : Fin 9 → Rel α} {a b l q : α},
  (∀ (i : Fin 9), Two (Two (T i)) a b) →
    ¬Seq T [0, 1, 2, 3, 4, 5, 6, 7, 8] a b →
      Bridge (fun i => Two (T i)) a b l q →
        (∃ u v, Bridge T a l u v) → (∃ u v, Bridge T l q u v) → (∃ u v, Bridge T q b u v) → False
@keep : ∀ {α : Type u_1} {p : α → α → α} {r : α → α} {T : Rel α} {e z x y : α},
  UnitLaws p r e →
    r z = z →
      ∀ (g : α → α → α),
        (∀ (a : α), g a a = r a) →
          (∀ {i j k l : α}, T i k → T j l → T (g i j) (g k l)) →
            (∀ {i j : α}, T i j → T (r i) (r j)) → Inside r T e z x → Inside r T e z y → Inside r T e z (r (g x y))
'Contact.onlyNine' depends on axioms: [propext]
'Contact.keep' does not depend on any axioms

```
