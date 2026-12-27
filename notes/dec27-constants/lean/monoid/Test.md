# monoid / Test.lean

[Historical input and replay instructions](../../README.md#replay). Extract with the original name. Some inputs are fragments or failed attempts.

```lean
import Init
/- If an actual two-colour split is available, how many arrows are needed
   to place its (e,z) corner? Addresses and all unused inputs are explicit.
   Carrier here is the whole closed quotient, not just the monoid. -/
namespace Contact
universe u
variable {α : Type u}
structure Law (p : α → α → α) (r : α → α) (e z : α) : Prop where
  rr : ∀ x, r (r x) = r x
  re : r e = e
  rz : r z = z
  ep : ∀ a, p e a = r a
  pe : ∀ a, p a e = r a
  zp : ∀ a, p z a = z
  pz : ∀ a, p a z = z

structure Split (p : α → α → α) (i j k : α) where
  L : α → α → α → α
  R : α → α → α → α
  E : α → α → α → α → α → α → α → α → α → α → α → α → α → α → α
  ldiag : ∀ a b, L a a b = p a b
  rdiag : ∀ a b, R a b b = p a b
  l : ∀ a x b y c, E a b y c a x b y c i j j k k = L (p a b) (p x y) c
  r : ∀ a b y d c, E a b y c i i j j k a b y d c = R a (p b d) (p y c)

variable {p : α → α → α} {r : α → α} {e z t : α}

namespace Split
def upper (S : Split p t t t) (e u v w : α) : α :=
  S.E e e e e v w v v v u u u u u

def lower (S : Split p t t t) (z u v w : α) : α :=
  S.E u u z u u u u v u t t w w t

theorem three (S : Split p t t t) (h : Law p r e z) :
    S.upper e e t t = e ∧
    (∀ x, S.upper e t e x = S.L e (r x) e) ∧
    S.lower z e z t = S.L e z e ∧ S.lower z t t z = z := by
  have ee : p e e = e := (h.ep e).trans h.re
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold upper
    rw [S.r e e e e e, ee, S.rdiag, ee]
  · intro x
    unfold upper
    rw [S.l e x e e e, ee, h.pe x]
  · unfold lower
    rw [S.l e e e z e, ee, h.pz e]
  · unfold lower
    rw [S.r t t z z t, h.pz, h.zp, S.rdiag, h.pz]

theorem upper_e (S : Split p t t t) (h : Law p r e z) :
    S.upper e t e z = S.L e z e := by
  rw [(S.three h).2.1, h.rz]

/- With both directions allowed, both endpoints can vary. -/
def lowAt (S : Split p t t t) (e x a b c d : α) : α :=
  S.E e e x e a a a b a c c d d c

theorem four (S : Split p t t t) (h : Law p r e z) (x : α) :
    S.lowAt e (r x) e (r x) t t = S.L e (r x) e ∧
    S.lowAt e (r x) t t e (r x) = r x := by
  have ee : p e e = e := (h.ep e).trans h.re
  have rr := h.rr x
  constructor
  · unfold lowAt
    rw [S.l e e e (r x) e, ee, h.ep, rr]
  · unfold lowAt
    rw [S.r e e (r x) (r x) e, h.ep, h.pe, S.rdiag, h.ep, rr, rr]
end Split
end Contact

namespace Contact
universe u
variable {α : Type u} {p : α → α → α} {r : α → α} {e z t : α}

structure UnitLaws (p : α → α → α) (r : α → α) (e : α) : Prop where
  re : r e = e
  ep : ∀ a, p e a = r a
  pe : ∀ a, p a e = r a
  rr : ∀ a, r (r a) = r a

def Use3 (T : α → α → Prop) (g : α → α → α → α) : Prop :=
  ∀ {i j k l m n}, T i l → T j m → T k n → T (g i j k) (g l m n)
def Use4 (T : α → α → Prop) (g : α → α → α → α → α) : Prop :=
  ∀ {i j k l m n o q}, T i m → T j n → T k o → T l q → T (g i j k l) (g m n o q)

namespace Split
def first (S : Split p t e e) (x a b c : α) : α :=
  S.E x e e e a b e e e c e e e e
def second (S : Split p e t e) (x y a b c d : α) : α :=
  S.E e x y e e e a b e e c d e e
def third (S : Split p e e t) (y a b c : α) : α :=
  S.E e e e y e e e e a e e e b c

variable {T : α → α → Prop} {x y : α}
theorem leg1 (S : Split p t e e) (h : UnitLaws p r e) (hx : r x = x) (hy : r y = y)
    (compatible : Use3 T (S.first x)) (tx : T t x) (ty : T t y) (xt : T x t) :
    T x (S.L x y e) := by
  have ee : p e e = e := (h.ep e).trans h.re
  have H := compatible tx ty xt
  unfold first at H
  rw [S.r x e e e e, S.l x y e e e, ee, S.rdiag,
      h.pe, hx, h.pe, hy] at H
  exact H

theorem leg2 (S : Split p e t e) (h : UnitLaws p r e) (hx : r x = x) (hy : r y = y)
    (compatible : Use4 T (S.second x y)) (xt : T x t) (yt : T y t)
    (tx : T t x) (ty : T t y) : T (S.L x y e) (S.R e x y) := by
  have H := compatible xt yt tx ty
  unfold second at H
  rw [S.l e e x y e, S.r e x y e e, h.ep x, h.ep y, h.pe x, h.pe y, hx, hy] at H
  exact H

theorem leg3 (S : Split p e e t) (h : UnitLaws p r e) (hx : r x = x) (hy : r y = y)
    (compatible : Use3 T (S.third y)) (ty : T t y) (xt : T x t) (yt : T y t) :
    T (S.R e x y) y := by
  have ee : p e e = e := (h.ep e).trans h.re
  have H := compatible ty xt yt
  unfold third at H
  rw [S.r e e e x y, S.l e e e e y, ee, S.ldiag, h.ep x, h.ep y, hx, hy] at H
  exact H
end Split

def Two (T : α → α → Prop) (x y : α) : Prop := ∃ v, T x v ∧ T v y
def Three (T U V : α → α → Prop) (x y : α) : Prop :=
  ∃ l q, T x l ∧ U l q ∧ V q y

/- The two intermediate outputs must work at once, but are allowed to
   depend on this pair x,y and on the finite set of tests. -/
def Bridge {ι : Type} (T : ι → α → α → Prop) (x y l q : α) : Prop :=
  ∀ i, Two (T i) x y → T i x l ∧ T i l q ∧ T i q y

theorem expand {ι : Type} (T : ι → α → α → Prop) {x y u v : α}
    (c : Bridge T x y u v)
    (i j k : ι) (hi : Two (T i) x y) (hj : Two (T j) x y) (hk : Two (T k) x y) :
    Three (T i) (T j) (T k) x y :=
  ⟨u,v,(c i hi).1,(c j hj).2.1,(c k hk).2.2⟩

theorem twoPass {ι : Type} (T : ι → α → α → Prop) {a b l q : α}
    (four : ∀ i, Two (Two (T i)) a b) (init : Bridge (fun i => Two (T i)) a b l q)
    (left : ∃ u v, Bridge T a l u v)
    (mid : ∃ u v, Bridge T l q u v)
    (right : ∃ u v, Bridge T q b u v)
    (i j k d f g w s t : ι) :
    Three (Three (T i) (T j) (T k)) (Three (T d) (T f) (T g))
          (Three (T w) (T s) (T t)) a b := by
  obtain ⟨_,_,u⟩ := left
  obtain ⟨_,_,v⟩ := mid
  obtain ⟨_,_,z⟩ := right
  exact ⟨l,q, expand T u i j k (init i (four i)).1 (init j (four j)).1 (init k (four k)).1,
    expand T v d f g (init d (four d)).2.1 (init f (four f)).2.1 (init g (four g)).2.1,
    expand T z w s t (init w (four w)).2.2 (init s (four s)).2.2 (init t (four t)).2.2⟩
end Contact

```
