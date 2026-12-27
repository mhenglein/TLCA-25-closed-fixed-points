# split-copies / Replay.lean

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

namespace Contact
universe u v
variable {α : Type u} {ι : Type v}
abbrev Rel (α : Type u) := α → α → Prop
def Then (T U : Rel α) (a b : α) : Prop := ∃ x, T a x ∧ U x b
def Seq (T : ι → Rel α) : List ι → Rel α
  | [] => Eq
  | i :: is => Then (T i) (Seq T is)

def Swap (D E : Rel α) : Prop :=
  ∀ {a b c}, D a b → E b c → ∃ t, E a t ∧ D t c

theorem swapSeq {D E : ι → Rel α} {i : ι} {js : List ι}
    (h : ∀ j ∈ js, Swap (D i) (E j)) :
    Swap (D i) (Seq E js) := by
  induction js with
  | nil =>
    intro a b c hab hbc
    change b = c at hbc
    exact ⟨a,rfl,hbc ▸ hab⟩
  | cons j js ih =>
    intro a b c hab hbc
    obtain ⟨v,hj,hs⟩ := hbc
    obtain ⟨s,h1,h2⟩ := h j (by simp) hab hj
    obtain ⟨t,h3,h4⟩ := ih (fun k hk => h k (by simp [hk])) h2 hs
    exact ⟨t,⟨s,h1,h3⟩,h4⟩

/- Required inputs. S changes a clean pin to an endpoint, P goes from
   an endpoint into a pin, M moves between interior pins.
   The two lists involved in a swap always have different row numbers. -/
structure Rules (T S M P : ι → Rel α) (U : List ι → Rel α) : Prop where
  split : ∀ {i a b}, T i a b → Three (S i) (M i) (P i) a b
  ps : ∀ {i j}, i ≠ j → Swap (P i) (S j)
  ms : ∀ {i j}, i ≠ j → Swap (M i) (S j)
  pu : ∀ {i js}, i ∉ js → Swap (P i) (U js)
  fuse : ∀ {i js a b c}, i ∉ js → M i a b → U js b c → U (i :: js) a c
  diag : ∀ a, U [] a a

theorem pack {T S M P : ι → Rel α} {U : List ι → Rel α}
    (R : Rules T S M P U) {is : List ι} (ns : is.Nodup)
    {a b : α} (g : Seq T is a b) : Three (Seq S is) (U is) (Seq P is) a b := by
  induction is generalizing a with
  | nil =>
    change a = b at g
    exact ⟨a,a,rfl,R.diag a,g⟩
  | cons i js ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp ns
    obtain ⟨y,hy,rest⟩ := g
    obtain ⟨x,v,l,m,r⟩ := R.split hy
    obtain ⟨h,k,xs,us,ps⟩ := ih nd rest
    have ne : ∀ j ∈ js, i ≠ j := by
      intro j hj eq
      exact ni (eq.symm ▸ hj)
    obtain ⟨q,hq,pq⟩ := swapSeq (D:=P) (E:=S) (i:=i) (js:=js)
      (fun j hj => R.ps (ne j hj)) r xs
    obtain ⟨d,hd,md⟩ := swapSeq (D:=M) (E:=S) (i:=i) (js:=js)
      (fun j hj => R.ms (ne j hj)) m hq
    obtain ⟨z,uz,pz⟩ := R.pu ni pq us
    exact ⟨d,z,⟨x,l,hd⟩,R.fuse ni md uz,⟨k,pz,ps⟩⟩

theorem noNine {T S M P : Nat → Rel α} {U : List Nat → Rel α}
    (R : Rules T S M P U) {a b : α}
    (bad : ¬ Three (Seq S [0,1,2,3,4,5,6,7,8]) (U [0,1,2,3,4,5,6,7,8])
      (Seq P [0,1,2,3,4,5,6,7,8]) a b)
    {l q : α} (four : ∀ i, Two (Two (T i)) a b) (init : Bridge (fun i => Two (T i)) a b l q)
    (left : ∃ u v, Bridge T a l u v)
    (mid : ∃ u v, Bridge T l q u v)
    (right : ∃ u v, Bridge T q b u v) : False := by
  obtain ⟨u,v,⟨j,k,h0,h1,h2⟩,⟨d,f,h3,h4,h5⟩,⟨w,s,h6,h7,h8⟩⟩ :=
    twoPass T four init left mid right 0 1 2 3 4 5 6 7 8
  apply bad
  apply pack R (by decide)
  exact ⟨j,h0,k,h1,u,h2,d,h3,f,h4,v,h5,w,h6,s,h7,b,h8,rfl⟩
end Contact

#eval Lean.versionString
namespace Contact
#print Split
#print UnitLaws
#check @Split.three
#check @Split.four
#check @Split.leg1
#check @Split.leg2
#check @Split.leg3
#check @twoPass
#check @noNine
#print axioms Split.three
#print axioms Split.four
#print axioms Split.leg1
#print axioms Split.leg2
#print axioms Split.leg3
#print axioms twoPass
#print axioms noNine

universe u
variable {α : Type u}
theorem onlyNine {T : Fin 9 → Rel α} {a b l q : α}
    (four : ∀ i, Two (Two (T i)) a b)
    (bad : ¬ Seq T [0,1,2,3,4,5,6,7,8] a b)
    (init : Bridge (fun i => Two (T i)) a b l q)
    (left : ∃ u v, Bridge T a l u v)
    (mid : ∃ u v, Bridge T l q u v)
    (right : ∃ u v, Bridge T q b u v) : False := by
  obtain ⟨u,v,⟨j,k,h0,h1,h2⟩,⟨d,f,h3,h4,h5⟩,⟨w,s,h6,h7,h8⟩⟩ :=
    twoPass T four init left mid right 0 1 2 3 4 5 6 7 8
  exact bad ⟨j,h0,k,h1,u,h2,d,h3,f,h4,v,h5,w,h6,s,h7,b,h8,rfl⟩

def Inside (r : α → α) (T : Rel α) (e z x : α) := r x = x ∧ T e x ∧ T x z
theorem keep {p : α → α → α} {r : α → α} {T : Rel α} {e z x y : α}
    (h : UnitLaws p r e) (hz : r z = z)
    (g : α → α → α) (diag : ∀ a, g a a = r a)
    (cg : ∀ {i j k l}, T i k → T j l → T (g i j) (g k l))
    (cr : ∀ {i j}, T i j → T (r i) (r j))
    (hx : Inside r T e z x) (hy : Inside r T e z y) :
    Inside r T e z (r (g x y)) := by
  have a := cr (cg hx.2.1 hy.2.1)
  have b := cr (cg hx.2.2 hy.2.2)
  rw [diag,h.re,h.re] at a
  rw [diag,hz,hz] at b
  exact ⟨h.rr _,a,b⟩
#check @onlyNine
#check @keep
#print axioms onlyNine
#print axioms keep
end Contact

```
