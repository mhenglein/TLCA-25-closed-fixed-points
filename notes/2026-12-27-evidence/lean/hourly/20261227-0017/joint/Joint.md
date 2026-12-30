# Joint.lean

Historical Lean input for hourly/20261227-0017/joint. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Joint
open Phase
variable {X U : Type}

def front := [true,false,false]
def back := [false,false,true,true]

inductive Walk : W X → List Bool → W X → Prop where
 | nil {w} : Walk w [] w
 | cons {w y z d s} : Entry d y w → Walk y s z → Walk w (d::s) z

def Tree : Nat → W X → Prop
 | 0, _ => True
 | n+1, w => ∃ y, Walk w front y ∧
     ∀ d : Bool, ∃ z, Walk y (d :: back) z ∧ Tree n z

-- Contains at its surface or deeper.
inductive Contains : W X → Prop where
 | root {w} : Tree 1 w → Contains w
 | inner {w y d} : Entry d y w → Contains y → Contains w

-- One enclosing bracket before a complete block.
def Safe (w : W X) := ∀ d y, Entry d y w → ¬ Contains y

theorem up {w y : W X} {s : List Bool} (h : Walk w s y) (c : Contains y) :
    Contains w := by
  induction h with
  | nil => exact c
  | cons e _ ih => exact .inner e (ih c)

theorem one {n : Nat} {w : W X} (h : Tree (n+1) w) : Tree 1 w := by
  rw [Tree] at h ⊢
  obtain ⟨y,e,g⟩ := h
  refine ⟨y,e,fun d => ?_⟩
  obtain ⟨z,f,_⟩ := g d
  exact ⟨z,f,by simp [Tree]⟩

theorem mapEntry (a : U → W X) {w v : W U} {d : Bool} (e : Entry d v w) :
    Entry d (sub a v) (sub a w) := by
  induction e with
  | here => exact .here
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem mapWalk (a : U → W X) {w v : W U} {s : List Bool} (e : Walk w s v) :
    Walk (sub a w) s (sub a v) := by
  induction e with
  | nil => exact .nil
  | cons f _ ih => exact .cons (mapEntry a f) ih

theorem recover (a : U → W X) (safe : ∀ u, Safe (a u)) (w : W U)
    {d : Bool} {v : W X} (e : Entry d v (sub a w)) (c : Contains v) :
    ∃ r, Entry d r w ∧ v = sub a r := by
  induction w with
  | leaf u => exact (safe u d v e c).elim
  | cat l r il ir =>
    simp only [sub] at e
    cases e with
    | left h =>
      obtain ⟨s,f,g⟩ := il h
      exact ⟨s,.left f,g⟩
    | right h =>
      obtain ⟨s,f,g⟩ := ir h
      exact ⟨s,.right f,g⟩
  | box b u ih =>
    simp only [sub] at e
    cases e
    exact ⟨u,.here,rfl⟩

theorem liftWalk (a : U → W X) (safe : ∀ u, Safe (a u)) (w : W U)
    {s : List Bool} {v : W X} (e : Walk (sub a w) s v) (c : Contains v) :
    ∃ r, Walk w s r ∧ v = sub a r := by
  induction s generalizing w with
  | nil => cases e; exact ⟨w,.nil,rfl⟩
  | cons d t ih =>
    cases e with
    | cons hd tl =>
      obtain ⟨r,h,rfl⟩ := recover a safe w hd (up tl c)
      obtain ⟨q,f,g⟩ := ih r tl
      exact ⟨q,.cons h f,g⟩

theorem trim (a b : U → W X) (safe : ∀ u, Safe (a u)) (n : Nat) (w : W U)
    (h : Tree (n+1) (sub a w)) : Tree n (sub b w) := by
  induction n generalizing w with
  | zero => simp [Tree]
  | succ n ih =>
    rw [Tree] at h ⊢
    obtain ⟨y,hy,g⟩ := h
    obtain ⟨v,hv,tv⟩ := g false
    obtain ⟨r,h,rfl⟩ := liftWalk a safe w hy (up hv (.root (one tv)))
    refine ⟨sub b r,mapWalk b h,fun d => ?_⟩
    obtain ⟨z,e,tz⟩ := g d
    obtain ⟨q,f,rfl⟩ := liftWalk a safe r e (.root (one tz))
    exact ⟨sub b q,mapWalk b f,ih q tz⟩

#print axioms trim
end Joint

namespace Joint
open Phase
variable {X U : Type}
theorem oldBlock {x y : W X} (m : Supply x y) {n : Nat} (h : Tree n x) :
    Tree (n+1) y := by
  rw [Tree]
  refine ⟨m.dj,.cons m.sUse (.cons m.rOut (.cons m.jOut .nil)),fun d => ?_⟩
  have e : Entry d m.md m.dj := by cases d; exact m.dOut; exact m.dUse
  exact ⟨x,.cons e (.cons m.lOut (.cons m.iOut (.cons m.mHead (.cons m.xHead .nil)))),h⟩

theorem oldTree (old : Nat → W X) (n : Nat)
    (steps : ∀ k, k < n → Supply (old k) (old (k+1))) : Tree n (old n) := by
  induction n with
  | zero => simp [Tree]
  | succ k ih => exact oldBlock (steps k (by omega)) (ih (fun l hl => steps l (by omega)))

theorem drop (a b : U → W X) (safe : ∀ u, Safe (a u)) (history : Nat → W X)
    (j : Nat) (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (n : Nat) (t : Tree n (history j)) : Tree (n-j) (history 0) := by
  induction j generalizing n with
  | zero => exact t
  | succ j ih =>
    cases n with
    | zero => simp [Tree]
    | succ n =>
      obtain ⟨w,hw,hw'⟩ := links j (by omega)
      rw [hw] at t
      have r := trim a b safe n w t
      rw [← hw'] at r
      simpa using ih (fun k hk => links k (by omega)) n r

theorem entryDepth {w v : W X} {d : Bool} (h : Entry d v w)
    {p : Nat} (f : Hist p w) : ∃ q, q < p ∧ Hist q v := by
  induction f with
  | start x => cases h
  | keep _ ih =>
    obtain ⟨q,hq,g⟩ := ih h
    exact ⟨q,by omega,g⟩
  | transfer _ b _ il _ ir =>
    cases h with
    | left hl => exact il hl
    | right ht =>
      cases ht with
      | right hr => exact ir hr
      | left hb => cases hb; exact ⟨_,Nat.lt_succ_self _,b⟩

theorem walkDepth {w v : W X} {s : List Bool} (h : Walk w s v) {p : Nat}
    (f : Hist p w) : ∃ q, q + s.length ≤ p ∧ Hist q v := by
  induction h generalizing p with
  | nil => exact ⟨p,by simp,f⟩
  | cons h _ ih =>
    obtain ⟨r,hr,u⟩ := entryDepth h f
    obtain ⟨q,hq,v⟩ := ih u
    exact ⟨q,by simp; omega,v⟩

theorem price {n p : Nat} {w : W X} (e : Tree n w) (f : Hist p w) : 8*n ≤ p := by
  induction n generalizing p w with
  | zero => omega
  | succ k ih =>
    rw [Tree] at e
    obtain ⟨y,h,g⟩ := e
    obtain ⟨z,l,t⟩ := g false
    obtain ⟨q,hq,hist⟩ := walkDepth h f
    obtain ⟨r,hr,hist'⟩ := walkDepth l hist
    have := ih t hist'
    simp [front, back] at hq hr
    omega

theorem needed (a b : U → W X) (history old : Nat → W X)
    {j r t p i d : Nat} (start : Hist p (history 0))
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (steps : ∀ k, k < t-1 → Supply (old k) (old (k+1)))
    (endpoint : old (t-1) = history j) (cut : j < r) (floor : r+i+1 ≤ d+t)
    (delay : p < 8*(i+1-d)) : ∃ u, ¬ Safe (a u) := by
  apply Classical.byContradiction
  intro miss
  have safe : ∀ u, Safe (a u) := fun u => Classical.byContradiction (fun h => miss ⟨u,h⟩)
  have e := oldTree old (t-1) steps
  rw [endpoint] at e
  have h := price (drop a b safe history j links _ e) start
  omega

#print axioms oldBlock
#print axioms price
#print axioms needed
end Joint

namespace Joint
open Phase
variable {X : Type}
def Fork (w : W X) := ∀ d : Bool, ∃ z, Walk w (d::back) z
def Clear (w : W X) := ∀ s v, Walk w s v → ¬ Fork v

theorem clearStep {v w : W X} {d : Bool} (c : Clear w) (h : Entry d v w) : Clear v :=
  fun _ _ f => c _ _ (.cons h f)

theorem clearSafe {w : W X} (c : Clear w) : Safe w := by
  have none : ∀ v : W X, Contains v → ¬ Clear v := by
    intro v h
    induction h with
    | root t =>
      intro e
      rw [Tree] at t
      obtain ⟨y,h,g⟩ := t
      apply e _ _ h
      intro d
      obtain ⟨z,l,_⟩ := g d
      exact ⟨z,l⟩
    | inner a _ ih => exact fun g => ih (clearStep g a)
  exact fun _ _ e h => none _ h (clearStep c e)

theorem assemble {w : W X} (self : ¬ Fork w)
    (all : ∀ d y, Entry d y w → Clear y) : Clear w := by
  intro s v h
  cases h with
  | nil => exact self
  | cons e f => exact all _ _ e _ _ f

theorem wrap {w : W X} (c : Clear w) (d : Bool) : Clear (.box d w) := by
  apply assemble
  · intro h
    obtain ⟨z,e⟩ := h (!d)
    cases e with
    | cons hd _ => cases d <;> cases hd
  · intro b v e
    cases e
    exact c

structure Profile (w : W X) : Prop where
  clean : ∀ d y, Entry d y w → Clear y
  noRA : ∀ y, Entry false y w → ∀ z, Entry true z y → False
  noARRA : ∀ y, Entry true y w → ∀ z, Walk y [false,false,true] z → False

theorem rootClear {w : W X} (a : Profile w) : Clear w := by
  apply assemble _ a.clean
  intro fork
  obtain ⟨z,e⟩ := fork true
  cases e with
  | cons h t =>
    cases t with
    | cons j u =>
      cases u with
      | cons k v =>
        cases v with
        | cons l _ => exact a.noARRA _ h _ (.cons j (.cons k (.cons l .nil)))

theorem atom (x : X) : Profile (.leaf x) :=
  ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem join {l r : W X} (a : Profile l) (b : Profile r) : Profile (.cat l r) := by
  constructor
  · intro d y e
    cases e with
    | left h => exact a.clean _ _ h
    | right h => exact b.clean _ _ h
  · intro y e
    cases e with
    | left h => exact a.noRA _ h
    | right h => exact b.noRA _ h
  · intro y e
    cases e with
    | left h => exact a.noARRA _ h
    | right h => exact b.noARRA _ h

-- Letter-free projection. Arbitrary individual letters may be added with atom/join.
def A (w : W X) := W.box true w
def R (w : W X) := W.box false w

theorem doubleR {v : W X} (c : Clear v) : Profile (R (R v)) := by
  unfold R
  constructor
  · intro d y h; cases h; exact wrap c false
  · intro y h; cases h; intro z e; cases e
  · intro y h; cases h

theorem doubleA {v : W X} (c : Clear v) : Profile (A (A v)) := by
  unfold A
  constructor
  · intro d y h; cases h; exact wrap c true
  · intro y h; cases h
  · intro y h; cases h; intro z e; cases e with
    | cons hd _ => cases hd

theorem ar {v : W X} (c : Profile v) : Profile (A (R v)) := by
  unfold A R
  constructor
  · intro d y h; cases h; exact wrap (rootClear c) false
  · intro y h; cases h
  · intro y h; cases h; intro z e
    cases e with
    | cons hd tl =>
      cases hd
      cases tl with
      | cons h t =>
        cases t with
        | cons j _ => exact c.noRA _ h _ j

-- Bracket forest after the four steps at each R pi R. Outer labels only.
def layer (v : W X) := W.cat (R (R v)) (.cat (R (R (A v))) (.cat (A (A v)) (.cat (A (R v)) v)))
def relay (x : X) : Nat → W X
 | 0 => A (R (.leaf x))
 | n+1 => layer (relay x n)

theorem layers (x : X) (n : Nat) : Profile (relay x n) := by
  induction n with
  | zero => exact ar (atom x)
  | succ n ih =>
    have c := rootClear ih
    exact join (doubleR c) (join (doubleR (wrap c true)) (join (doubleA c) (join (ar ih) ih)))

theorem safeRelay (x : X) (n : Nat) : Safe (relay x n) :=
  clearSafe (rootClear (layers x n))

#print axioms safeRelay
end Joint

```
