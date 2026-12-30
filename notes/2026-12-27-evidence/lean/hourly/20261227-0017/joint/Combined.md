# Combined.lean

Historical Lean input for hourly/20261227-0017/joint. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace Phase

-- Does each actual split force a suffix edge on a chosen ordered path?
inductive W (X : Type) where
  | leaf (x : X)
  | cat (l r : W X)
  | box (a : Bool) (inner : W X)

variable {X U : Type}
def sub (f : U → W X) : W U → W X
  | .leaf u => f u
  | .cat l r => .cat (sub f l) (sub f r)
  | .box b w => .box b (sub f w)

inductive Path : W X → List Bool → X → Prop where
  | leaf (x : X) : Path (.leaf x) [] x
  | left {l r s x} : Path l s x → Path (.cat l r) s x
  | right {l r s x} : Path r s x → Path (.cat l r) s x
  | box {w s x b} : Path w s x → Path (.box b w) (b :: s) x

theorem peel (a b : U → W X) (dest : U → X) (hb : ∀ u, Path (b u) [] (dest u))
    (w : W U) {s : List Bool} {x : X} (hp : Path (sub a w) s x) :
    ∃ (u : U) (t v : List Bool), s = t ++ v ∧ Path (a u) v x ∧ Path (sub b w) t (dest u) := by
  induction w generalizing s with
  | leaf u => exact ⟨u, [], s, rfl, hp, hb u⟩
  | cat l r il ir =>
    simp only [sub] at hp ⊢
    cases hp with
    | left h =>
      obtain ⟨u,t,v,e,f,g⟩ := il h
      exact ⟨u,t,v,e,f,.left g⟩
    | right h =>
      obtain ⟨u,t,v,e,f,g⟩ := ir h
      exact ⟨u,t,v,e,f,.right g⟩
  | box c w ih =>
    simp only [sub] at hp ⊢
    cases hp with
    | box h =>
      obtain ⟨u,t,v,e,f,g⟩ := ih h
      exact ⟨u,c::t,v,by rw [e]; rfl,f,.box g⟩

-- The certificate is finite for a periodic prefix language with a finite state.
theorem charge (a b : U → W X) (dest : U → X) (hb : ∀ u, Path (b u) [] (dest u))
    (allowed : List Bool → Prop)
    (pref : ∀ t v, allowed (t ++ v) → allowed t)
    (pot : X → List Bool → Nat) (K p : Nat) (bound : ∀ x s, pot x s ≤ K)
    (localBound : ∀ u t v x, allowed (t ++ v) → Path (a u) v x →
      v.length + pot x (t ++ v) ≤ 8 + pot (dest u) t)
    (history : Nat → W X)
    (start : ∀ s x, Path (history 0) s x → s.length ≤ p)
    (j : Nat)
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (s : List Bool) (x : X) (valid : allowed s) (hit : Path (history j) s x) :
    s.length + pot x s ≤ 8*j + p + K := by
  induction j generalizing s x with
  | zero =>
    have := start s x hit
    have := bound x s
    omega
  | succ k ih =>
    obtain ⟨w, hw, hw'⟩ := links k (by omega)
    rw [hw] at hit
    obtain ⟨u,t,v,rfl,f,g⟩ := peel a b dest hb w hit
    rw [← hw'] at g
    have left := ih (fun i hi => links i (by omega)) t _ (pref t v valid) g
    have right := localBound u t v x valid f
    rw [List.length_append]
    omega

theorem noSwitch {j r t i d p K len : Nat}
    (cut : j < r) (floor : r+i+1 ≤ d+t) (sizes : p+K < 8*(i+1-d))
    (nested : 8*(t-1) ≤ len) (price : len ≤ 8*j+p+K) : False := by
  omega

theorem budget (n : Nat) (hn : 11 ≤ n) : 16*n*n + 9*n < 8 * 2^n := by
  have shifted : ∀ k : Nat, 16*(11+k)*(11+k) + 9*(11+k) < 8 * 2^(11+k) := by
   intro k
   induction k with
   | zero => decide
   | succ k ih =>
    rw [Nat.add_succ, Nat.pow_succ]
    rw [Nat.succ_eq_add_one (11+k)]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at *
    omega
  simpa only [Nat.add_sub_of_le hn] using shifted (n-11)

theorem fits {p K i d n N : Nat} (hn : 11 ≤ n) (hp : p ≤ n)
    (hs : N ≤ n) (hk : K ≤ 16*N*p) (hh : d ≤ p) (hi : 2^n ≤ i+1) :
    p + K < 8 * (i+1-d) := by
  have b := budget n hn
  have m := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hs) hp
  omega

-- A particular occurrence supports both choices at each previous opening.
-- true is A, false is R.
def block (d : Bool) : List Bool :=
  [true, false, false, d, false, false, true, true]

def demand (choices : List Bool) := choices.flatMap block

theorem size (choices : List Bool) : (demand choices).length = 8*choices.length := by
  induction choices with
  | nil => rfl
  | cons c cs ih =>
    change (block c ++ demand cs).length = 8*(cs.length+1)
    rw [List.length_append, ih]
    have h : (block c).length = 8 := rfl
    omega

theorem branch (old : Nat → W X) (c : X) (zero : Path (old 0) [] c)
    (choices : List Bool)
    (steps : ∀ k, k < choices.length → ∀ s d, Path (old k) s c → Path (old (k+1)) (block d ++ s) c) : Path (old choices.length) (demand choices) c := by
  induction choices with
  | nil => exact zero
  | cons d cs ih =>
    simp only [List.length_cons] at steps
    exact steps cs.length (by omega) _ d (ih (fun k hk => steps k (by omega)))

theorem exclude (a b : U → W X) (dest : U → X) (hb : ∀ u, Path (b u) [] (dest u))
    (allowed : List Bool → Prop)
    (pref : ∀ t v, allowed (t ++ v) → allowed t)
    (pot : X → List Bool → Nat) (K p : Nat) (bound : ∀ x s, pot x s ≤ K)
    (localBound : ∀ u t v x, allowed (t ++ v) → Path (a u) v x →
      v.length + pot x (t ++ v) ≤ 8 + pot (dest u) t)
    (history : Nat → W X)
    (start : ∀ s x, Path (history 0) s x → s.length ≤ p)
    (j r t i d N n : Nat)
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (old : Nat → W X) (c : X) (zero : Path (old 0) [] c)
    (steps : ∀ k, k < t-1 → ∀ s z, Path (old k) s c → Path (old (k+1)) (block z ++ s) c)
    (endpt : old (t-1) = history j) (choices : List Bool)
    (length : choices.length = t-1) (valid : allowed (demand choices))
    (cut : j < r) (floor : r+i+1 ≤ d+t)
    (hn : 11 ≤ n) (hp : p ≤ n) (hs : N ≤ n)
    (hk : K ≤ 16*N*p) (hh : d ≤ p) (hi : 2^n ≤ i+1) : False := by
  have observed := branch old c zero choices (fun k hk => steps k (by omega))
  rw [length,endpt] at observed
  have upper := charge a b dest hb allowed pref pot K p bound localBound history start j links _ c valid observed
  have h := size choices
  rw [length] at h
  exact noSwitch (len := (demand choices).length) cut floor (fits hn hp hs hk hh hi) (by omega) (by omega)

#print axioms size
#print axioms branch
#print axioms exclude
#print axioms budget
#print axioms fits
#print axioms peel
#print axioms charge
#print axioms noSwitch
end Phase
namespace Phase

-- A finite cycle of symbols is indexed by residues below m.
def segment (m : Nat) (z : Nat → Bool) (start : Nat) (w : List Bool) : Prop :=
  ∀ i (hi : i < w.length), w[i] = z ((start+i)%m)

def allowedPrefix (m : Nat) (z : Nat → Bool) (w : List Bool) : Prop :=
  segment m z 0 w

theorem prefixClosed {m : Nat} {z : Nat → Bool} (t v : List Bool)
    (h : allowedPrefix m z (t ++ v)) : allowedPrefix m z t := by
  intro i hi
  have r := h i (by simp; omega)
  rw [List.getElem_append_left hi] at r
  exact r

theorem suffixMatch {m : Nat} {z : Nat → Bool} (t v : List Bool)
    (h : allowedPrefix m z (t ++ v)) : segment m z (t.length % m) v := by
  intro i hi
  have r := h (t.length+i) (by simp; omega)
  simpa only [List.getElem_append_right (Nat.le_add_right t.length i),
    Nat.add_sub_cancel_left, Nat.zero_add, Nat.mod_add_mod] using r

variable {X U : Type}
-- The edge starts just AFTER the matched segment, removing that segment.
def certificate (m : Nat) (z : Nat → Bool) (a : U → W X) (dest : U → X)
    (P : X → Nat → Nat) : Prop :=
  ∀ (u : U) (l : Nat), l < m → ∀ v x, Path (a u) v x → segment m z l v →
    v.length + P x ((l+v.length)%m) ≤ 8 + P (dest u) l

def potential (m : Nat) (P : X → Nat → Nat) (x : X) (s : List Bool) :=
  P x (s.length % m)

theorem graphToWord {m K : Nat} (hm : 0 < m) (z : Nat → Bool)
    (a : U → W X) (dest : U → X) (P : X → Nat → Nat)
    (hp : ∀ x l, l < m → P x l ≤ K) (hc : certificate m z a dest P) :
    (∀ x s, potential m P x s ≤ K) ∧
    (∀ u t v x, allowedPrefix m z (t ++ v) → Path (a u) v x →
      v.length + potential m P x (t ++ v) ≤ 8 + potential m P (dest u) t) := by
  constructor
  · intro x s
    exact hp _ _ (Nat.mod_lt _ hm)
  · intro u t v x h f
    have e := hc u (t.length % m) (Nat.mod_lt _ hm) v x f (suffixMatch t v h)
    simpa only [potential, List.length_append, Nat.mod_add_mod] using e

#print axioms graphToWord
#print axioms prefixClosed
end Phase
namespace Phase

variable {X : Type}
-- The binder from this round is a label from the preceding round.
-- Left and right fields may each use several transfers of the current round.
inductive Hist : Nat → W X → Prop where
  | start (x : X) : Hist 0 (.leaf x)
  | keep {n w} : Hist n w → Hist (n+1) w
  | transfer {n l b r z} : Hist (n+1) l → Hist n b → Hist (n+1) r →
      Hist (n+1) (.cat l (.cat (.box z b) r))

theorem outer {w : W X} {n : Nat} (h : Hist n w) : ∃ c, Path w [] c := by
  induction h with
  | start x => exact ⟨x,.leaf x⟩
  | keep _ ih => exact ih
  | transfer _ _ _ _ _ hr =>
    obtain ⟨c,hc⟩ := hr
    exact ⟨c,.right (.right hc)⟩

theorem depth {w : W X} {n : Nat} (h : Hist n w) {s : List Bool} {x : X}
    (f : Path w s x) : s.length ≤ n := by
  induction h generalizing s with
  | start y => cases f; exact Nat.le_refl _
  | keep _ ih => exact Nat.le.step (ih f)
  | transfer _ _ _ il ib ir =>
    cases f with
    | left hl => exact il hl
    | right ht =>
      cases ht with
      | right hr => exact ir hr
      | left hb =>
        cases hb with
        | box hsub => exact Nat.succ_le_succ (ib hsub)

#print axioms outer
#print axioms depth
end Phase

namespace Phase
variable {X : Type}
-- The selected bracket is at outer level. Concatenation may add other material.
inductive Entry (a : Bool) (inner : W X) : W X → Prop where
  | here : Entry a inner (.box a inner)
  | left {l r} : Entry a inner l → Entry a inner (.cat l r)
  | right {l r} : Entry a inner r → Entry a inner (.cat l r)

theorem descend {a : Bool} {v w : W X} (e : Entry a v w)
    {s : List Bool} {x : X} (h : Path v s x) : Path w (a::s) x := by
  induction e with
  | here => exact .box h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

structure Supply (old next : W X) where
  bm : W X
  mi : W X
  ml : W X
  md : W X
  dj : W X
  dr : W X
  ds : W X
  xHead : Entry true old bm
  mHead : Entry true bm mi
  iOut : Entry false mi ml
  lOut : Entry false ml md
  dOut : Entry false md dj
  dUse : Entry true md dj
  jOut : Entry false dj dr
  rOut : Entry false dr ds
  sUse : Entry true ds next

theorem inherited {v w : W X} (e : Supply v w) {s : List Bool} {x : X}
    (d : Bool) (h : Path v s x) : Path w (block d ++ s) x := by
  have hd : Entry d e.md e.dj := by cases d; exact e.dOut; exact e.dUse
  exact descend e.sUse (descend e.rOut (descend e.jOut (descend hd (descend e.lOut
    (descend e.iOut (descend e.mHead (descend e.xHead h)))))))

#print axioms inherited
end Phase

namespace Phase
variable {X U : Type}
theorem graphExcludes
    (a b : U → W X) (dest : U → X) (hb : ∀ u, Path (b u) [] (dest u))
    (p K m : Nat) (hm : 0 < m) (z : Nat → Bool)
    (P : X → Nat → Nat) (hp : ∀ x l, l < m → P x l ≤ K) (hc : certificate m z a dest P)
    (history : Nat → W X) (start : Hist p (history 0))
    (j r t i d N n : Nat)
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (old : Nat → W X) (q : Nat) (init : Hist q (old 0))
    (moves : ∀ k, k < t-1 → Supply (old k) (old (k+1)))
    (endpt : old (t-1) = history j) (choices : List Bool)
    (length : choices.length = t-1) (valid : allowedPrefix m z (demand choices))
    (cut : j < r) (floor : r+i+1 ≤ d+t)
    (hn : 11 ≤ n) (ha : p ≤ n) (hs : N ≤ n)
    (hk : K ≤ 16*N*p) (hh : d ≤ p) (hi : 2^n ≤ i+1) : False := by
  obtain ⟨bound,lb⟩ := graphToWord hm z a dest P hp hc
  obtain ⟨x,orig⟩ := outer init
  exact exclude a b dest hb (allowedPrefix m z) prefixClosed (potential m P) K p
    bound lb history (fun _ _ h => depth start h) j r t i d N n links old x orig
    (fun k h _ w => inherited (moves k h) w)
    endpt choices length valid cut floor hn ha hs hk hh hi

#print axioms graphExcludes
end Phase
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
namespace Joint
open Phase
variable {X U : Type}
-- Demand is indexed by how many bracket edges are still required INSIDE
-- the chosen edge. The sequence, read backwards, is A A R R * R R A.
def asks (n : Nat) (d : Bool) : Prop :=
  n%8 = 4 ∨ d = decide (n%8 = 0 ∨ n%8 = 1 ∨ n%8 = 7)

def Need : Nat → W X → Prop
 | 0, _ => True
 | n+1, w => ∀ d, asks n d → ∃ y, Entry d y w ∧ Need n y

def Pays (a b : W X) := ∀ (n : Nat) (d : Bool), asks n d →
  ∀ v, Entry d v a → Need (n+8) v → ∃ z, Entry d z b ∧ Need n z

theorem frequency (k : Nat) (d : Bool) : asks (k+8) d ↔ asks k d := by
  simp [asks]

theorem subPay (a b : U → W X) (pays : ∀ u, Pays (a u) (b u))
    (n : Nat) (w : W U) (t : Need (n+8) (sub a w)) : Need n (sub b w) := by
  induction n generalizing w with
  | zero => simp [Need]
  | succ k ih =>
    rw [show k+1+8 = k+8+1 by omega,Need] at t
    rw [Need]
    intro d hd
    obtain ⟨y,e,f⟩ := t d ((frequency k d).mpr hd)
    clear t
    induction w with
    | leaf u => exact pays u k d hd y e f
    | cat l r il ir =>
      simp only [sub] at e ⊢
      cases e with
      | left h =>
        obtain ⟨z,g,bz⟩ := il h
        exact ⟨z,.left g,bz⟩
      | right h =>
        obtain ⟨z,g,bz⟩ := ir h
        exact ⟨z,.right g,bz⟩
    | box d w _ =>
      simp only [sub] at e ⊢
      cases e
      exact ⟨_,.here,ih w f⟩

theorem cost {n p : Nat} {w : W X} (e : Need n w) (f : Hist p w) : n ≤ p := by
  induction n generalizing w p with
  | zero => omega
  | succ n ih =>
    rw [Need] at e
    obtain ⟨_,g,h⟩ := e _ (Or.inr rfl)
    obtain ⟨q,hq,c⟩ := entryDepth g f
    have := ih h c
    omega

theorem paymentChain (a b : U → W X) (pays : ∀ u, Pays (a u) (b u))
    (history : Nat → W X) {p : Nat} (start : Hist p (history 0))
    (j : Nat) (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (n : Nat) (t : Need n (history j)) : n ≤ p+8*j := by
  induction j generalizing n with
  | zero => simpa using cost t start
  | succ j ih =>
    by_cases h : n < 8
    · omega
    obtain ⟨w,hw,hw'⟩ := links j (by omega)
    rw [hw, show n = n-8+8 by omega] at t
    have g := subPay a b pays (n-8) w t
    rw [← hw'] at g
    have := ih (fun k hk => links k (by omega)) _ g
    omega

theorem addEdge {n : Nat} {d : Bool} {v w : W X} (e : Entry d v w)
    (only : ∀ z, asks n z → z = d) (h : Need n v) : Need (n+1) w := by
  rw [Need]
  intro z hz
  obtain rfl := only z hz
  exact ⟨v,e,h⟩

theorem newNeed {n : Nat} {x y : W X} (m : Supply x y)
    (h : Need (8*n) x) : Need (8*(n+1)) y := by
  have b := addEdge m.xHead (n:=8*n) (by simp [asks]) h
  have i := addEdge m.mHead (n:=8*n+1) (by simp [asks, Nat.add_mod]) b
  have l := addEdge m.iOut (n:=8*n+2) (by simp [asks, Nat.add_mod]) i
  have d := addEdge m.lOut (n:=8*n+3) (by simp [asks, Nat.add_mod]) l
  have j : Need (8*n+5) m.dj := by
    rw [Need]
    intro c _
    cases c with
    | false => exact ⟨_,m.dOut,d⟩
    | true => exact ⟨_,m.dUse,d⟩
  have r := addEdge m.jOut (n:=8*n+5) (by simp [asks, Nat.add_mod]) j
  have s := addEdge m.rOut (n:=8*n+6) (by simp [asks, Nat.add_mod]) r
  rw [Nat.mul_succ]
  exact addEdge m.sUse (n:=8*n+7) (by simp [asks, Nat.add_mod]) s

#print axioms newNeed
#print axioms subPay
#print axioms paymentChain
end Joint

namespace Joint
open Phase
variable {X U : Type}
def Deficit (a b : W X) (n : Nat) (d : Bool) :=
  asks n d ∧ (∃ v, Entry d v a ∧ Need (n+8) v) ∧ ¬ ∃ z, Entry d z b ∧ Need n z

theorem overrun {v w : W X} {p n : Nat} {d : Bool}
    (h : Deficit v w n d) (hv : Hist p v) : n+9 ≤ p := by
  obtain ⟨_,⟨y,e,f⟩,_⟩ := h
  obtain ⟨q,hq,g⟩ := entryDepth e hv
  have := cost f g
  omega

theorem violation (a b : U → W X) (history old : Nat → W X)
    {j r t p i d : Nat} (start : Hist p (history 0))
    (labeled : ∀ u, Hist p (a u))
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (steps : ∀ k, k < t-1 → Supply (old k) (old (k+1)))
    (endpoint : old (t-1) = history j) (cut : j < r) (floor : r+i+1 ≤ d+t)
    (delay : p < 8*(i+1-d)) : ∃ u n z, n+9 ≤ p ∧ Deficit (a u) (b u) n z := by
  apply Classical.byContradiction
  intro neg
  have pays : ∀ u, Pays (a u) (b u) := by
    intro u n z hz v ev f
    apply Classical.byContradiction
    intro none
    have e : Deficit (a u) (b u) n z := ⟨hz,⟨v,ev,f⟩,none⟩
    exact neg ⟨u,n,z,overrun e (labeled u),e⟩
  have claim : ∀ k, k ≤ t-1 → Need (8*k) (old k) := by
    intro k
    induction k with
    | zero => intro _; simp [Need]
    | succ k ih => intro h; exact newNeed (steps k h) (ih (by omega))
  have g := claim (t-1) (by omega)
  rw [endpoint] at g
  have := paymentChain a b pays history start j links _ g
  omega

theorem nine {v w : W X} {n : Nat} {d : Bool} (k : n+9 ≤ 9) (e : Deficit v w n d) :
    (∃ y, Entry true y v ∧ Need 8 y) ∧ ¬ ∃ z, Entry true z w := by
  have : n = 0 := by omega
  subst n
  obtain ⟨q,h,f⟩ := e
  have : d = true := by simpa [asks] using q
  subst d
  exact ⟨h,fun ⟨z,g⟩ => f ⟨z,g,by simp [Need]⟩⟩

#print axioms violation
#print axioms nine
end Joint

```
