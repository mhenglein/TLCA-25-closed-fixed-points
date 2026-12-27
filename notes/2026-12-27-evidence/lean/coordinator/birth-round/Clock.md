# Clock.lean

Historical Lean input for coordinator/birth-round. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- C0. Does any parallel step add more than one bracket layer?
   Does a compulsory 9-step payment tie its date to the position
   in a written word? These lemmas use untyped de Bruijn syntax,
   and, separately, explicit height and host premises. No inference
   here constructs a minimum, a residual cube or a TLCA solution. -/
namespace BirthRound
set_option autoImplicit false

-- Homomorphic reading of a word by maximum bracket nesting.
-- A bracket made with a binder at height b has height b+1.
-- The two types of bracket have the same height.
inductive T where
  | var (w i : Nat)
  | abs (w : Nat) (a : T)
  | app (w : Nat) (a b : T)
open T

def put (w : Nat) : T → T
  | var h i => var (max w h) i
  | abs h t => abs (max w h) t
  | app h f x => app (max w h) f x
def lift (n d : Nat) : T → T
  | var h i => var h (if i < d then i else i+n)
  | abs h a => abs h (lift n (d+1) a)
  | app h f x => app h (lift n d f) (lift n d x)
def ins (b : Nat) (x : T) (d : Nat) : T → T
  | var h i => if i=d then put (max h (b+1)) (lift d 0 x)
               else var h (if i < d then i else i-1)
  | abs h a => abs h (ins b x (d+1) a)
  | app h f y => app h (ins b x d f) (ins b x d y)
def Good (n : Nat) : T → Prop
  | var h _ => h ≤ n
  | abs h t => h ≤ n ∧ Good n t
  | app h f x => h ≤ n ∧ Good n f ∧ Good n x

variable {a b x y : T} {n i j w : Nat}
theorem prefixed (hw : w ≤ n) (ha : Good n a) : Good n (put w a) := by
  cases a with
  | var _ _ => exact Nat.max_le.mpr ⟨hw,ha⟩
  | abs _ _ | app _ _ _ => exact ⟨Nat.max_le.mpr ⟨hw,ha.1⟩,ha.2⟩
theorem shift (u d : Nat) (h : Good n a) : Good n (lift u d a) := by
  induction a generalizing d <;> simp_all [lift, Good]
theorem insert (d : Nat) (hw : w+1 ≤ n) (hx : Good n x) (h : Good n a) :
    Good n (ins w x d a) := by
  induction a generalizing d with
  | var v k =>
    simp only [Good] at h
    simp only [ins]; split
    · exact prefixed (by omega) (shift _ _ hx)
    · exact h
  | abs _ _ ih => exact ⟨h.1, ih _ h.2⟩
  | app _ _ _ l r => exact ⟨h.1, l _ h.2.1, r _ h.2.2⟩

-- A list of the selected operator heights in pre-order, not
-- a count of the copies of each residual.
inductive Par : T → List Nat → T → Prop
  | varp (h i : Nat) : Par (var h i) [] (var h i)
  | absp {a b : T} {l : List Nat} (v : Nat) :
      Par a l b → Par (abs v a) l (abs v b)
  | appp {a b x y : T} {l r : List Nat} (v : Nat) :
      Par a l b → Par x r y → Par (app v a x) (l++r) (app v b y)
  | beta {a b x y : T} {l r : List Nat} (v u : Nat) :
      Par a l b → Par x r y → Par (app v (abs u a) x) (u::(l++r))
        (put (max v (u+1)) (ins u y 0 b))

variable {l r : List Nat}
theorem layer (p : Par a l b) (h : Good n a) :
    Good (n+1) b ∧ ∀ u ∈ l, u ≤ n := by
  induction p with
  | varp v k =>
    change v ≤ n at h
    exact ⟨Nat.le_succ_of_le h,by simp⟩
  | absp _ _ ih =>
    obtain ⟨ha,hb⟩ := ih h.2
    exact ⟨⟨Nat.le_succ_of_le h.1,ha⟩,hb⟩
  | appp _ _ _ il ir =>
    obtain ⟨hl,sl⟩ := il h.2.1
    obtain ⟨hr,sr⟩ := ir h.2.2
    refine ⟨⟨Nat.le_succ_of_le h.1,hl,hr⟩,fun u hu => ?_⟩
    exact (List.mem_append.mp hu).elim (sl u) (sr u)
  | beta v u _ _ il ir =>
    obtain ⟨hl,sl⟩ := il h.2.1.2
    obtain ⟨hr,sr⟩ := ir h.2.2
    have hu : u ≤ n := h.2.1.1
    have hv : v ≤ n := h.1
    refine ⟨prefixed (by omega) (insert 0 (by omega) hr hl),fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with he|hz
    · exact he ▸ hu
    exact (List.mem_append.mp hz).elim (sl z) (sr z)

inductive Steps : T → Nat → T → Prop
  | nil (a : T) : Steps a 0 a
  | more {a b c : T} {i : Nat} {l : List Nat} :
      Steps a i b → Par b l c → Steps a (i+1) c
theorem layers (p : Steps a i b) (h : Good 0 a) : Good i b := by
  induction p with
  | nil => exact h
  | more _ q ih => exact (layer q ih).1
theorem issued (p : Steps a i b) (h : Good 0 a) (q : Par b l x)
    (hu : w ∈ l) : w ≤ i := (layer q (layers p h)).2 _ hu

-- Kinds of brackets are retained on the actual word. A displayed
-- token of height h contributes h+1 at the top level. Positions here
-- are in the common written host word, in left-to-right order.
structure Window where
  cut : Nat
  pos : Nat
  bb : Nat
  bm : Nat
  selI : Nat
  selL : Nat
  selD : Nat
  decJ : Nat
  decR : Nat
  decS : Nat
  paid : Nat
  before : Nat
  after : Nat
  first : bb < bm
  opI : bm < selI
  opL : selI < selL
  opD : selL < selD
  opJ : selD < decJ
  opR : decJ < decR
  opS : decR < decS
  done : decS < paid
  carry : after ≤ decS
  budget : decS ≤ cut + 7

theorem floor8 (u : Window) : 8 ≤ u.paid := by
  have := u.first
  have := u.opI
  have := u.opL
  have := u.opD
  have := u.opJ
  have := u.opR
  have := u.opS
  have := u.done
  omega

-- If v's R lies to the left of u's, then all of v's bracket is in
-- u's prefix, and all of u's bracket is in v's body word.
def Same (u v : Window) : Prop :=
  u.pos ≠ v.pos ∧
  (u.pos < v.pos → v.paid < u.after ∧ u.paid < v.before) ∧
  (v.pos < u.pos → u.paid < v.after ∧ v.paid < u.before)

theorem reversed {u v : Window} (hu : u.cut=0) (h : Same u v) :
    v.pos < u.pos ∧ u.paid + 2 ≤ v.paid ∧
    2 ≤ v.cut ∧ 11 ≤ u.before ∧ 9 ≤ v.after := by
  have := u.budget
  have := v.budget
  have := u.carry
  have := v.carry
  have := v.done
  have := floor8 u
  have := floor8 v
  unfold Same at h
  omega

theorem nextCut {u v : Window} (hu : u.cut=0) (hv : v.cut=1) :
    ¬ Same u v := fun h => by have := (reversed hu h).2.2.1; omega

-- A family can be viewed after different common resets. Positions do
-- not change their order, even when old brackets collapse to atoms.
-- We state this as the resulting all-pairs order, then use the readout
-- at just the earliest cut to get absolute lower bounds.
structure Family (n : Nat) where
  view : Nat → Window
  zero : (view 0).cut = 0
  pair : ∀ i j, i < j → j ≤ n → Same (view i) (view j)
  ord : ∀ i j, i < j → j ≤ n → (view j).pos < (view i).pos

variable (f : Family n)
theorem many (k : Nat) (hk : k ≤ n) : 8 + 2*k ≤ (f.view k).paid := by
  induction k with
  | zero => exact floor8 _
  | succ k ih =>
    have h := ih (by omega)
    have h1 := ((f.pair k (k+1) (by omega) hk).2.2
      (f.ord k (k+1) (by omega) hk)).1
    have := (f.view (k+1)).carry
    have := (f.view (k+1)).done
    omega

theorem earliest (hn : 0 < n) :
    9 + 2*n ≤ (f.view 0).before ∧ 2*n ≤ (f.view n).cut := by
  have hz := ((f.pair 0 n hn (by omega)).2.2 (f.ord 0 n hn (by omega))).2
  have := many f n (Nat.le_refl n)
  have h := ((f.pair (n-1) n (by omega) (by omega)).2.2
    (f.ord (n-1) n (by omega) (by omega))).1
  have := many f (n-1) (by omega)
  have := (f.view n).carry
  have := (f.view n).budget
  omega

-- The growth in number of letters requires two copies, one in the
-- next binder and one in its trailing body word. The trailing word
-- might be truncated in the written host. Instead count all earlier
-- paid brackets inside the *full* trailing word of a projected root.
-- The inner contribution of the full word reaches the next binder.
def Expense (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ i ≤ n, 1 + (List.range i |>.map a).sum ≤ a i

theorem exponential (a : Nat → Nat) (h : Expense a n) (i : Nat)
    (hi : i ≤ n) : 2^i ≤ a i := by
  suffices q : 2^i ≤ 1 + ((List.range i).map a).sum from
    Nat.le_trans q (h i hi)
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 := h i (by omega)
    have h1 := ih (by omega)
    rw [Nat.pow_succ, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

#print axioms layer
#print axioms issued
#print axioms reversed
#print axioms earliest
#print axioms exponential
end BirthRound

```
