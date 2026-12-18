"""Test the cut-width estimate under explicit supply projection hypotheses."""
print(r"""import FrontierResearch
set_option autoImplicit false
namespace Future
noncomputable section
open Classical

-- Event numbers are in chronological order. Every layer is finite.
structure Trace where
  layer : Nat → Nat
  rank : Nat → Nat
  edge : Nat → Nat → Prop
  time {x y : Nat} : edge x y → x < y
  earn {x y : Nat} : edge x y → rank x < rank y
  later {x y : Nat} : x ≤ y → layer x ≤ layer y
  unbounded (n : Nat) : ∃ x, n ≤ layer x

variable {A B : Trace} {p q n t : Nat}
def Runs (A : Trace) (x : Nat → Nat) := ∀ i, A.edge (x i) (x (i+1))
def Live (A : Trace) (p : Nat) := ∃ x, Runs A x ∧ x 0 = p
structure First (A : Trace) (p q : Nat) : Prop where
  next : A.edge p q
  live : Live A q
  early (z : Nat) : A.edge p z → Live A z → q ≤ z

def Greedy (A : Trace) (x : Nat → Nat) := ∀ i, First A (x i) (x (i+1))

theorem least (P : Nat → Prop) (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases g : ∃ j, j < i ∧ P j
    · obtain ⟨j,lt,yes⟩ := g
      exact ih j lt yes
    · exact ⟨i,hi,fun j hj => Nat.le_of_not_lt (fun lt => g ⟨j,lt,hj⟩)⟩

theorem liveStep (h : Live A p) : ∃ q, First A p q := by
  obtain ⟨x,r,rfl⟩ := h
  have u : Live A (x 1) := ⟨fun i => x (i+1),fun i => r (i+1),rfl⟩
  obtain ⟨q,⟨e,v⟩,l⟩ := least (fun z => A.edge (x 0) z ∧ Live A z) ⟨x 1,r 0,u⟩
  exact ⟨q,e,v,fun z h b => l z ⟨h,b⟩⟩

def advance (A : Trace) (x : Nat) : Nat :=
  if h : Live A x then choose (liveStep h) else x

def line (A : Trace) (p : Nat) : Nat → Nat
  | 0 => p
  | i+1 => advance A (line A p i)

theorem firstLine (h : Live A p) : Greedy A (line A p) := by
  intro i
  induction i with
  | zero => simpa [line,advance,h] using choose_spec (liveStep h)
  | succ i ih =>
    have w : Live A (line A p (i+1)) := ih.live
    change First A _ (advance A (line A p (i+1)))
    rw [advance,dif_pos w]
    exact choose_spec (liveStep w)

variable {x y : Nat → Nat}
theorem runGreedy (g : Greedy A x) : Runs A x := fun i => (g i).next

theorem merge (g : Greedy A x) (j : Greedy A y)
    {i k : Nat} (e : x i = y k) (v : Nat) : x (i+v) = y (k+v) := by
  induction v with
  | zero => exact e
  | succ v ih =>
    have a := g (i+v)
    have b := j (k+v)
    rw [ih] at a
    exact Nat.le_antisymm (a.early _ b.next b.live) (b.early _ a.next a.live)

-- A readout maps events of a common reduct B back to events of A.
-- The displayed translation t is present only in the layer numbering.
structure View (A B : Trace) (t : Nat) where
  atSource : Nat → Nat
  order {i j : Nat} : i < j → atSource i < atSource j
  phase (i : Nat) : A.layer (atSource i) + t = B.layer i
  forward {i j : Nat} : B.edge i j → A.edge (atSource i) (atSource j)
  allChildren {i q : Nat} : A.edge (atSource i) q →
    ∃ j, B.edge i j ∧ atSource j = q

namespace View
variable (f : View A B t)
theorem inj {i j : Nat} (h : f.atSource i = f.atSource j) : i = j := by
  rcases Nat.lt_trichotomy i j with a|a|a
  · have := f.order a; omega
  · exact a
  · have := f.order a; omega

theorem reflect {i j : Nat} (h : A.edge (f.atSource i) (f.atSource j)) :
    B.edge i j := by
  obtain ⟨k,e,w⟩ := f.allChildren h
  rw [← f.inj w]
  exact e

theorem liftRun (h : Runs A x) (eq : f.atSource p = x 0) :
    ∃ y, Runs B y ∧ y 0 = p ∧ ∀ i, f.atSource (y i) = x i := by
  have z (i : Nat) : ∃ k, f.atSource k = x i := by
    induction i with
    | zero => exact ⟨p,eq⟩
    | succ i ih =>
      obtain ⟨k,he⟩ := ih
      have e := h i
      rw [← he] at e
      obtain ⟨l,_,u⟩ := f.allChildren e
      exact ⟨l,u⟩
  let y i := choose (z i)
  have b (i) : f.atSource (y i) = x i := choose_spec (z i)
  exact ⟨y,fun i => f.reflect (by rw [b,b]; exact h i),f.inj ((b 0).trans eq.symm),b⟩

theorem live : Live B p ↔ Live A (f.atSource p) := by
  constructor
  · rintro ⟨z,b,rfl⟩
    exact ⟨fun i => f.atSource (z i),fun i => f.forward (b i),rfl⟩
  · rintro ⟨z,b,e⟩
    obtain ⟨y,h,u,_⟩ := f.liftRun b e.symm
    exact ⟨y,h,u⟩

theorem first : First B p q ↔ First A (f.atSource p) (f.atSource q) := by
  constructor
  · intro v
    refine ⟨f.forward v.next,f.live.mp v.live,?_⟩
    intro z a h
    obtain ⟨j,e,rfl⟩ := f.allChildren a
    have u := v.early j e (f.live.mpr h)
    rcases Nat.eq_or_lt_of_le u with rfl|lt
    · omega
    · exact Nat.le_of_lt (f.order lt)
  · intro v
    refine ⟨f.reflect v.next,f.live.mpr v.live,?_⟩
    intro z a h
    have b := v.early _ (f.forward a) (f.live.mp h)
    exact Nat.le_of_not_lt (fun gt => Nat.not_le_of_lt (f.order gt) b)
end View

-- This is the only projection input to the zero-price argument.
structure Prices (A : Trace) where
  d : Nat → Nat
  lower (p n : Nat) : A.layer p < n → A.rank p < d n
  join (t : Nat) : ∃ B : Trace, ∃ f : View A B 0, ∃ _ : View A B t,
    ∀ p, d t ≤ A.rank p → ∃ q, f.atSource q = p

theorem transport (D : Prices A) (g : Greedy A x) (paid : D.d t ≤ A.rank (x 0)) :
    ∃ y, Greedy A y ∧ ∀ i, A.layer (y i) + t = A.layer (x i) := by
  obtain ⟨B,f,h,good⟩ := D.join t
  obtain ⟨p,e⟩ := good (x 0) paid
  obtain ⟨z,_,_,eq⟩ := f.liftRun (runGreedy g) e
  refine ⟨fun i => h.atSource (z i),fun i => h.first.mp (f.first.mpr ?_),?_⟩
  · rw [eq,eq]; exact g i
  · intro i
    rw [h.phase,← f.phase,eq,Nat.add_zero]
theorem lineTime (h : Runs A x) (i : Nat) : i ≤ x i ∧ i ≤ A.rank (x i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have u := A.time (h i)
    have v := A.earn (h i)
    omega

theorem lineMono (h : Runs A x) {i j : Nat} (e : i ≤ j) : A.layer (x i) ≤ A.layer (x j) := by
  apply A.later
  induction e with
  | refl => omega
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (A.time (h _)))

theorem pump (D : Prices A) (g : Runs A x) {i j k : Nat} (pos : 0 < k)
    (h : ∀ v, A.layer (x (j+v)) = A.layer (x (i+v)) + k) (m : Nat) :
    m < D.d (A.layer (x i)+m*k+1) := by
  have u : i < j := by
    apply Nat.lt_of_not_le
    intro c
    have := lineMono g c
    have a := h 0
    simp only [Nat.add_zero] at a
    omega
  have aux (l : Nat) : ∃ b, l ≤ i+b ∧ A.layer (x (i+b)) = A.layer (x i) + l*k := by
    induction l with
    | zero => exact ⟨0, Nat.zero_le _, by simp⟩
    | succ l ih =>
      obtain ⟨b,e,z⟩ := ih
      refine ⟨j-i+b,by omega,?_⟩
      rw [show i+(j-i+b) = j+b by omega,h,z,Nat.succ_mul,Nat.add_assoc]
  obtain ⟨b,hb,e⟩ := aux m
  exact Nat.lt_of_le_of_lt (Nat.le_trans hb (lineTime g (i+b)).2)
    (D.lower (x (i+b)) _ (by omega))

def Zero (D : Prices A) := ∀ m : Nat, ∃ b : Nat, ∀ n, m*D.d n ≤ n+b

theorem noPump {D : Prices A} (z : Zero D) (g : Runs A x) {i j k : Nat} (pos : 0 < k)
    (h : ∀ v, A.layer (x (j+v)) = A.layer (x (i+v)) + k) : False := by
  obtain ⟨b,w⟩ := z (k+1)
  let m := A.layer (x i)+b+2
  have a := pump D g pos h m
  have v := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt a)
  have q := Nat.le_trans v (w _)
  rw [Nat.succ_mul,Nat.mul_comm k] at q
  unfold m at q
  omega

structure Copy (A : Trace) (x : Nat → Nat) (t : Nat) where
  path : Nat → Nat
  good : Greedy A path
  cost (i : Nat) : A.layer (path i) + t = A.layer (x i)

variable {u : Nat} {D : Prices A}
theorem apart (zero : Zero D) (g : Runs A x)
    (a : Copy A x t) (b : Copy A x u) (lt : t < u) (i j : Nat) :
    a.path i ≠ b.path j := by
  intro eq
  refine noPump zero g (i:=i) (j:=j) (k:=u-t) (by omega) ?_
  intro v
  have aa := a.cost (i+v)
  have bb := b.cost (j+v)
  rw [merge a.good b.good eq v] at aa
  omega

theorem cross (h : Runs A x) (e : A.layer (x 0) < n) :
    ∃ i, A.layer (x i) < n ∧ n ≤ A.layer (x (i+1)) := by
  obtain ⟨v,hi⟩ := A.unbounded n
  obtain ⟨k,hk,small⟩ := least (fun i => n ≤ A.layer (x i))
    ⟨v,Nat.le_trans hi (A.later (lineTime h v).1)⟩
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨k, Nat.lt_of_not_le (fun b => Nat.not_succ_le_self _ (small k b)),hk⟩

-- Any positive supply path, not just a single edge.
inductive Route (A : Trace) : Nat → Nat → Prop
  | one {i j} (e : A.edge i j) : Route A i j
  | more {i j k} (e : A.edge i j) (w : Route A j k) : Route A i k

theorem addHead (e : A.edge p q) (h : Live A q) : Live A p := by
  obtain ⟨x,b,rfl⟩ := h
  refine ⟨fun | 0 => p | i+1 => x i,?_,rfl⟩
  intro i
  cases i with
  | zero => exact e
  | succ i => exact b i

theorem routeLive {v : Nat} (w : Route A p v) (h : Live A v) : Live A p ∧ p < v := by
  induction w with
  | one e => exact ⟨addHead e h,A.time e⟩
  | more e _ ih =>
    have r := ih h
    exact ⟨addHead e r.1,Nat.lt_trans (A.time e) r.2⟩

theorem forbid {v : Nat} (b : First A p q) (lt : v < q) (h : Live A v) :
    ¬ Route A p v := by
  intro w
  cases w with
  | one e => exact Nat.not_le_of_lt lt (b.early _ e h)
  | more e w =>
    have c := routeLive w h
    exact Nat.not_le_of_lt (Nat.lt_trans c.2 lt) (b.early _ e c.1)

-- There are k+1 rows. Ordering by the distinct right endpoints gives the triangle.
structure Table (A : Trace) (n k : Nat) where
  row : Fin (k+1) → Nat
  col : Fin (k+1) → Nat
  lo (i) : A.layer (row i) < n
  hi (i) : n ≤ A.layer (col i)
  step (i) : First A (row i) (col i)
  separate {i j} : col i = col j → i = j

theorem zeros {k : Nat} (T : Table A n k) {i j} (lt : T.col j < T.col i) :
    ¬ Route A (T.row i) (T.col j) := forbid (T.step i) lt (T.step j).live

theorem sites {k : Nat} {I : Type} (T : Table A n k) (pos : Fin (k+1) → I)
    (same : ∀ i j, pos i = pos j → A.edge (T.row i) (T.col j)) :
    ∀ i j, pos i = pos j → i = j := by
  intro i j w
  rcases Nat.lt_trichotomy (T.col i) (T.col j) with c|c|c
  · exact False.elim (zeros T c (.one (same j i w.symm)))
  · exact T.separate c
  · exact False.elim (zeros T c (.one (same i j w)))

theorem many {k : Nat} (zero : Zero D) (b : Live A p) (lo : A.layer p < n)
    (a : Fin (k+1) → Nat) (inj : ∀ i j, a i = a j → i = j)
    (paid : ∀ i, D.d (a i) ≤ A.rank p) : Nonempty (Table A n k) := by
  let x := line A p
  have g : Greedy A x := firstLine b
  have z (i : Fin (k+1)) : Nonempty (Copy A x (a i)) := by
    obtain ⟨y,h,u⟩ := transport D g (paid i)
    exact ⟨y,h,u⟩
  let f i := Classical.choice (z i)
  have c (i) : ∃ j, A.layer ((f i).path j) < n ∧ n ≤ A.layer ((f i).path (j+1)) := by
    apply cross (runGreedy (f i).good)
    have h := (f i).cost 0
    have v : x 0 = p := rfl
    rw [v] at h
    omega
  let ix i := choose (c i)
  refine ⟨fun i => (f i).path (ix i),fun i => (f i).path (ix i+1),
    fun i => (choose_spec (c i)).1,fun i => (choose_spec (c i)).2,fun i => (f i).good (ix i),?_⟩
  intro i j he
  rcases Nat.lt_trichotomy (a i) (a j) with lt|eq|lt
  · exact False.elim (apart zero (runGreedy g) (f i) (f j) lt _ _ he)
  · exact inj i j eq
  · exact False.elim (apart zero (runGreedy g) (f j) (f i) lt _ _ he.symm)

theorem superlinear (zero : Zero D) (M : Nat) :
    ∃ b : Nat, ∀ p n, Live A p → A.layer p < n → b ≤ A.rank p →
      Nonempty (Table A n (M*A.rank p)) := by
  obtain ⟨b,c⟩ := zero (M+1)
  refine ⟨b,?_⟩
  intro p n v lo big
  apply many zero v lo (fun i => i.val) (fun _ _ h => Fin.ext h)
  intro i
  have h := c i.val
  have u := i.isLt
  have r : (M+1)*D.d i.val ≤ (M+1)*A.rank p := by
    rw [Nat.succ_mul M (A.rank p)]
    omega
  exact Nat.le_of_mul_le_mul_left r (by omega)

-- A direct source must act inside the recipient's frame. An old selected
-- redex has no intervening dispatch. The rank bound is not needed here.
structure Frame (A : Trace) where
  push : Nat → Nat
  pop : Nat → Nat
  between {i j : Nat} : A.edge i j → ∃ r, push j < r ∧ r < pop j

structure Erasure (A B : Trace) (F : Frame A) where
  pre : Nat → Nat
  order {i j : Nat} : i < j → pre i < pre j
  phase (i : Nat) : A.layer (pre i) = B.layer i
  induced (i j : Nat) : A.edge (pre i) (pre j) ↔ B.edge i j
  immediate (j : Nat) : (∀ i, pre i ≠ j) → F.pop j = F.push j+1

def see {F : Frame A} (e : Erasure A B F) : View A B 0 where
  atSource := e.pre
  order := e.order
  phase := e.phase
  forward {i j} := (e.induced i j).mpr
  allChildren := by
    intro i q a
    by_cases c : ∃ j, e.pre j = q
    · obtain ⟨j,rfl⟩ := c
      exact ⟨j,(e.induced i j).mp a,rfl⟩
    · obtain ⟨r,lo,hi⟩ := F.between a
      have u := e.immediate q (fun j h => c ⟨j,h⟩)
      omega

def chain {C : Trace} (u : View A B t) (v : View B C n) : View A C (t+n) where
  atSource := fun x => u.atSource (v.atSource x)
  order h := u.order (v.order h)
  phase i := by rw [← Nat.add_assoc,u.phase,v.phase]
  forward e := u.forward (v.forward e)
  allChildren := by
    intro i q a
    obtain ⟨j,w,h⟩ := u.allChildren a
    obtain ⟨k,b,rfl⟩ := v.allChildren w
    exact ⟨k,b,h⟩

-- A product of two supply factors through one cut position cannot
-- contain two of the chosen edges, even if it has many other entries.
theorem rectangle {k : Nat} (T : Table A n k) {i j}
    (a : A.edge (T.row i) (T.col j)) (b : A.edge (T.row j) (T.col i)) :
    i = j := by
  exact T.separate (Nat.le_antisymm
    ((T.step i).early _ a (T.step j).live) ((T.step j).early _ b (T.step i).live))

-- A price with limiting ratio strictly below 1/k has this property.
def Slow (D : Prices A) (k : Nat) :=
  ∀ c, ∃ b, ∀ m : Nat, b ≤ m → k*D.d m+c ≤ m

theorem avoid {k : Nat} (h : Slow D k) (g : Runs A x)
    (a : Copy A x t) (b : Copy A x u) (lt : t < u) (range : u ≤ t+k) (i j : Nat) :
    a.path i ≠ b.path j := by
  intro eq
  have z (v : Nat) : A.layer (x (j+v)) = A.layer (x (i+v))+(u-t) := by
    have aa := a.cost (i+v)
    have bb := b.cost (j+v)
    rw [merge a.good b.good eq v] at aa
    omega
  obtain ⟨m,s⟩ := h (A.layer (x i)+2)
  have lo := pump D g (by omega) z m
  have e := Nat.mul_le_mul_left m (show 1 ≤ u-t by omega)
  rw [Nat.mul_one] at e
  have hi := s (A.layer (x i)+m*(u-t)+1) (by omega)
  have c := Nat.mul_le_mul_left k (Nat.le_of_lt lo)
  have w := Nat.mul_le_mul_left m (show u-t ≤ k by omega)
  rw [Nat.mul_comm k] at c
  omega

-- A finite certificate of the rational obstruction for a literal trace.
-- A minimizing supply to the same type always uses the smaller delay.
def Scored (A : Trace) (score : Nat → Int) (d : Nat) :=
  ∀ i j, A.edge i j → score i + (d : Int) ≤ score j

theorem routeScore {score : Nat → Int} {d : Nat} (ok : Scored A score d)
    (w : Route A p q) : score p + (d : Int) ≤ score q := by
  induction w with
  | one e => exact ok _ _ e
  | more e _ ih =>
    have h := ok _ _ e
    omega

theorem separateTight {score : Nat → Int} {d p' q' : Nat} (ok : Scored A score d)
    (tight : score p + (d : Int) = score q)
    (tight' : score p' + (d : Int) = score q')
    (f : Route A p q') (g : Route A p' q) : score p = score p' := by
  have := routeScore ok f
  have := routeScore ok g
  omega

#print axioms least
#print axioms liveStep
#print axioms firstLine
#print axioms runGreedy
#print axioms merge
#print axioms View.inj
#print axioms View.reflect
#print axioms View.liftRun
#print axioms View.live
#print axioms View.first
#print axioms transport
#print axioms lineTime
#print axioms lineMono
#print axioms pump
#print axioms noPump
#print axioms apart
#print axioms cross
#print axioms addHead
#print axioms routeLive
#print axioms forbid
#print axioms zeros
#print axioms sites
#print axioms many
#print axioms superlinear
#print axioms see
#print axioms chain
#print axioms rectangle
#print axioms avoid
#print axioms routeScore
#print axioms separateTight
end
end Future
""")
