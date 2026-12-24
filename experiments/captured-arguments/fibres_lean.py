"""Lean stdin tests for layers, exact single edits and the quadratic bound."""
print(r"""import FrontierResearch.Directed.Project
import FrontierResearch.Directed.Delay
open FrontierResearch FrontierResearch.T
open FrontierResearch.Directed.Budget
set_option autoImplicit false
namespace Fibres
local infixl:70 " ·ₗ " => T.app

abbrev Row := T Unit
def put {A : Type} (p : Row) (x : T A) := sub (fun _ => x) p
def delta (p : Row) : Closed := lam (put p (var none ·ₗ var none))
def seed (p : Row) : Closed := delta p ·ₗ delta p
def tower (p : Row) : Nat → Closed → Closed
  | 0, x => x
  | n+1, x => put p (tower p n x)

variable {i j n h : Nat} {P Q : Row} {x y z a b : Closed}

theorem next (n : Nat) (p : Row) (x : Closed) :
    tower p n (put p x) = tower p (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (put p) ih

theorem putSub {A B : Type} (p : Row) (x : T A) (s : A → T B) :
    sub s (put p x) = put p (sub s x) := subSub _ _ _

theorem sync {A : Type} {u v : T A} (r : Par P Q) (e : Par u v) :
    Par (put P u) (put Q v) := r.subst (fun _ => e)

theorem syncMany (r : Par P Q) (e : Par x y) (n : Nat) :
    Par (tower P n x) (tower Q n y) := by
  induction n with
  | zero => exact e
  | succ n ih => exact sync r ih

theorem step (r : Par P Q) : Par (seed P) (put Q (seed Q)) := by
  have u : Par (put P (var none ·ₗ var none : T (Option Empty)))
      (put Q (var none ·ₗ var none)) := sync r (.refl _)
  have e := Par.root u (Par.lam u)
  rw [putSub] at e
  exact e

theorem unfold (r : Rounds i P Q) (n : Nat) :
    Rounds i (tower P n (seed P)) (tower Q (n+i) (seed Q)) := by
  induction r generalizing n with
  | done => exact .done
  | @more i P S Q e tail ih =>
    have u := syncMany e (step e) n
    rw [next] at u
    have v := ih (n+1)
    rw [show n+1+i=n+(i+1) by omega] at v
    exact .more u v

theorem stack (r : Rounds i P Q) :
    Rounds i (seed P) (tower Q i (seed Q)) := by
  simpa [Nat.zero_add,tower] using unfold r 0

theorem seedMove (r : Rounds i P Q) : Rounds i (seed P) (seed Q) := by
  apply FrontierResearch.Directed.Budget.map seed _ r
  intro p q e
  have u : Par (delta p) (delta q) := .lam (sync e (.refl _))
  exact .app u u

theorem atInput (r : Rounds i P Q) (x : Closed) : Red (put P x) (put Q x) :=
  erase (FrontierResearch.Directed.Budget.map (fun p => put p x)
    (fun e => sync e (.refl _)) r)

theorem transport (p : Row) (e : Beta x y) : Beta (put p x) (put p y) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  apply churchRosser.mpr
  exact ⟨_,Red.map (f := put p) (fun d => sync (.refl _) d) l,
    Red.map (f := put p) (fun d => sync (.refl _) d) r⟩

-- One indicated edit, under an arbitrary number of binders.
inductive Edit : {A : Type} → T A → T A → T A → T A → Prop where
  | here {A : Type} {r s : T A} : Edit r s r s
  | left {A : Type} {r s u v : T A} (w : T A) :
      Edit r s u v → Edit r s (u ·ₗ w) (v ·ₗ w)
  | right {A : Type} {r s u v : T A} (w : T A) :
      Edit r s u v → Edit r s (w ·ₗ u) (w ·ₗ v)
  | under {A : Type} {r s : T A} {u v : T (Option A)} :
      Edit (ren some r) (ren some s) u v → Edit r s (lam u) (lam v)

section Lower
variable {B : Closed → Row} {c : Nat}

structure Switch (P : Row) (B : Closed → Row) (c : Nat) : Prop where
  basic : Rounds c P (B (seed P))
  carry : ∀ {u v : Closed}, Par u v → Par (B u) (B v)
  other : ∀ v : Closed, Beta (put (B v) (seed P)) (put P v)
  old : ∀ {u v a b m : Closed}, Edit a b u v →
    Edit a b (put (B m) u) (put (B m) v)
  fresh : ∀ {u v a b m : Closed}, Edit a b u v →
    Edit a b (put (B u) m) (put (B v) m)

theorem advance (s : Switch P B c) (r : Rounds i (seed P) x) :
    Rounds (c+i) P (B x) :=
  append s.basic (FrontierResearch.Directed.Budget.map B s.carry r)

theorem nested (s : Switch P B c) (r : Rounds i (seed P) x)
    (e : Edit a b x y) (n : Nat) :
    ∃ v, Edit a b (tower (B x) (n+1) (seed (B x))) v ∧
      Beta v (tower P (n+1) y) := by
  have f := advance s r
  induction n with
  | zero =>
    have eq := (erase (seedMove f)).sound.symm
    exact ⟨_,s.fresh e,(transport _ eq).trans (s.other y)⟩
  | succ n ih =>
    obtain ⟨v,g,q⟩ := ih
    exact ⟨_,s.old g,((atInput f v).sound.symm).trans (transport P q)⟩

-- Depth is exactly d, expressed using a witness at depth d and
-- a starting class with no predecessor. Cancellation rules out d+1.
def Exact (P : Row) (d : Nat) (v : Closed) :=
  ∃ u, (∀ w, ¬ Beta u (put P w)) ∧ Beta v (tower P d u)

def Can (P : Row) (d : Nat) (v : Closed) := ∃ u, Beta v (tower P d u)

def Injects (P : Row) :=
  ∀ {u v : Closed}, Beta (put P u) (put P v) → Beta u v

theorem boundary (ip : Injects P) (e : Exact P n y) :
    Can P n y ∧ ¬ Can P (n+1) y := by
  obtain ⟨u,miss,d⟩ := e
  refine ⟨⟨_,d⟩,?_⟩
  rintro ⟨w,t⟩
  have r := d.symm.trans t
  clear d t
  induction n with
  | zero => exact miss w r
  | succ n ih => exact ih (ip r)

theorem above (e : Exact P n y) (k : Nat) (v : Closed)
    (t : Beta v (tower P k y)) : Exact P (n+k) v := by
  induction k generalizing v with
  | zero =>
    obtain ⟨w,r,s⟩ := e
    exact ⟨_,r,t.trans s⟩
  | succ k ih =>
    obtain ⟨w,r,s⟩ := ih (tower P k y) .refl
    rw [← Nat.add_assoc]
    exact ⟨_,r,t.trans (transport P s)⟩

def Witness (P : Row) (a b : Closed) (i n : Nat) :=
  ∃ x y, Rounds i (seed P) x ∧ Edit a b x y ∧ Exact P n y

theorem gain (s : Switch P B c) (cp : 0 < c) (w : Witness P a b i n) :
    Witness P a b (c+i) (n+(c+i)) := by
  obtain ⟨x,y,r,g,t⟩ := w
  have d := stack (advance s r)
  obtain ⟨k,eq⟩ : ∃ k, c+i = k+1 := ⟨c+i-1,by omega⟩
  rw [eq] at d ⊢
  obtain ⟨v,ed,e⟩ := nested s r g k
  exact ⟨_,_,d,ed,above t (k+1) v e⟩

-- Count the added levels. The lower bound only needs c ≥ 1.
def price (c i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => c + price c i k

def depth (c i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => depth c i k + price c i (k+1)

theorem grow (s : Switch P B c) (cp : 0 < c) (w : Witness P a b i 0) (k : Nat) :
    Witness P a b (price c i k) (depth c i k) := by
  induction k with
  | zero => exact w
  | succ k ih => exact gain s cp ih

theorem linearPrice (c i k : Nat) : price c i k = i + k*c := by
  induction k with
  | zero => simp [price]
  | succ n ih => rw [price,ih,Nat.succ_mul]; omega

theorem square (c i k : Nat) (cp : 0 < c) : k*k + k ≤ 2 * depth c i k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k+1 ≤ (k+1)*c := by
      simpa using Nat.mul_le_mul_left (k+1) cp
    rw [depth,linearPrice,Nat.succ_mul k (k+1),Nat.mul_succ k k]
    omega

theorem quadratic (s : Switch P B c) (cp : 0 < c) (w : Witness P a b i 0)
    (ip : Injects P) (k : Nat) :
    ∃ x y n, Rounds (i+k*c) (seed P) x ∧ Edit a b x y ∧ k*k + k ≤ 2*n ∧
      Can P n y ∧ ¬ Can P (n+1) y := by
  obtain ⟨u,v,r,d,t⟩ := grow s cp w k
  rw [linearPrice] at r
  exact ⟨_,_,_,r,d,square c i k cp,boundary ip t⟩
end Lower

section Upper
-- Q is the quotient, A codes actual layers (including their modified text).
-- Good is open equality, a stronger condition than equality on Q.
variable {Q A : Type} {U : Q → Q} {L : Q → Prop} {run : A → Q → Q}
  {Good : A → Prop} {W : Nat → Q → Prop} {H : Nat} {l : List A} {v : Q}

def Has (U : Q → Q) : Nat → Q → Prop
  | 0, _ => True
  | n+1, z => ∃ x, U x = z ∧ Has U n x

def layers (run : A → Q → Q) : List A → Q → Q
  | [], x => x
  | a::ls, x => run a (layers run ls x)

def Jump (W : Nat → Q → Prop) (h : Nat) (y : Q) :=
  ∃ k, k < h ∧ W k y

-- At an unlisted successor the comparison follows an old argument
-- or enters a changed older print. The equality in the old branch
-- is used both on the argument and on the whole open layer.
def Test (U : Q → Q) (L : Q → Prop) (run : A → Q → Q) (Good : A → Prop)
    (W : Nat → Q → Prop) (h : Nat) (a : A) :=
  ∀ x y, run a x = U y → ¬ L (U y) →
    (x = y ∧ Good a) ∨ Jump W h y

structure History (U : Q → Q) (L : Q → Prop) (run : A → Q → Q)
    (Good : A → Prop) (W : Nat → Q → Prop) (H : Nat) : Prop where
  forward : ∀ x, L x → L (U x)
  zero : ∀ x, W 0 x → L x
  forms : ∀ {h x}, 0 < h → W h x →
    (∀ y, x = U y → ¬ L x → Jump W h y) ∨
    ∃ l t, x = layers run l t ∧ l.length ≤ h+H+1 ∧
      (∀ a ∈ l, Test U L run Good W h a) ∧
      ((∀ a ∈ l, Good a) → L x)

def limit (H : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => limit H j + ((j+1)+H+1)

theorem older (H i j : Nat) (e : i ≤ j) : limit H i ≤ limit H j := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [limit]; omega

-- If all jumps go to depth ≤ b, a longer prefix forces every
-- visited stored copy to work openly, even if some never repeat.
theorem traverse (r : History U L run Good W H)
    (ok : ∀ a ∈ l, Test U L run Good W h a)
    (miss : ¬ L (layers run l v)) (hit : Has U n (layers run l v))
    {b : Nat} (cheap : ∀ y i, Jump W h y → ¬ L y → Has U i y → i ≤ b)
    (cost : b + l.length < n) : ∀ a ∈ l, Good a := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons] at cost
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y,e,rn⟩ := hit
      rw [← e] at miss
      have ny : ¬ L y := fun ly => miss (r.forward _ ly)
      rcases ok a (by simp) _ y e.symm miss with ⟨eq,ga⟩|jmp
      · subst y
        have rest := ih (fun c m => ok c (by simp [m])) ny rn (by omega)
        intro c m
        rcases List.mem_cons.mp m with rfl | q
        · exact ga
        · exact rest c q
      · have := cheap y n jmp ny rn
        omega

theorem bound (r : History U L run Good W H)
    (start : W h v) (out : ¬ L v) (hits : Has U n v) : n ≤ limit H h := by
  induction h using Nat.strongRecOn generalizing v n with
  | ind h ih =>
    cases h with
    | zero => exact False.elim (out (r.zero _ start))
    | succ h =>
      have cheap : ∀ y i, Jump W (h+1) y → ¬ L y → Has U i y → i ≤ limit H h := by
        rintro y i ⟨k,hk,p⟩ e q
        exact Nat.le_trans (ih k hk p e q) (older _ _ _ (by omega))
      rw [limit]
      rcases r.forms (Nat.succ_pos _) start with jump | ⟨l,t,rfl,len,ok,all⟩
      · cases n with
        | zero => omega
        | succ n =>
          obtain ⟨y,rfl,u⟩ := hits
          have f := cheap y n (jump y rfl out) (fun a => out (r.forward y a)) u
          omega
      · apply Classical.byContradiction
        intro ne
        exact out (all (traverse r ok out hits cheap (by omega)))

theorem calcLimit (H h : Nat) :
    2*limit H h = h*h + 2*H*h + 3*h := by
  induction h with
  | zero => simp [limit]
  | succ h ih =>
    rw [limit,Nat.succ_mul h (h+1),Nat.mul_succ h h,Nat.mul_succ (2*H)]
    omega

theorem top (r : History U L run Good W H)
    (start : W H v) (out : ¬ L v) (hits : Has U n v) :
    2*n ≤ 3*(H*H + H) := by
  have u := bound r start out hits
  have e := calcLimit H H
  rw [Nat.mul_assoc 2 H H] at e
  omega
end Upper

section OneHole
open WeakHead
variable {A C : Type} {r s u v : T A}

theorem Edit.rename (g : Edit r s u v) (f : A → C) :
    Edit (ren f r) (ren f s) (ren f u) (ren f v) := by
  induction g generalizing C with
  | here => exact .here
  | left _ _ ih => exact .left _ (ih f)
  | right _ _ ih => exact .right _ (ih f)
  | under _ ih =>
    apply Edit.under
    have t := ih (Option.map f)
    rw [renRen,renRen] at t ⊢
    exact t

def weight (w : A → Nat) (l m : A → T C) (x y : T C) :=
  ∀ i, (w i = 0 → l i = m i) ∧ (w i = 1 → Edit x y (l i) (m i))

theorem descend {w : A → Nat} {l m : A → T C} {x y : T C}
    (e : weight w l m x y) :
    weight (push w) (up l) (up m) (ren some x) (ren some y) := by
  intro i
  cases i with
  | none => exact ⟨fun _ => rfl,fun h => by cases h⟩
  | some i => exact ⟨fun h => congrArg (ren some) ((e i).1 h),
      fun h => Edit.rename ((e i).2 h) some⟩

theorem one (t : T A) (w : A → Nat) (l m : A → T C) (x y : T C)
    (e : weight w l m x y) :
    (mass w t = 0 → sub l t = sub m t) ∧
    (mass w t = 1 → Edit x y (sub l t) (sub m t)) := by
  induction t generalizing C with
  | var i => exact e i
  | @app A a b left right =>
    have hl := left w l m x y e
    have hr := right w l m x y e
    simp only [mass,sub]
    constructor
    · intro q
      rw [hl.1 (by omega),hr.1 (by omega)]
    · intro q
      by_cases h : mass w a = 0
      · rw [hl.1 h]
        exact .right _ (hr.2 (by omega))
      · rw [hr.1 (by omega)]
        exact .left _ (hl.2 (by omega))
  | lam _ ih =>
    have r := ih _ _ _ _ _ (descend e)
    exact ⟨fun h => congrArg lam (r.1 h),fun h => .under (r.2 h)⟩

theorem single (p : Row) (count : mass (fun _ => 1) p = 1) (e : Edit a b x y) :
    Edit a b (put p x) (put p y) :=
  (one p (fun _ => 1) (fun _ => x) (fun _ => y) a b
    (fun _ => ⟨(fun h => by cases h),fun _ => e⟩)).2 count
end OneHole

section Early
open WeakHead

def Binder (v : Closed) := ∃ b, Red v (lam b)
def Before (Y : Closed) :=
  ∀ m u, Path Y (m ·ₗ u) → Binder u

theorem retained (b : Binder x) (r : Red x y) : Binder y := by
  obtain ⟨_,e⟩ := b
  obtain ⟨_,d,k⟩ := Red.confluent r e
  obtain ⟨_,q⟩ := count k
  obtain ⟨_,rfl,_⟩ := binder q
  exact ⟨_,d⟩

theorem finalSlot (e : Before y) (r : Red y (x ·ₗ z)) : Binder z := by
  obtain ⟨_,p,q⟩ := WeakHead.factor r
  cases q with
  | app _ d => exact retained (e _ _ p) d

def Waits (h : Nat) (Z : Closed) :=
  ∀ i S, i < h → Rounds i Z S → ∃ m u, S = m ·ₗ u ∧ ¬ Binder u

theorem compelled (l : Waits h x) (r : Before y) (m : Compare i x y) : h ≤ i := by
  obtain ⟨z,u,v⟩ := m
  apply Nat.le_of_not_lt
  intro less
  obtain ⟨_,_,rfl,e⟩ := l _ _ less u
  exact e (finalSlot r v)

end Early

section Slots
open WeakHead
-- The marked address is given in *each* exterior reading of the same term.
-- The shapes and values off that address have not been equated in advance.
inductive Shared : {A : Type} → (A → Nat) → T A → T A → Prop where
  | hole {A : Type} {w : A → Nat} {i : A} : w i = 1 → Shared w (var i) (var i)
  | left {A : Type} {w : A → Nat} {r s t u : T A} :
      Shared w r s → mass w t = 0 → mass w u = 0 → Shared w (r ·ₗ t) (s ·ₗ u)
  | right {A : Type} {w : A → Nat} {r s t u : T A} :
      Shared w r s → mass w t = 0 → mass w u = 0 → Shared w (t ·ₗ r) (u ·ₗ s)
  | under {A : Type} {w : A → Nat} {r s : T (Option A)} :
      Shared (push w) r s → Shared w (lam r) (lam s)

variable {A C : Type} {w : A → Nat} {r s : T A}

theorem subAway (f : A → T A) (u : ∀ i, w i = 0 → f i = var i) (g : mass w r = 0) :
    sub f r = r := by
  induction r with
  | var i => exact u _ g
  | app _ _ lh rh =>
    rw [mass] at g
    rw [sub,lh f u (by omega),rh f u (by omega)]
  | lam _ ih =>
    rw [sub,ih (w := push w) (up f) _ g]
    intro i
    cases i with
    | none => exact fun _ => rfl
    | some i =>
      intro e
      rw [up,u i e]
      rfl

theorem sameAway {f g : A → T C} {ρ : C → A}
    (u : ∀ i, w i = 0 → ren ρ (f i) = var i)
    (v : ∀ i, w i = 0 → ren ρ (g i) = var i)
    (m : mass w r = 0) (n : mass w s = 0) (e : sub f r = sub g s) : r = s := by
  have d := congrArg (ren ρ) e
  rw [renSub,renSub,subAway _ u m,subAway _ v n] at d
  exact d

theorem extend {f : A → T C} {ρ : C → A}
    (u : ∀ i, w i = 0 → ren ρ (f i) = var i) :
    ∀ j, push w j = 0 → ren (Option.map ρ) (up f j) = var j := by
  rintro (_|i) d
  · rfl
  · rw [up,renRen]
    exact (renRen _ ρ some).symm.trans (congrArg (ren some) (u i d))

theorem two {x y u v : T A} (h : x = y) (e : u = v) : (x ·ₗ u) = (y ·ₗ v) := by
  rw [h,e]

theorem read {f g : A → T C} {ρ : C → A}
    (sp : Shared w r s)
    (u : ∀ i, w i = 0 → ren ρ (f i) = var i)
    (v : ∀ i, w i = 0 → ren ρ (g i) = var i)
    (e : sub f r = sub g s) : r = s ∧ ∃ i, w i = 1 ∧ f i = g i := by
  induction sp generalizing C with
  | hole hk => exact ⟨rfl,_,hk,e⟩
  | left _ m n ih =>
    obtain ⟨h,b⟩ := ih u v (app.inj e).1
    exact ⟨two h (sameAway u v m n (app.inj e).2),b⟩
  | right _ m n ih =>
    obtain ⟨h,b⟩ := ih u v (app.inj e).2
    exact ⟨two (sameAway u v m n (app.inj e).1) h,b⟩
  | @under A w r s sp ih =>
    obtain ⟨h,(_|i),j,k⟩ := ih (extend u) (extend v) (lam.inj e)
    · cases j
    simp only [up] at k
    have eq := congrArg (sub (plug (f i))) k
    rw [cancel,cancel] at eq
    exact ⟨congrArg lam h,i,j,eq⟩

theorem sharedSlot {G R S : Row} {m n : Closed}
    (l : Red G R) (r : Red P S) (f : Red x m) (g : Red y n)
    (slot : Shared (fun _ => 1) R S) (endpt : put R m = put S n) :
    Beta G P ∧ Beta x y := by
  obtain ⟨e,_,_,eq⟩ := read (f := fun _ => m) (g := fun _ => n)
    (ρ := Empty.elim) slot (fun _ h => by cases h) (fun _ h => by cases h) endpt
  subst S
  exact ⟨l.sound.trans r.sound.symm,f.sound.trans (eq.symm ▸ g.sound.symm)⟩
end Slots

#print axioms step
#print axioms syncMany
#print axioms unfold
#print axioms stack
#print axioms seedMove
#print axioms advance
#print axioms nested
#print axioms boundary
#print axioms above
#print axioms gain
#print axioms grow
#print axioms square
#print axioms quadratic
#print axioms traverse
#print axioms bound
#print axioms calcLimit
#print axioms top
#print axioms one
#print axioms single
#print axioms finalSlot
#print axioms compelled
#print axioms read
#print axioms sharedSlot
end Fibres""")
