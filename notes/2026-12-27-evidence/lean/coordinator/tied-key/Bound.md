# Bound.lean

Historical Lean input for coordinator/tied-key. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Spectrum
import FrontierResearch.Directed.Budget

/- Can testing only two literal parameters force the whole count at both,
   given the fixed key list, the trial links and negative-test coverage?
   What does the one-arm projection say for the iterated actual equation?
   No proof of the list implementation, the schedules or separation here. -/
namespace Tied
open FrontierResearch FrontierResearch.T FrontierResearch.Spectrum
open FrontierResearch.Directed.Budget
set_option autoImplicit false
local infixl:70 " ◃ " => T.app

def build (o c v p : Closed) := o ◃ c ◃ v ◃ p
def F (o p : Closed) (v : Closed → Closed → Closed) (c x : Closed) :=
  build o c (v c x) p
def Tgt (o p : Closed) (v : Closed → Closed → Closed) (k b c : Closed) :=
  build o c (v k b) p
def it (h : Closed → Closed) : Nat → Closed → Closed
  | 0, x => x
  | n+1, x => h (it h n x)

structure Setup where
  o : Closed
  p : Closed
  b : Closed
  k : Closed
  q : Closed → Closed → Closed
  v : Closed → Closed → Closed
  g : Closed
  ok : Closed → Closed → Nat → Prop
  rigid : ∀ {i a d e s t}, Beta (build o i a s) (build o d e t) → Beta i d
  pc : Beta (F o p v k p) p
  bc : Beta (F o p v k b) b
  congr : ∀ {u w x y}, Beta u w → Beta x y → Beta (v u x) (v w y)
  key : ∀ {a x}, (a = p ∨ a = b) → (Beta (q a x) k ↔
    (Beta a p ∧ Beta x p) ∨ Beta x b ∨ ∃ c, Beta x (Tgt o p v k b c))
  actual : ∀ a x, Beta (g ◃ a ◃ x) (F o p v (q a x) x)
  valid : ∀ {a x n}, ok a x n → Fixed (g ◃ a) x
  full : ∀ {a x}, (a = p ∨ a = b) → Fixed (g ◃ a) x →
    (¬ Beta (q a x) k) → ∃ n, ok a x n
  issued : ∀ {a x n}, ok a x n →
    Beta (v (q a x) (it (F o p v (q a x)) n x)) (v k b)

variable (s : Setup) {a x y c d : Closed} {n i : Nat}
def form := F s.o s.p s.v
def body := Tgt s.o s.p s.v s.k s.b
def G (a x : Closed) := form s (s.q a x) x
def At (a : Closed) := a = s.p ∨ a = s.b

theorem fe (e : Beta c d) (h : Beta x y) :
    Beta (form s c x) (form s d y) :=
  .app (.app (.app .refl e) (s.congr e h)) .refl

theorem actual (h : Fixed (s.g ◃ a) x) : Beta (G s a x) x :=
  (s.actual _ _).symm.trans h

theorem exp (h : Beta (form s c x) x) (n : Nat) :
    Beta (it (form s c) n x) x := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (fe s .refl ih).trans h

theorem restore (e : Beta c s.k) : Beta (body s c) s.b :=
  (Beta.app (Beta.app (Beta.app .refl e) .refl) .refl).trans s.bc

theorem forced (r : At s a) (l : s.ok a x n) :
    Beta (s.q a x) s.k ∧ Beta x s.b := by
  have h := actual s (s.valid l)
  have link := (s.congr (Beta.refl (m:=s.q a x))
    (exp s (c:=s.q a x) h n).symm).trans (s.issued l)
  have w : Beta x (body s (s.q a x)) := h.symm.trans (.app (.app .refl link) .refl)
  have k := (s.key r).mpr (.inr (.inr ⟨_,w⟩))
  exact ⟨k,w.trans (restore s k)⟩

theorem rows (r : At s a) :
    Fixed (s.g ◃ a) x ↔ (Beta a s.p ∧ Beta x s.p) ∨ Beta x s.b := by
  constructor
  · intro l
    have e : Beta (s.q a x) s.k := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨_,t⟩ := s.full r l bad
      exact bad (forced s r t).1
    rcases (s.key r).mp e with h|h|⟨c,h⟩
    · exact .inl h
    · exact .inr h
    · have a1 := s.rigid ((actual s l).trans h)
      exact .inr (h.trans (restore s (a1.symm.trans e)))
  · intro h
    have k := (s.key r).mpr (h.elim Or.inl (fun u => .inr (.inl u)))
    apply (s.actual a x).trans
    rcases h with ⟨_,e⟩|e
    · exact (fe s k e).trans (s.pc.trans e.symm)
    · exact (fe s k e).trans (s.bc.trans e.symm)

theorem atP (x : Closed) :
    Fixed (s.g ◃ s.p) x ↔ Beta x s.p ∨ Beta x s.b := by
  rw [rows s (Or.inl rfl)]
  exact ⟨fun h => h.imp And.right id,fun h => h.imp (fun d => ⟨.refl,d⟩) id⟩

theorem atB (x : Closed) : Fixed (s.g ◃ s.b) x ↔ Beta x s.b := by
  rw [rows s (Or.inr rfl)]
  exact ⟨fun h => h.elim (fun d => d.2.trans d.1.symm) id, Or.inr⟩

theorem spectrum (sep : ¬ Beta s.p s.b) (n : Nat) :
    Projection.Exactly (Fixed (chain s.g n ◃ s.p)) (n+1) :=
  every (B := s.b) ⟨⟨sep,atP s⟩,atB s⟩ n

#print axioms forced
#print axioms atP
#print axioms atB
#print axioms spectrum

def inert (m : Closed) := ∀ {b}, Red m (lam b) → False

theorem inertMore {m : Closed} (e : inert m) (t : Closed) : inert (m ◃ t) := by
  intro b h
  obtain ⟨_,u⟩ := Directed.Budget.count h
  obtain ⟨_,_,a,_⟩ := inertApp u e
  cases a

theorem split {m v u w : Closed} (e : inert m) (f : inert v)
    (h : Compare i (m ◃ u) (v ◃ w)) : Compare i m v ∧ Compare i u w := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,_,rfl,l1,l2⟩ := inertApp l e
  obtain ⟨_,t⟩ := Directed.Budget.count r
  obtain ⟨_,_,a,r1,r2⟩ := inertApp t f
  cases a
  exact ⟨⟨_,l1,erase r1⟩,⟨_,l2,erase r2⟩⟩

theorem core (e : inert s.o) (h : Compare i (form s c x) (form s d y)) :
    Compare i c d := by
  have r := (split (inertMore (inertMore e _) _) (inertMore (inertMore e _) _) h).1
  have t := (split (inertMore e _) (inertMore e _) r).1
  exact (split e e t).2

structure ProjectionLaw : Prop where
  head : inert s.o
  shape : ∃ t r, s.p = (lam t ◃ r)
  openP : ∃ z, Red z (form s s.k s.p) ∧ ∀ {t}, Par s.p t → t = s.p ∨ t = z
  read : ∀ {x i}, Compare i s.k (s.q s.p x) →
    Compare i s.p x ∨ Compare i s.b x ∨ ∃ c, Compare i (body s c) x

theorem notP (e : ProjectionLaw s) (x : Closed) (r : Red (G s s.p x) s.p) :
    False := by
  obtain ⟨_,l⟩ := Directed.Budget.count r
  obtain ⟨_,_,h,u,_⟩ := inertApp l (inertMore (inertMore e.head _) _)
  obtain ⟨_,_,k⟩ := e.shape
  rw [k] at h
  cases h
  exact (inertMore (inertMore e.head _) _) (erase u)

theorem spend (e : ProjectionLaw s) (h : Compare i s.p (G s s.p x)) :
    ∃ j, j < i ∧ Compare j s.k (s.q s.p x) := by
  induction i with
  | zero =>
    obtain ⟨_,l,r⟩ := h
    cases l
    exact (notP s e x r).elim
  | succ i ih =>
    obtain ⟨_,l,r⟩ := h
    obtain ⟨z,k,hz⟩ := e.openP
    cases l with
    | more a b =>
      rcases hz a with rfl|rfl
      · obtain ⟨j,f,g⟩ := ih ⟨_,b,r⟩
        exact ⟨j,by omega,g⟩
      · have d : Compare i _ (G s s.p x) := ⟨_,b,r⟩
        exact ⟨i,by omega,core s e.head (d.left k)⟩

def rowPower (n : Nat) := it (G s s.p) n s.p

theorem rowP (n : Nat) : Beta (rowPower s n) s.p := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact (s.actual _ _).symm.trans ((Beta.app .refl ih).trans ((atP s _).mpr (.inl .refl)))

theorem lock (e : ProjectionLaw s) (sep : ¬ Beta s.p s.b)
    (h : Compare i s.k (s.q s.p (rowPower s n))) :
    Compare i s.p (rowPower s n) := by
  have p := rowP s n
  rcases e.read h with k|k|⟨c,k⟩
  · exact k
  · exact (sep (p.symm.trans k.sound.symm)).elim
  · have j := k.sound.trans p
    have eq := s.rigid (j.trans s.pc.symm)
    exact (sep (j.symm.trans (restore s eq))).elim

theorem price (e : ProjectionLaw s) (sep : ¬ Beta s.p s.b)
    (h : Compare i s.p (rowPower s n)) : n ≤ i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨j,l,m⟩ := spend s e h
    have g := ih (lock s e sep m)
    omega

theorem keyCost (e : ProjectionLaw s) (sep : ¬ Beta s.p s.b)
    (h : Compare i s.k (s.q s.p (rowPower s n))) : n ≤ i :=
  price s e sep (lock s e sep h)

theorem forcedMerge (e : ProjectionLaw s) (small : i < n)
    (offer : (¬ Compare i s.k (s.q s.p (rowPower s n))) →
      ∃ d, s.ok s.p (rowPower s n) d) : Beta s.p s.b := by
  apply Classical.byContradiction
  intro sep
  obtain ⟨_,l⟩ := offer (fun t => (Nat.not_le.mpr small) (keyCost s e sep t))
  exact sep ((rowP s n).symm.trans (forced s (.inl rfl) l).2)

#print axioms spend
#print axioms price
#print axioms keyCost
#print axioms forcedMerge


/- A compact spelling can make every framework application in one round.
   This costs only one extra unit even at an unbounded price on its arm. -/
variable {m : Nat}
theorem advance (a : Rounds m x y) (c : Compare i d x) :
    Compare (i+m) d y := by
   obtain ⟨_,l,r⟩ := c
   obtain ⟨_,b,e⟩ := rectangle a r
   exact ⟨_,append l b,e⟩

theorem packedCost (e : ProjectionLaw s) (sep : ¬ Beta s.p s.b)
    (a : Rounds m (s.q s.p x) (s.q s.p (rowPower s n)))
    (c : Compare i s.k (s.q s.p x)) : n ≤ i + m :=
  keyCost s e sep (advance a c)

theorem forcedCompact (e : ProjectionLaw s) (small : i + m < n)
    (a : Rounds m (s.q s.p x) (s.q s.p (rowPower s n))) (b : Red x (rowPower s n))
    (offer : (¬ Compare i s.k (s.q s.p x)) → ∃ d, s.ok s.p x d) :
    Beta s.p s.b := by
  apply Classical.byContradiction
  intro sep
  obtain ⟨_,l⟩ := offer (fun t => (Nat.not_le.mpr small) (packedCost s e sep a t))
  exact sep (((b.sound.trans (rowP s n)).symm).trans (forced s (.inl rfl) l).2)

def word (h : Closed) (n : Nat) (x : Closed) := it (app h) n x
theorem allTogether (h : Closed)
    (hs : ∀ {u w : Closed}, Par u w → Par (h ◃ u) (G s s.p w))
    (n : Nat) : Par (word h n s.p) (rowPower s n) := by
  induction n with
  | zero => exact .refl _
  | succ _ ih => exact hs ih

def respects (f : Closed → Closed) := ∀ {x y}, Par x y → Par (f x) (f y)
theorem capped (a : Rounds i x y) (f : Closed → Closed) (r : respects f) :
    Rounds i (f x) (f y) := by
  induction a with
  | done => exact .done
  | more b _ ih => exact .more (r b) ih

theorem ladder (h : Closed)
    (hs : ∀ {u w : Closed}, Par u w → Par (h ◃ u) (G s s.p w))
    (ok : respects (G s s.p)) (n : Nat)
    (a : Rounds i s.p y) (b : Rounds m (G s s.p s.p) y) :
    Rounds (i+1) (word h (n+1) s.p) (G s s.p (word h n y)) ∧
    Rounds (m+1) (G s s.p (word h (n+1) s.p)) (G s s.p (word h n y)) := by
  have r : respects (word h n) := by
    intro x z d
    induction n with
    | zero => exact d
    | succ _ ih => exact .app (.refl _) ih
  have u : word h (n+1) s.p = word h n (h ◃ s.p) := by
    clear r
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (app h) ih
  refine ⟨.more (hs (.refl _)) (capped (capped a _ r) _ ok),?_⟩
  rw [u]
  exact capped (capped (.more (hs (.refl _)) b) _ r) _ ok

#print axioms forcedCompact
#print axioms allTogether
#print axioms ladder
end Tied

```
