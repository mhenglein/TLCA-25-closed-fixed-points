"""Test charging a selected data slot when another input is a function."""
print(r"""import FrontierResearch.OpenLabels.Fill
import FrontierResearch.Directed.Budget
import FrontierResearch.Directed.Delay
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
open FrontierResearch.Bohm FrontierResearch.OpenLabels FrontierResearch.WeakHead
set_option autoImplicit false
namespace Active
variable {V U : Type}

-- For use at one parallel move only. No opacity of a lambda filling.
abbrev Pool := Closed → Prop
def liftFlag (s : V → Bool) : Option V → Bool
  | none => false
  | some x => s x

inductive Place (p : Pool) : {V : Type} → (V → Bool) → T V → T V → Prop where
  | free {V : Type} {s : V → Bool} {x : V} :
      s x = false → Place p s (var x) (var x)
  | hole {V : Type} {s : V → Bool} {x : V} {X : Closed} :
      s x = true → p X → Place p s (var x) (closedIn X)
  | ap {V : Type} {s : V → Bool} {m n u v : T V} :
      Place p s m n → Place p s u v → Place p s (app m u) (app n v)
  | abs {V : Type} {s : V → Bool} {m n : T (Option V)} :
      Place p (liftFlag s) m n → Place p s (lam m) (lam n)

variable {p q : Pool} {s : V → Bool} {t : U → Bool} {a b c : T V}

theorem rename (h : Place p s a b) (r : V → U) (e : ∀ x, t (r x) = s x) :
    Place p t (ren r a) (ren r b) := by
  induction h generalizing U with
  | free w => exact .free ((e _).trans w)
  | hole w f =>
    rw [Fill.renClosed]
    exact .hole ((e _).trans w) f
  | ap _ _ i j => exact .ap (i r e) (j r e)
  | abs _ ih =>
    apply Place.abs
    apply ih
    intro x
    cases x with
    | none => rfl
    | some x => exact e x

theorem subst (h : Place p s a b) {f g : V → T U}
    (plain : ∀ x, s x = false → Place p t (f x) (g x))
    (kept : ∀ x, s x = true → ∃ y, f x = var y ∧ t y = true) :
    Place p t (sub f a) (sub g b) := by
  induction h generalizing U with
  | free e => exact plain _ e
  | hole e r =>
    obtain ⟨_,w,k⟩ := kept _ e
    rw [sub,w,closedSub]
    exact .hole k r
  | ap _ _ l r => exact .ap (l plain kept) (r plain kept)
  | abs _ ih =>
    apply Place.abs
    apply ih
    · intro x e
      cases x with
      | none => exact .free rfl
      | some x => exact rename (plain x e) some (fun _ => rfl)
    · intro x e
      cases x with
      | none => cases e
      | some x =>
        obtain ⟨y,w,k⟩ := kept x e
        exact ⟨some y,by rw [up,w]; rfl,k⟩

theorem contract {x y : T (Option V)} (h : Place p (liftFlag s) x y) (k : Place p s a b) :
    Place p s (sub (plug a) x) (sub (plug b) y) := by
  apply subst h
  · intro i e
    cases i with
    | none => exact k
    | some => exact .free e
  · intro i e
    cases i with
    | none => cases e
    | some x => exact ⟨x,rfl,e⟩

def Clean {V : Type} (s : V → Bool) : T V → Prop
  | var _ => True
  | lam v => Clean (liftFlag s) v
  | app v w => (∀ x, v = var x → s x = false) ∧ Clean s v ∧ Clean s w

theorem activeBinder {y : T (Option V)} (h : Place p s a (lam y))
    (avoid : ∀ x, a = var x → s x = false) :
    ∃ x, a = lam x ∧ Place p (liftFlag s) x y := by
  generalize e : lam y = k at h
  cases h with
  | abs u => cases e; exact ⟨_,rfl,u⟩
  | hole a _ => simp_all
  | free | ap => cases e

-- Only the input to this round must be clean. Future pruning is separate.
theorem project (tick : ∀ x y, p x → Par x y → q y)
    (h : Place p s a b) (dry : Clean s a) (step : Par b c) :
    ∃ u, Par a u ∧ Place q s u c := by
  induction h with
  | free e => cases step; exact ⟨_,.var _,.free e⟩
  | hole e r =>
    obtain ⟨_,u,rfl⟩ := Recurrence.unrenameStep _ step
    exact ⟨_,.var _,.hole e (tick _ _ r u)⟩
  | abs _ ih =>
    cases step with
    | lam g =>
      obtain ⟨_,v,w⟩ := ih dry g
      exact ⟨_,.lam v,.abs w⟩
  | ap l _ ih jh =>
    rw [Clean] at dry
    cases step with
    | app d f =>
      obtain ⟨_,v,w⟩ := ih dry.2.1 d
      obtain ⟨_,u,k⟩ := jh dry.2.2 f
      exact ⟨_,.app v u,.ap w k⟩
    | root d f =>
      obtain ⟨_,rfl,_⟩ := activeBinder l dry.1
      obtain ⟨_,v,w⟩ := ih dry.2.1 (.lam d)
      obtain ⟨_,u,k⟩ := jh dry.2.2 f
      cases v with
      | lam v =>
        cases w with
        | abs z => exact ⟨_,.root v u,contract z k⟩

def further (p : Pool) (x : Closed) := ∃ y, Red x y ∧ p y

theorem finish (h : Place (further p) s a b) :
    ∃ c, Red b c ∧ Place p s a c := by
  induction h with
  | free e => exact ⟨_,.refl,.free e⟩
  | hole e r =>
    obtain ⟨_,u,v⟩ := r
    exact ⟨_,Generator.renameRed u Empty.elim,.hole e v⟩
  | abs _ ih =>
    obtain ⟨_,u,v⟩ := ih
    exact ⟨_,.lam u,.abs v⟩
  | ap _ _ i j =>
    obtain ⟨_,u,v⟩ := i
    obtain ⟨_,c,d⟩ := j
    exact ⟨_,.app u c,.ap v d⟩

theorem cleanCharge (tick : ∀ x y, p x → Par x y → further q y)
    (h : Place p s a b) (dry : Clean s a) (step : Par b c) :
    ∃ u v, Par a u ∧ Red c v ∧ Place q s u v := by
  obtain ⟨u,d,w⟩ := project tick h dry step
  obtain ⟨v,k,r⟩ := finish w
  exact ⟨u,v,d,k,r⟩

-- No requirement that the endpoint of a single parallel step be paid.
def Future (p : T V → Prop) (x : T V) := ∃ y, Red x y ∧ p y
def StepsForward (f : Nat → T V → Prop) :=
  ∀ {i x y}, f i x → Par x y → Future (f (i+1)) y

theorem rounds {f : Nat → T V → Prop} (step : StepsForward f)
    {m n : Nat} {x y : T V} (h : f m x) (r : Rounds n x y) :
    Future (f (m+n)) y := by
  induction n generalizing x y m with
  | zero => cases r; exact ⟨_,.refl,h⟩
  | succ n ih =>
    cases r with
    | more d ds =>
      obtain ⟨u,ry,h'⟩ := step h d
      obtain ⟨t,v,r⟩ := rectangle ds ry
      obtain ⟨_,rd,k⟩ := ih h' v
      exact ⟨_,r.trans rd,by rw [show m+(n+1)=m+1+n by omega]; exact k⟩

structure Row (V : Type) where
  old : T V
  seed : T V
  same : Beta seed old
  paid : Nat → T V → Prop
  start : paid 0 seed
  step : StepsForward paid

namespace Row

def meets (r : Row V) (n : Nat) := Future (r.paid n) r.old

theorem after {r : Row V} {i c : Nat} {y : T V}
    (w : r.paid i y) (h : Compare c y r.old) : r.meets (i+c) := by
  obtain ⟨_,s,t⟩ := h
  obtain ⟨_,u,v⟩ := rounds r.step w s
  exact ⟨_,t.trans u,v⟩

theorem existsPrice (r : Row V) : ∃ n, r.meets n := by
  obtain ⟨n,d⟩ := compareIff.mp r.same
  exact ⟨_,after r.start d⟩

theorem least (r : Row V) :
    ∃ n, r.meets n ∧ ∀ j, r.meets j → n ≤ j := by
  obtain ⟨n,h⟩ := r.existsPrice
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases t : ∃ j, j < n ∧ r.meets j
    · obtain ⟨j,e,f⟩ := t
      exact ih j e f
    · refine ⟨n,h,fun j e => ?_⟩
      exact Nat.le_of_not_lt (fun b => t ⟨j,b,e⟩)

noncomputable def price (r : Row V) : Nat := Classical.choose r.least

theorem achieved (r : Row V) : r.meets r.price := (Classical.choose_spec r.least).1

theorem minimal (r : Row V) {i : Nat} (h : r.meets i) : r.price ≤ i :=
  (Classical.choose_spec r.least).2 _ h

-- A blocked extension at i supplies a cheaper child or a free
-- representative of it. The comparison always charges the child side.
def Blocked (r s : Row V) (k c : Nat) :=
  ∀ n t, Red r.old t → r.paid n t →
    k ≤ n ∧ ∃ u, s.paid (n-k) u ∧ Compare c u s.old

theorem edge {r s : Row V} {k c : Nat} (h : Blocked r s k c) :
    s.price + k ≤ r.price + c := by
  obtain ⟨_,d,p⟩ := r.achieved
  obtain ⟨b,_,u,e⟩ := h _ _ d p
  have l := s.minimal (after u e)
  omega

def total (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total cost j + cost j

theorem chain (r : Nat → Row V) (k : Nat) (c : Nat → Nat)
    (h : ∀ i, Blocked (r i) (r (i+1)) k (c i)) (n : Nat) :
    (r n).price + n*k ≤ (r 0).price + total c n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have q := edge (h n)
    rw [Nat.succ_mul,total]
    omega

theorem cycle (r : Nat → Row V) (k : Nat) (c : Nat → Nat) (n : Nat)
    (eq : r n = r 0) (h : ∀ i, Blocked (r i) (r (i+1)) k (c i)) :
    n*k ≤ total c n := by
  have b := chain r k c h n
  rw [eq] at b
  omega

end Row
-- A normal observation list leaves each forced step compulsory.
namespace Charges
open FrontierResearch.Directed.Delay FrontierResearch.Factor

def applyAll {V : Type} (t : T V) : List (T V) → T V
  | [] => t
  | a::l => applyAll (app t a) l

theorem args (x y : Closed) (h : Tick x y)
    (l : List Closed) (good : ∀ z ∈ l, normal z = true) :
    Tick (applyAll x l) (applyAll y l) := by
  induction l generalizing x y with
  | nil => exact h
  | cons a l ih =>
    exact ih _ _ (h.arg (good a (by simp))) (fun z g => good z (by simp [g]))

def wrap {V : Type} : Nat → T V → T V
  | 0,t => t
  | n+1,t => lam (ren some (wrap n t))

theorem through {x y : T V} (h : Par x y) (n : Nat) :
    Par (wrap n x) (wrap n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .lam (ih.rename some)

theorem unprefix {x y : T V} {n : Nat} (h : Par (wrap n x) y) :
    ∃ z, Par x z ∧ y = wrap n z := by
  induction n generalizing y with
  | zero => exact ⟨y,h,rfl⟩
  | succ n ih =>
    rw [wrap] at h
    cases h with
    | lam w =>
      obtain ⟨_,u,rfl⟩ := Recurrence.unrenameStep _ w
      obtain ⟨z,v,rfl⟩ := ih u
      exact ⟨z,v,rfl⟩

theorem oneTick {x y z : Closed} (h : Tick x y)
    (l : List Closed) (good : ∀ w ∈ l, normal w = true) (n : Nat)
    (r : Par (wrap n (applyAll x l)) z) :
    z = wrap n (applyAll x l) ∨ z = wrap n (applyAll y l) := by
  obtain ⟨w,e,rfl⟩ := unprefix r
  rcases (args x y h l good).2 w e with u|u
  · exact .inl (by rw [u])
  · exact .inr (by rw [u])

end Charges

#print axioms activeBinder
#print axioms project
#print axioms finish
#print axioms cleanCharge
#print axioms rounds
#print axioms Row.existsPrice
#print axioms Row.edge
#print axioms Row.chain
#print axioms Row.cycle
#print axioms Charges.args
#print axioms Charges.unprefix
#print axioms Charges.oneTick
end Active""")
