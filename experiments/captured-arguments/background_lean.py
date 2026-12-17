"""Test simultaneous fillings, two-probe cancellation, a common delay and route covers."""
print(r"""import FrontierResearch.OpenLabels.Fill
import FrontierResearch.Probes

open FrontierResearch FrontierResearch.T FrontierResearch.Bohm
open FrontierResearch.OpenLabels FrontierResearch.OpenLabels.Fill
open FrontierResearch.Injective (it itCongr itAdd OneToOne)
set_option autoImplicit false
namespace Background
variable {V : Type}

-- With a partial assignment, replace each selected variable by a closed zero.
def value (s : V → Option Closed) (x : V) : T V :=
  match s x with
  | none => var x
  | some a => closedIn a

theorem initialFilling (t : T V) (s : V → Option Closed)
    (zero : ∀ x a, s x = some a → Wait.Zero a) : Fills s t (sub (value s) t) := by
  induction t with
  | var x =>
    rw [sub, value]
    cases e : s x with
    | none => exact .v e
    | some a => exact .atZero e (zero _ _ e) .refl
  | app _ _ l r => exact .ap (l s zero) (r s zero)
  | lam b ih =>
    have h : up (value s) = value (Fill.lift s) := by
      funext x
      cases x with
      | none => rfl
      | some x =>
        simp only [up, value, Fill.lift]
        cases s x with
        | none => rfl
        | some a => exact renClosed a some
    rw [sub,h]
    apply Fills.abs
    exact ih _ (by
      intro i a eq
      cases i with
      | none => cases eq
      | some x => exact zero _ _ eq)

-- All open axes and any given prior advancement of the common template.
theorem together {k : Nat} (s : Fin k → V → Option Closed) (m n : T V)
    (prior : Red m n) (r : Fin k → T V)
    (zero : ∀ i x a, s i x = some a → Wait.Zero a)
    (axes : ∀ i, Beta (sub (value (s i)) m) (r i)) :
    ∃ o, Red n o ∧ ∀ i, ∃ y, Red (r i) y ∧ Fills (s i) o y := by
  have h : ∀ i, ∃ v y, Red n v ∧ Red (r i) y ∧ Fills (s i) v y := by
    intro i
    obtain ⟨a,p,q⟩ := churchRosser.mp (axes i)
    obtain ⟨b,u,w⟩ := pull (initialFilling m (s i) (zero i)) p
    obtain ⟨c,f,g⟩ := prior.confluent u
    obtain ⟨d,l,j⟩ := push w g
    exact ⟨c,d,f,q.trans l,j⟩
  let y (i : Fin k) := Classical.choose (Classical.choose_spec (h i))
  have h' : ∀ i, Red (r i) (y i) ∧ ∃ b, Red n b ∧ Fills (s i) b (y i) := by
    intro i
    obtain ⟨a,b,c⟩ := Classical.choose_spec (Classical.choose_spec (h i))
    exact ⟨b,_,a,c⟩
  obtain ⟨o,g,f⟩ := joinFamily s y (fun i => (h' i).2)
  refine ⟨o,g,?_⟩
  intro i
  obtain ⟨v,p,q⟩ := f i
  exact ⟨v,(h' i).1.trans p,q⟩

-- No use of an omega-rule: cancellation at just two closed probes.
theorem trivialRight (F : Closed) (Q : T Unit)
    (separate : ∀ x, x = Factor.omegaTerm ∨ x = ident →
      ∀ u, Beta (app F u) (app F x) → Beta u x)
    (eq : Beta (app (closedIn F) Q) (app (closedIn F) (var ()))) :
    Red Q (var ()) := by
  have h : ∀ x, Beta (app F (sub (fun _ => x) Q)) (app F x) := by
    intro x
    obtain ⟨b,l,r⟩ := churchRosser.mp eq
    have p := (Probes.subRed (fun _ => x) l).sound.trans (Probes.subRed (fun _ => x) r).sound.symm
    simpa only [sub,closedSub,closedSelf] using p
  exact Probes.openProbe Q (separate _ (.inl rfl) _ (h _)) (separate _ (.inr rfl) _ (h _))

theorem byInjection (F : Closed) (Q : T Unit) (inj : OneToOne F)
    (eq : Beta (app (closedIn F) Q) (app (closedIn F) (var ()))) :
    Red Q (var ()) :=
  trivialRight F Q (fun x _ u e => inj u x e) eq

-- A tree with siblings restored to A. A direction chooses the changed child.
def walk (C A : Closed) : List Bool → Closed → Closed
  | [], y => y
  | true :: d, y => app (app C A) (walk C A d y)
  | false :: d, y => app (app C (walk C A d y)) A

variable {C A F : Closed} {a : Nat}
structure Delay (C A F : Closed) (a : Nat) : Prop where
  left : ∀ x, Beta (app (app C x) A) (app F x)
  right : ∀ x, Beta (it F a (app (app C A) x)) (it F (a+1) x)

theorem repeatAxis (h : Delay C A F a) (d : List Bool) (y : Closed) :
    Beta (it F a (walk C A d y)) (it F (a + d.length) y) := by
  induction d with
  | nil => exact .refl
  | cons i d ih =>
    rw [List.length_cons,Nat.add_succ,it]
    have step : Beta (it F a (walk C A (i :: d) y)) (it F (a+1) (walk C A d y)) := by
      cases i with
      | true => exact h.right _
      | false =>
        have e := itCongr (F:=F) .refl a (h.left (walk C A d y))
        rw [Nat.add_comm a 1,itAdd]
        exact e
    exact step.trans (.app .refl ih)

theorem fixedAxis (h : Delay C A F a) (d : List Bool) {y : Closed} (fy : Fixed F y) :
    Beta (it F a (walk C A d y)) y := by
  have all : ∀ k, Beta (it F k y) y := by
    intro k
    induction k with
    | zero => exact .refl
    | succ _ ih => exact (Beta.app .refl ih).trans fy
  exact (repeatAxis h d y).trans (all _)

-- Bits are consumed only at applications. Treat each route as an infinite
-- bitstream, so its length need not be a bound on any normalization.
abbrev Route := Nat → Bool
def tail (r : Route) : Route := fun k => r (k+1)
def tip {V : Type} (r : Route) : T V → Option V
  | var x => some x
  | app b c => if r 0 then tip (tail r) c else tip (tail r) b
  | lam b => (tip r b).join

theorem renameTip {U : Type} (t : T V) (f : V → U) (r : Route) :
    tip r (ren f t) = (tip r t).map f := by
  induction t generalizing U r with
  | var => rfl
  | app b c l h =>
    simp only [tip,ren]
    cases r 0 <;> simp only [Bool.false_eq_true, if_false, if_true, l, h]
  | lam b ih =>
    rw [ren,tip,tip,ih]
    cases e : tip r b with
    | none => rfl
    | some u => cases u <;> rfl

theorem closedTip (x : Closed) (r : Route) : tip (V:=V) r (closedIn x) = none := by
  rw [closedIn,renameTip]
  cases tip r x with
  | none => rfl
  | some a => cases a

theorem originalTip {s : V → Option Closed} {t u : T V}
    (fill : Fills s t u) (r : Route) {x : V} (hit : tip r u = some x) :
    tip r t = some x := by
  induction fill generalizing r with
  | v => exact hit
  | atZero => rw [closedTip] at hit; contradiction
  | ap _ _ l h =>
    rw [tip] at hit ⊢
    cases e : r 0 with
    | false => simp only [e,Bool.false_eq_true,if_false] at hit ⊢; exact l _ hit
    | true => simp only [e,if_true] at hit ⊢; exact h _ hit
  | abs a ih =>
    rw [tip] at hit ⊢
    have lift {w : Option (Option _)} (h : w.join = some x) : w = some (some x) := by
      cases w with
      | none => cases h
      | some y => exact congrArg some h
    rw [ih _ (lift hit)]
    rfl

theorem distinctRoutes {t u v : T V} {s g : V → Option Closed}
    {x y : V} (ne : x ≠ y) (f : Fills s t u) (h : Fills g t v) (r q : Route)
    (a : tip r u = some x) (b : tip q v = some y) : r ≠ q := by
  intro e
  subst q
  exact ne (Option.some.inj ((originalTip f r a).symm.trans (originalTip h r b)))

-- A lower bound on a cover, without any promise that term shapes match in
-- advance, or that a route successfully follows every reduction.
theorem coverSize {k : Nat} (s : Fin k → Fin k → Option Closed)
    (m : T (Fin k)) (r : Fin k → T (Fin k))
    (zero : ∀ i x a, s i x = some a → Wait.Zero a)
    (axes : ∀ i, Beta (sub (value (s i)) m) (r i))
    (routes : List Route)
    (cover : ∀ i y, Red (r i) y → ∃ q, q ∈ routes ∧ tip q y = some i) :
    k ≤ routes.length := by
  obtain ⟨t,_,H⟩ := together s m m .refl r zero axes
  have hit : ∀ i, ∃ q, q ∈ routes ∧ tip q t = some i := by
    intro i
    obtain ⟨y,u,v⟩ := H i
    obtain ⟨q,mem,e⟩ := cover i y u
    exact ⟨q,mem,originalTip v q e⟩
  let b := fun i => Classical.choose (hit i)
  have good : ∀ i, b i ∈ routes ∧ tip (b i) t = some i :=
    fun i => Classical.choose_spec (hit i)
  have nd : ((List.finRange k).map b).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange k)
    intro i j ne e
    exact ne (Option.some.inj ((good i).2.symm.trans
      ((congrArg (fun q => tip q t) e).trans (good j).2)))
  have mem : (List.finRange k).map b ⊆ routes := by
    intro q qin
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp qin
    exact (good i).1
  simpa only [List.length_map,List.length_finRange] using nd.length_le_of_subset mem

-- Build exponentially many actual open axes. L can be the abstraction of
-- any power, including the one obtained from a collision.
def size : Nat → Nat
  | 0 => 1
  | k+1 => size k + size k

theorem size_eq (k : Nat) : size k = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [size,ih,Nat.pow_succ,Nat.mul_two]

def tree (C : Closed) : (k : Nat) → (Fin (size k) → T V) → T V
  | 0, f => f (Fin.mk 0 (by decide))
  | k+1, f => app (app (closedIn C) (tree C k (fun j => f (Fin.castAdd (size k) j))))
                                  (tree C k (fun j => f (Fin.natAdd (size k) j)))

theorem treeSub {U : Type} (C : Closed) (k : Nat) (f : Fin (size k) → T V)
    (s : V → T U) : sub s (tree C k f) = tree C k (fun i => sub s (f i)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tree,sub,closedSub,ih]

def branch (C : Closed) (x y : T V) := app (app (closedIn C) x) y
structure Axes (V : Type) (C A L : Closed) : Prop where
  fixed : Beta (app (closedIn L) (closedIn A) : T V) (closedIn A)
  left : ∀ x : T V, Beta (branch C x (closedIn A)) (app (closedIn L) x)
  right : ∀ y : T V, Beta (branch C (closedIn A) y) (app (closedIn L) y)

variable {L : Closed}
theorem untouched (p : Axes V C A L) (k : Nat) (g : Fin (size k) → T V)
    (all : ∀ i, g i = closedIn A) : Beta (tree C k g) (closedIn A) := by
  induction k with
  | zero => rw [tree,all]; exact .refl
  | succ k ih =>
    rw [tree]
    exact (Beta.app (.app .refl (ih _ (fun _ => all _))) (ih _ (fun _ => all _))).trans
      ((p.left _).trans p.fixed)

theorem chosen (p : Axes V C A L) (k : Nat) (g : Fin (size k) → T V)
    (i : Fin (size k)) (all : ∀ j, j ≠ i → g j = closedIn A) :
    Beta (tree C k g) (it (closedIn L) k (g i)) := by
  induction k with
  | zero =>
    have e : i = (Fin.mk 0 (by decide) : Fin (size 0)) := by
      apply Fin.ext
      have a := i.isLt
      change i.val < 1 at a
      change i.val = 0
      omega
    subst i; exact .refl
  | succ k ih =>
    rw [tree,it]
    refine Fin.addCases (m:=size k) (n:=size k)
      (motive := fun t => (∀ j, j ≠ t → g j = closedIn A) →
        Beta (tree C (k+1) g) (it (closedIn L) (k+1) (g t))) ?_ ?_ i all
    · intro t same
      rw [tree,it]
      have l := ih (fun j => g (Fin.castAdd (size k) j)) t
        (fun j e => same _ (by intro eq; have z := congrArg Fin.val eq; exact e (Fin.ext z)))
      have r := untouched p k (fun j => g (Fin.natAdd (size k) j))
        (fun j => same _ (by intro e; have z := congrArg Fin.val e; simp only [Fin.val_natAdd,
          Fin.val_castAdd] at z; omega))
      exact (Beta.app (.app .refl l) r).trans (p.left _)
    · intro t same
      rw [tree,it]
      have r := ih (fun j => g (Fin.natAdd (size k) j)) t
        (fun j e => same _ (by
          intro eq
          have z := congrArg Fin.val eq
          simp only [Fin.val_natAdd] at z
          exact e (Fin.ext (Nat.add_left_cancel z))))
      have l := untouched p k (fun j => g (Fin.castAdd (size k) j))
        (fun j => same _ (by intro e; have z := congrArg Fin.val e; simp only [Fin.val_natAdd,
          Fin.val_castAdd] at z; omega))
      exact (Beta.app (.app .refl l) r).trans (p.right _)

theorem exponential (k : Nat) (p : Axes (Fin (size k)) C A L)
    (z : Wait.Zero A) (W : Closed) (r : Fin (size k) → T (Fin (size k)))
    (post : ∀ i, Beta (app (closedIn W) (it (closedIn L) k (var i))) (r i))
    (routes : List Route)
    (cover : ∀ i y, Red (r i) y → ∃ q, q ∈ routes ∧ tip q y = some i) :
    2^k ≤ routes.length := by
  let s := fun i j : Fin (size k) => if j = i then none else some A
  rw [← size_eq]
  apply coverSize s (app (closedIn W) (tree C k var)) r _ _ routes cover
  · intro i j u e
    by_cases h : j = i
    · simp [s,h] at e
    · simp [s,h] at e; subst u; exact z
  · intro i
    rw [sub,closedSub,treeSub]
    refine Beta.trans (.app .refl ?_) (post i)
    have h := chosen p k (fun j => sub (value (s i)) (var j)) i (by
      intro j ne
      simp [sub,value,s,ne])
    simpa only [sub,value,s,if_true] using h

#print axioms size_eq
#print axioms treeSub
#print axioms untouched
#print axioms chosen
#print axioms exponential

#print axioms coverSize

#print axioms renameTip
#print axioms closedTip
#print axioms originalTip
#print axioms distinctRoutes

#print axioms initialFilling
#print axioms together
#print axioms trivialRight
#print axioms byInjection
#print axioms repeatAxis
#print axioms fixedAxis
end Background""")
