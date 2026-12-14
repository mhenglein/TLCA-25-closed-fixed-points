import FrontierResearch.OrdinaryInterpolation.Copy

/-! Prescribe finitely many raw names on independent inputs while retaining
    the ability to meet every finite list of local tests. -/
namespace FrontierResearch.OrdinaryInterpolation.Prefix
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Copy FiniteInterpolation.Trial
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open DeedBox.Missed (post applyPost)
open StreamGap (select selectRun)
open EquationStreams (coord fill reads)

def get : Nat → Closed
  | 0 => select K
  | i+1 => post (get i) (select (const I))

theorem lookup (i : Nat) (w : Closed) : Beta (get i ·ₗ w) (coord i w) := by
  induction i generalizing w with
  | zero => exact selectRun _ _
  | succ i h =>
    rw [get,coord]
    exact (applyPost _ _ _).trans ((Beta.app .refl (selectRun _ _)).trans (h _))

def At (C E : Closed) (d : Nat → Closed) (j : Nat) (h : Closed) :=
  Beta (h ·ₗ (E ·ₗ get j)) (P C ·ₗ d j)

def On (C E : Closed) (d : Nat → Closed) (n : Nat) (h : Closed) :=
  ∀ j < n, At C E d j h

variable {d : Nat → Closed} {E : Closed}

theorem closedUnder : ClosedUnder (On C E d n) :=
  fun {_ _} e a j b => (Beta.app e.symm .refl).trans (a j b)

theorem searchable (C E : Closed) (d : Nat → Closed) (n : Nat) :
    Histories.Search (On C E d n) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => Data.D.z,.fixed _,fun x =>
      ⟨fun _ => ⟨Data.D.z,rfl⟩,fun _ i h => (Nat.not_lt_zero i h).elim⟩⟩
  | succ n ih =>
    have t : Histories.Search (At C E d n) := by
      let a := Data.syntaxOf (E ·ₗ get n)
      let b := Data.syntaxOf (P C ·ₗ d n)
      exact ⟨fun w r => Histories.comparison.verify (Data.D.p (Data.D.p (Data.D.p w a) b) r),
        Histories.comparison.build.after (.pair
          (.pair (.pair (.left .input) (.fixed _)) (.fixed _)) (.right .input)),
        fun _ => Histories.comparison.correct _ _⟩
    have e : On C E d (n+1) = fun y => On C E d n y ∧ At C E d n y := by
      funext y
      exact propext ⟨fun h => ⟨fun i b => h i (by omega),h n (by omega)⟩,by
        rintro ⟨a,b⟩ j h
        by_cases k : j = n
        · exact k.symm ▸ b
        · exact a j (by omega)⟩
    rw [e]
    exact ZeroReturn.Interpolation.bothTest ih t

theorem through (W : Closed) (keep : ∀ a b, Fixed W (enc a b))
    (a : Hit C h (W ·ₗ x)) (b : Hit C h x) : Hit C (post h W) x :=
  ⟨a.1.transport (applyPost _ _ _),(applyPost _ _ _).trans
    ((Beta.app .refl (protect keep _ (C := C) ⟨x,.refl⟩)).trans b.2)⟩

theorem extend (r : Retracts C h) (p : Works E) (t : Closed) :
    ∃ Q, Retracts C Q ∧ ∀ x, InRange C (t ·ₗ x) → Beta (Q ·ₗ (E ·ₗ x)) (t ·ₗ x) := by
  obtain ⟨W,b,k⟩ := p t
  refine ⟨post h W,OneContext.Local.full.mp (fun x => through W b
    (OneContext.Local.full.mpr r _) (OneContext.Local.full.mpr r _)),?_⟩
  intro x e
  exact (applyPost _ _ _).trans ((Beta.app .refl (k x)).trans (r.2 _ e))

theorem prescribe (a : FiniteTests C) (p : Works E) (d : Nat → Closed) (n : Nat) :
    All C (On C E d n) := by
  intro l
  let s := fill ident n d
  obtain ⟨W,b,k⟩ := p (post (P C) (select s))
  obtain ⟨h,m⟩ := a (l ++ l.map (fun x => W ·ₗ x) ++ (List.range n).map d)
  refine ⟨post h W,?_,?_⟩
  · intro j r
    have u : Beta (W ·ₗ (E ·ₗ get j)) (P C ·ₗ d j) :=
      (k _).trans ((applyPost _ _ _).trans (.app .refl ((selectRun _ _).trans
        ((lookup j s).trans (reads _ _ r)))))
    exact (applyPost _ _ _).trans ((Beta.app .refl u).trans
      (m (d j) (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr r,rfl⟩))).2)
  intro x r
  exact through _ b (m _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨x,r,rfl⟩)))) (m _ (List.mem_append_left _ (List.mem_append_left _ r)))

end FrontierResearch.OrdinaryInterpolation.Prefix
