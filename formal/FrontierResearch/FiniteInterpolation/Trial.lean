import FrontierResearch.TwoZeros
import FrontierResearch.RepresentedActions.Barrier

/-! Finite tests can require the proposed map to fix the reversals of its answers.
    It suffices to use one extra raw input for each such request. -/
namespace FrontierResearch.FiniteInterpolation.Trial
open T Factor Slots SwapLabels Projection Histories
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

def All (C : Closed) (A : Closed → Prop) := ∀ l : List Closed,
  ∃ h, A h ∧ ∀ w ∈ l, Hit C h w

/-- In addition to the local test, the returned datum's reversal is fixed.
    In particular a fixed point for reversal after h must itself be fixed by h. -/
def Good (C h w : Closed) := Hit C h w ∧ Fixed h (L ·ₗ (h ·ₗ w))

theorem transport (e : Beta h g) (d : Beta x y) (b : Good C h x) :
    Good C g y :=
  ⟨stable d (TwoZeros.transport e b.1),
   (Beta.app e.symm (.app .refl (.app e.symm d.symm))).trans
     (b.2.trans (.app .refl (.app e d)))⟩

theorem image (C : Closed) : Histories.Search (InRange C) := by
  have e : InRange C = (fun w => ∃ y : Closed, Beta (ident ·ₗ w) (P C ·ₗ y)) := by
    funext w
    exact propext ⟨fun r => r.transport (identFixed w),
      fun r => InRange.transport r (identFixed w).symm⟩
  rw [e]
  exact ZeroReturn.Search.image ident (P C)

variable {u v : TestPair.Expr}

theorem hit (C : Closed) (a : Code u) (b : Code v) :
    Find fun x y => Hit C (u x y) (v x y) := by
  have r := TestPair.app (lit (P C)) b
  exact both (TestPair.run (image C) (TestPair.app a b)) (TestPair.eq (TestPair.app a r) r)

theorem good (C : Closed) (a : Code u) (b : Code v) :
    Find fun x y => Good C (u x y) (v x y) :=
  by
    have p := TestPair.app (lit L) (TestPair.app a b)
    exact both (hit C a b) (TestPair.eq (TestPair.app a p) p)

theorem coincide {B : TestPair.Check} (s : Find B)
    (c : ∀ x y z, Beta y z → B x y → B x z) (a : ∀ x, ∃ y, B x y) :
    ∃ x y, Beta x y ∧ B x y := by
  apply Classical.byContradiction
  intro n
  obtain ⟨x,m⟩ := TestPair.avoid s (fun x y e v => n ⟨x,y,e,v⟩) c
  obtain ⟨y,d⟩ := a x
  exact m y d

def Ask (C : Closed) (A : Closed → Prop) (w : Closed) (l : List Closed) (x y : Closed) :=
  A (fst y) ∧ (∀ t ∈ l, Hit C (fst y) t) ∧ Hit C (fst y) w ∧
    Hit C (fst y) (snd x) ∧ Beta (L ·ₗ (fst y ·ₗ w)) (P C ·ₗ snd y)

theorem ask (s : Histories.Search A) (C w : Closed) (l : List Closed) :
    Find (Ask C A w l) := by
  have h : Code fun _ y => fst y := TestPair.app second (lit _)
  have i : Code fun x _ => snd x := TestPair.app first (lit _)
  have j : Code fun _ y => snd y := TestPair.app second (lit _)
  exact both (TestPair.run s h) (both
    (each l (C := fun t _ y => Hit C (fst y) t) (fun t => hit C h (lit t)))
    (both (hit C h (lit w)) (both (hit C h i)
      (TestPair.eq (TestPair.app (lit L) (TestPair.app h (lit w))) (TestPair.app (lit _) j)))))

theorem askStable (c : ClosedUnder A) (C w : Closed) (l : List Closed)
    (x y z : Closed) (e : Beta y z) (a : Ask C A w l x y) : Ask C A w l x z := by
  have f : Beta (fst y) (fst z) := .app e .refl
  rcases a with ⟨d,m,b,k,r⟩
  exact ⟨c f d,fun t i => TwoZeros.transport f (m t i),TwoZeros.transport f b,
    TwoZeros.transport f k,(Beta.app .refl (.app f.symm .refl)).trans (r.trans (.app .refl (.app e .refl)))⟩

/-- Use a pair of a map and a raw name for the reversed answer. The second
    projection of the waiting pair is an extra argument to the local test. -/
theorem strengthen (s : Histories.Search A) (c : ClosedUnder A)
    (a : All C A) (w : Closed) : All C (fun h => A h ∧ Good C h w) := by
  intro l
  have ok (x : Closed) : ∃ y, Ask C A w l x y := by
    obtain ⟨h,d,m⟩ := a (w :: snd x :: l)
    have b := m w (by simp)
    obtain ⟨z,r⟩ := (involution b.1).1
    have e := (fstBox h z).symm
    exact ⟨box h z,c e d,fun t i => TwoZeros.transport e (m t (by simp [i])),
      TwoZeros.transport e b,TwoZeros.transport e (m _ (by simp)),
      (Beta.app .refl (.app e.symm .refl)).trans (r.trans (.app .refl (sndBox h z).symm))⟩
  obtain ⟨x,y,e,d,m,b,k,r⟩ := coincide (ask s C w l) (askStable c C w l) ok
  have f : Beta (L ·ₗ (fst y ·ₗ w)) (P C ·ₗ snd x) := r.trans (.app .refl (.app e.symm .refl))
  exact ⟨fst y,⟨d,b,(Beta.app .refl f).trans (k.2.trans f.symm)⟩,m⟩

theorem many (s : Histories.Search A) (c : ClosedUnder A) (a : All C A)
    (l : List Closed) : ∃ h, A h ∧ ∀ w ∈ l, Good C h w := by
  induction l generalizing A with
  | nil =>
    obtain ⟨h,b,_⟩ := a []
    exact ⟨h,b,by simp⟩
  | cons w l ih =>
    have p : Histories.Search (fun h => Good C h w) := by
      obtain ⟨f,k,u⟩ := good C first (lit w)
      refine ⟨fun x d => f (Data.D.p x (Data.syntaxOf w)) d,
        k.two (.pair (.left .input) (.fixed _)) (.right .input),fun x => u x w⟩
    obtain ⟨h,⟨b,g⟩,m⟩ := ih (ZeroReturn.Interpolation.bothTest s p)
      (fun {_ _} e v => ⟨c e v.1,transport e .refl v.2⟩) (strengthen s c a w)
    exact ⟨h,b,List.forall_mem_cons.mpr ⟨g,m⟩⟩

def FiniteTests (C : Closed) :=
  ∀ l : List Closed, ∃ h, ∀ w ∈ l, Hit C h w

/-- A single program meets all the requests obtained by applying the
    listed programs to that very program. -/
theorem self (s : Histories.Search A) (c : ClosedUnder A)
    (a : All C A) (l : List Closed) :
    ∃ h, A h ∧ ∀ t ∈ l, Good C h (t ·ₗ h) := by
  let B := fun (x y : Closed) => A y ∧ ∀ t ∈ l, Good C y (t ·ₗ x)
  have k : Find B :=
    both (TestPair.run s second) (each l (C := fun t x y => Good C y (t ·ₗ x))
      (fun t => good C second (TestPair.app (lit _) first)))
  have d (x y z : Closed) (e : Beta y z) (b : B x y) : B x z :=
    ⟨c e b.1,fun t i => transport e .refl (b.2 t i)⟩
  have ok (x : Closed) : ∃ y, B x y := by
    obtain ⟨h,b,m⟩ := many s c a (l.map (fun t => t ·ₗ x))
    exact ⟨h,b,fun t i => m _ (List.mem_map.mpr ⟨t,i,rfl⟩)⟩
  obtain ⟨x,y,e,b,m⟩ := coincide k d ok
  exact ⟨y,b,fun t i => transport .refl (.app .refl e) (m t i)⟩

theorem simultaneous (a : FiniteTests C) (l : List Closed) :
    ∃ h, ∀ t ∈ l, Good C h (t ·ₗ h) := by
  have s : Histories.Search (fun _ => True) := by
    refine ⟨fun _ _ => Data.D.z,.fixed _,fun x => ?_⟩
    exact ⟨fun _ => ⟨Data.D.z,rfl⟩,fun _ => trivial⟩
  have k : All C (fun _ => True) := by
    intro m
    obtain ⟨h,u⟩ := a m
    exact ⟨h,trivial,u⟩
  obtain ⟨h,_,t⟩ := self s (fun _ _ => trivial) k l
  exact ⟨h,t⟩

end FrontierResearch.FiniteInterpolation.Trial
