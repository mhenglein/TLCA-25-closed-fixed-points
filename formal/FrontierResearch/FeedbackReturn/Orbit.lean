import FrontierResearch.PairedReturn.Labels

/-! The recursive call remembers its forward orbit, with no assumptions on J.
    The step itself carries the old call in the first component of the first slot. -/
namespace FrontierResearch.FeedbackReturn.Orbit
open T Factor Slots Projection SwapLabels Recurrence
local infixl:70 " ·ₗ " => T.app

open Injective (box subBox boxCongr)
variable {A B : Type} {J X Y Z : Closed}

def cell (j g x : T A) := box (g ·ₗ x) (j ·ₗ x)
def state (j g x : T A) := enc (cell j g x) (cell j g (L ·ₗ x))
def block (j g : T A) :=
  lam (ren some g ·ₗ state (ren some j) (ren some g) (var none))
def half (j : T A) := lam (block (ren some j) (var none ·ₗ var none))
def call (j : T A) := half j ·ₗ half j
def step (j x : T A) := state j (call j) x

def run (J : Closed) : Nat → Closed → Closed
  | 0, x => x
  | n+1, x => step J (run J n x)

theorem stateSub (s : A → T B) (j g x : T A) :
    sub s (state j g x) = state (sub s j) (sub s g) (sub s x) := by
  simp only [state,encSub,cell,subBox,sub]
  rfl

theorem blockSub (s : A → T B) (j g : T A) :
    sub s (block j g) = block (sub s j) (sub s g) := by
  simp only [block,sub,stateSub,BohmSeed.shift]; rfl

theorem first (J : Closed) : WeakHead.Head (call J) (block J (call J)) := by
  apply Stages.fire
  rw [blockSub,cancel]; rfl

theorem second (J X : Closed) :
    WeakHead.Head (block J (call J) ·ₗ X) (call J ·ₗ step J X) := by
  apply Stages.fire
  rw [sub,stateSub,cancel,cancel]; rfl

theorem advance (J X : Closed) : Red (call J ·ₗ X) (call J ·ₗ step J X) :=
  .step (WeakHead.Head.left (x := X) (first J)).par (.step (second J X).par .refl)

theorem advances (J X : Closed) (n : Nat) : Red (call J ·ₗ X) (call J ·ₗ run J n X) := by
  induction n with
  | zero => exact .refl
  | succ _ h => exact h.trans (advance _ _)

theorem stepCongr (J : Closed) (e : Beta X Y) : Beta (step J X) (step J Y) :=
  encCongr (boxCongr (.app .refl e) (.app .refl e))
    (boxCongr (.app .refl (.app .refl e)) (.app .refl (.app .refl e)))

theorem runCongr (J : Closed) (n : Nat) (e : Beta X Y) : Beta (run J n X) (run J n Y) := by
  induction n with
  | zero => exact e
  | succ _ h => exact stepCongr J h

theorem plus (J X : Closed) (n m : Nat) : run J (n+m) X = run J m (run J n X) := by
  induction m with
  | zero => rfl
  | succ _ h => rw [← Nat.add_assoc,run,h]; rfl

theorem tailEq (J X : Closed) (n : Nat) : run J n (step J X) = run J (n+1) X :=
  (plus J X 1 n).symm.trans (by rw [Nat.add_comm])

theorem traceLast {X : Closed} {i : Nat} {V : Closed}
    (h : Stages.Trace i (call J ·ₗ X) V) (e : WeakHead.Below V Z) :
    ∃ l r, Z = l ·ₗ r ∧ ∃ n, Red (run J n X) r := by
  rcases Stages.cut (.step (first J) .refl) h with ⟨_,rfl,_,_⟩ | ⟨j,lt,t⟩
  · cases e with | app _ r => exact ⟨_,_,rfl,0,r⟩
  · have u := second J X
    unfold block at u
    have eq := WeakHead.Head.det WeakHead.Head.root u
    rw [eq] at t
    obtain ⟨l,r,z,n,k⟩ := traceLast t e
    exact ⟨l,r,z,n+1,(tailEq J X n) ▸ k⟩
termination_by i

theorem last (r : Red (call J ·ₗ X) Z) : ∃ l s, Z = l ·ₗ s ∧ ∃ n, Red (run J n X) s := by
  obtain ⟨_,h,e⟩ := WeakHead.factor r
  obtain ⟨_,t⟩ := Stages.count h
  exact traceLast t e

def Comparable (J X Y : Closed) :=
  (∃ n, Beta (run J n X) Y) ∨ ∃ n, Beta (run J n Y) X

theorem descend {Z : Closed} (l : Red (call J ·ₗ X) Z) (r : Red (call J ·ₗ Y) Z) :
    Comparable J X Y := by
  obtain ⟨_,_,rfl,i,f⟩ := last l
  obtain ⟨_,_,t,j,g⟩ := last r
  obtain ⟨rfl,rfl⟩ := T.app.inj t
  cases i with
  | zero => exact .inr ⟨_,g.sound.trans f.sound.symm⟩
  | succ i =>
    cases j with
    | zero => exact .inl ⟨_,f.sound.trans g.sound.symm⟩
    | succ j =>
      obtain ⟨_,a,b,c⟩ := TwoClasses.Return.encSmaller f g
      obtain ⟨_,p,q,u⟩ := TwoClasses.Return.boxSmaller a b
      exact descend ((advances _ _ i).trans p) ((advances _ _ j).trans q)
termination_by nodes Z
decreasing_by subst_vars; rw [nodes]; omega

theorem kernel : Beta (call J ·ₗ X) (call J ·ₗ Y) ↔ Comparable J X Y := by
  constructor
  · intro h
    obtain ⟨_,l,r⟩ := churchRosser.mp h
    exact descend l r
  · rintro (⟨i,f⟩|⟨j,g⟩)
    · exact (advances J X i).sound.trans (.app .refl f)
    · exact ((advances J Y j).sound.trans (.app .refl g)).symm

def Start (X : Closed) := ∀ a b c d, ¬ Beta X (enc (box a b) (box c d))

theorem starts (x : Start X) (y : Start Y) :
    Beta (call J ·ₗ X) (call J ·ₗ Y) ↔ Beta X Y := by
  rw [kernel]
  constructor
  · rintro (⟨_|n,f⟩|⟨_|m,g⟩)
    · exact f
    · exact (y _ _ _ _ f.symm).elim
    · exact g.symm
    · exact (x _ _ _ _ g.symm).elim
  exact fun e => .inl ⟨0,e⟩

end FrontierResearch.FeedbackReturn.Orbit
