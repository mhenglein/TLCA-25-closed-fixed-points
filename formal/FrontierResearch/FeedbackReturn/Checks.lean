import FrontierResearch.FeedbackReturn.General

/-! Two actual closed maps, proper cycles, and tests with arbitrary repairs. -/
namespace FrontierResearch.FeedbackReturn.Checks
open T Factor Slots Projection SwapLabels Orbit Range Delay Count Copy Descent General
local infixl:70 " ·ₗ " => T.app

open Injective (it itCongr box project subBox)
variable {J C H X : Closed} {seq : Nat → Closed} {b : Bool}

def U (J : Closed) : Closed := lam (cell (ren some J) (ren some (call J)) (var none))
def V (J : Closed) : Closed := lam (cell (ren some J) (ren some (call J)) (L ·ₗ var none))

theorem maps (J X : Closed) :
    Beta (enc (U J ·ₗ X) (V J ·ₗ X)) (op J ·ₗ X) := by
  refine Beta.trans (encCongr Beta.root Beta.root) ?_
  simp only [cell,subBox,sub,cancel]
  exact (applyOp _ _).symm

theorem both (h : Clock J seq) (C a b : Closed) :
    let y := out (copy J C) a b
    Beta (U J ·ₗ y) (label (copy J C) a b) ∧ Beta (V J ·ₗ y) (label (copy J C) b a) :=
  recover ((maps _ _).trans (dataStep h (onRange _ _ _)).1)

theorem good (J C X : Closed) :
    (∃ a b, Beta (U J ·ₗ X) (label C a b) ∧ Beta (V J ·ₗ X) (label C b a)) ↔
    InRange C (op J ·ₗ X) := by
  rw [rangeIff]
  constructor
  · rintro ⟨a,b,f,g⟩
    exact ⟨a,b,(maps _ _).symm.trans (encCongr f g)⟩
  · rintro ⟨a,b,e⟩
    exact ⟨a,b,recover ((maps _ _).trans e)⟩

def pair (J : Closed) (i k : Nat) := finish J (enc (witness i) (witness k))

theorem inject (J : Closed) {i j k l : Nat} (h : Beta (pair J i k) (pair J j l)) :
    i = j ∧ k = l := by
  have d := (project (recover h).1).1
  have p := recover ((starts (startTag i _) (startTag j _)).mp d)
  exact ⟨witnessDistinct _ _ p.1,witnessDistinct _ _ p.2⟩

theorem exchange (h : Clock J seq) (i k : Nat) :
    Beta (after (op J) ·ₗ pair J i k) (pair J k i) := by
  have s : Slot (enc (witness i) (witness k)) := ⟨_,_,.refl⟩
  have w : Wide J (pair J i k) := ⟨_,s,.refl⟩
  exact (afterApply _ _).trans ((Beta.app .refl ((fixed h).mpr w)).trans
    ((commFinish s J).symm.trans (finishCongr J (swap _ _))))

theorem proper (h : Clock J seq) {i k : Nat} (l : i ≠ k) :
    ¬ Fixed (after (op J)) (pair J i k) ∧
      Beta (after (op J) ·ₗ (after (op J) ·ₗ pair J i k)) (pair J i k) :=
  ⟨fun f => l (inject J (f.symm.trans (exchange h _ _))).1,
    (Beta.app .refl (exchange h _ _)).trans (exchange h _ _)⟩

theorem noEventual (z : Zeros C) (m : Barrier C) (J : Closed)
    (a : Acts (copy J C) H b) (k : Nat) :
    ¬ InRange (copy J C) (it H k PairedReturn.Obstruction.test) := by
  intro p
  have u := advanceRange a p (show k ≤ 2*k by omega)
  have f (x y : Closed) : Fixed (power H (2*k)) (out (copy J C) x y) :=
    (powerApply _ _ _).trans (a.even (onRange _ _ _) k)
  exact noHit z m J _ f (u.transport (powerApply _ _ _))

/-- A finite word in arbitrary maps with either permitted action
    still has one of those two actions. -/
def word : List Closed → Closed
  | [] => ident
  | f::fs => lam (ren some f ·ₗ (ren some (word fs) ·ₗ var none))

theorem cons (F X : Closed) (fs : List Closed) :
    Beta (word (F::fs) ·ₗ X) (F ·ₗ (word fs ·ₗ X)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]; exact .refl

def Allowed (C : Closed) (fs : List Closed) := ∀ F ∈ fs, ∃ b, Acts C F b

theorem action {fs : List Closed} (u : Allowed C fs) : ∃ b, Acts C (word fs) b := by
  induction fs with
  | nil => exact ⟨false,fun X _ => identFixed X⟩
  | cons f fs ih =>
    obtain ⟨a,t⟩ := u f (by simp)
    obtain ⟨b,v⟩ := ih (fun g m => u g (by simp [m]))
    refine ⟨xor a b,fun X w => ?_⟩
    have q := (cons f X fs).trans (t _ (v.stays w))
    have p := v X w
    cases a <;> cases b
    · exact q.trans p
    · exact q.trans p
    · exact q.trans (.app .refl p)
    · exact q.trans ((Beta.app .refl p).trans (involution w).2)

theorem noWord (z : Zeros C) (m : Barrier C) (J : Closed)
    {fs : List Closed} (u : Allowed (copy J C) fs) :
    ¬ InRange (copy J C) (word fs ·ₗ PairedReturn.Obstruction.test) := by
  obtain ⟨_,a⟩ := action u
  exact noEventual z m J a 1

end FrontierResearch.FeedbackReturn.Checks
