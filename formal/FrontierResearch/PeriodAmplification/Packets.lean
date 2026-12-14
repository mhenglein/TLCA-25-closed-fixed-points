import FrontierResearch.PeriodAmplification.Cell

/-! A cycle of n+1 packets carrying Fⁿ A down to A. The first packet
    alone carries a nonzero marker. Indices increase against the tail map. -/
namespace FrontierResearch.PeriodAmplification.Packets
open T Stages Recurrence LiteralReturn Cell
open Injective (box subBox boxCongr project fst snd fstBox sndBox it itAdd itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q F H A B : Closed} {c : Stages.Data} {i j k n : Nat}

def stack (F A z : T α) : Nat → T α
  | 0 => z
  | i+1 => box (box (it F i A) (box (BohmSeed.tag 0) (BohmSeed.tag 0))) (stack F A z i)

theorem stackSub {δ : Type} (σ : α → T δ) (f a z : T α) (i : Nat) :
    sub σ (stack f a z i) = stack (sub σ f) (sub σ a) (sub σ z) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stack,subBox,subBox,Injective.itSub,subBox,BohmSeed.tagSub,ih,stack]

def head (F A : Closed) (n : Nat) (z : Closed) : Closed :=
  lam (box (box (w (it F n A)) (box (BohmSeed.tag 1) (w z))) (stack (w F) (w A) (var none) n))

def stream (F A : Closed) (n : Nat) (z : Closed) (i : Nat) : Closed :=
  stack F A (Stages.Y ·ₗ head F A n z) i

def prev (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => i

def mark (z : Closed) : Nat → Closed
  | 0 => box (witness 1) z
  | _+1 => box (witness 0) (witness 0)

theorem nonzero (z : Closed) (i : Nat) : ¬Beta (mark z 0) (mark X (i+1)) :=
  fun e => Nat.one_ne_zero (witnessDistinct _ _ (project e).1)

theorem openStream (F A : Closed) (n : Nat) (z : Closed) (i : Nat) :
    Beta (stream F A n z i)
      (box (box (it F (prev n i) A) (mark z i)) (stream F A n z (prev n i))) := by
  cases i with
  | zero =>
    apply (fixedUnroll (head F A n z)).red.sound.trans
    apply Beta.trans .root
    simp only [subBox,w,stackSub,sub,cancel,BohmSeed.tagSub,plug]
    exact .refl
  | succ i => exact .refl

theorem tail (F A : Closed) (n : Nat) (z : Closed) (i : Nat) :
    Beta (snd (stream F A n z i)) (stream F A n z (prev n i)) :=
  (Beta.app (openStream _ _ _ _ _) .refl).trans (sndBox _ _)

theorem get (F A : Closed) (n : Nat) (z : Closed) (i : Nat) :
    Beta (data (stream F A n z i)) (it F (prev n i) A) :=
  (dataCongr (openStream _ _ _ _ _)).trans
    ((Beta.app (fstBox _ _) .refl).trans (fstBox _ _))

theorem distinguish (e : Beta (stream F A n X i) (stream F A n Y k)) :
    i = k ∧ Beta X Y := by
  induction i generalizing k with
  | zero =>
    have h := (project (project
      ((openStream _ _ _ _ _).symm.trans (e.trans (openStream _ _ _ _ _)))).1).2
    cases k with
    | zero => exact ⟨rfl,(project h).2⟩
    | succ k => exact (nonzero _ _ h).elim
  | succ i ih =>
    cases k with
    | zero =>
      have h := (project (project
        ((openStream _ _ _ _ _).symm.trans (e.trans (openStream _ _ _ _ _)))).1).2
      exact (nonzero _ _ h.symm).elim
    | succ k =>
      obtain ⟨l,r⟩ := ih (k := k) (project e).2
      exact ⟨congrArg Nat.succ l,r⟩

/-- The label is supplied by application. -/
def encode (c : Stages.Data) (H F A : Closed) (n : Nat) : Closed :=
  lam (w (build c H) ·ₗ (w (Stages.Y : Closed) ·ₗ lam
    (box (box (w (w (it F n A))) (box (BohmSeed.tag 1) (var (some none))))
      (stack (w (w F)) (w (w A)) (var none) n))))

theorem encodeAt (c : Stages.Data) (H F A : Closed) (n : Nat) (X : Closed) :
    Beta (encode c H F A n ·ₗ X) (state c H (stream F A n X 0)) := by
  apply Beta.trans .root
  simp only [sub,subBox,w,stackSub,BohmSeed.tagSub,BohmSeed.shift,cancel,up,plug]
  exact .refl

theorem inRange (n : Nat) (u : i ≤ n) : prev n i ≤ n := by
  cases i with
  | zero => exact Nat.le_refl n
  | succ i => exact Nat.le_of_succ_le u

theorem undo (u : i ≤ n) (v : j ≤ n) (e : prev n i = prev n j) : i = j := by
  cases i <;> cases j <;> simp only [prev] at e <;> omega

theorem valueStep (p : Beta (it F (n+1) A) A) (i : Nat) :
    Beta (F ·ₗ data (stream F A n X i)) (it F i A) := by
  apply (Beta.app .refl (get _ _ _ _ _)).trans
  cases i with
  | zero => exact p
  | succ i => exact .refl

theorem shifted (p : Beta (it F (n+1) A) A) (h : ¬Fixed F A) (u : i ≤ n) :
    ¬Fixed F (it F i A) := by
  intro f
  have e := Tail.fixedIter f (n+1-i)
  rw [← itAdd,Nat.add_sub_of_le (show i ≤ n+1 by omega)] at e
  exact h ((Spectrum.fixedCongr .refl (e.symm.trans p)).mp f)

end FrontierResearch.PeriodAmplification.Packets
