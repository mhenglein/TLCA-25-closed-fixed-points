import FrontierResearch.TwoCoordinate.Cells

/-! Each phase can choose its control from the complete cyclic tuple,
    including its own output. A finite dispatch reads the packet marker,
    never the syntax or equality of a state. -/
namespace FrontierResearch.TwoCoordinate.Control
open T Stages Recurrence
open Injective (box fst snd boxCongr fstBox sndBox project it itCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {U V X Y Z A B F P Q R H : Closed} {i j n : Nat} {c : Stages.Data}
open PeriodAmplification.Packets (stream mark prev openStream tail)
open Factor (K I)
variable {α δ : Type} {m : Nat}

def trail (n : Nat) (x : Nat → Closed) (i : Nat) : Nat → Closed
  | 0 => ident
  | m+1 => box (x (prev n i)) (trail n x (prev n i) m)

def controls (n : Nat) (t x : Nat → Closed) (i : Nat) := t i ·ₗ trail n x i (n+1)

def history (u s : T α) : Nat → T α
  | 0 => I
  | m+1 => box (u ·ₗ snd s) (history u (snd s) m)

def flag (s : T α) := fst (snd (fst s)) ·ₗ const K ·ₗ I
def choose (t : Nat → T α) (s : T α) : Nat → T α
  | 0 => t 0
  | m+1 => flag s ·ₗ choose (fun j => t (j+1)) (snd s) m ·ₗ t 0

def body (t : Nat → T α) (n : Nat) (u s : T α) :=
  choose t s n ·ₗ history u s (n+1)

def program (t : Nat → Closed) (n : Nat) :=
  lam (lam (body (fun i => w (w (t i))) n (var (some none)) (var none)))

theorem historySub (σ : α → T δ) (u s : T α) (m : Nat) :
    sub σ (history u s m) = history (sub σ u) (sub σ s) m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    simp only [history,subBox,sub,ih,snd,const,I]
    rfl

theorem chooseSub (σ : α → T δ) (t : Nat → T α) (s : T α) (m : Nat) :
    sub σ (choose t s m) = choose (fun i => sub σ (t i)) (sub σ s) m := by
  induction m generalizing t s with
  | zero => rfl
  | succ m ih =>
    rw [choose,sub,sub,ih,choose]
    simp only [flag,fst,snd,sub,I,K,const]
    rfl

theorem bodySub (σ : α → T δ) (t : Nat → T α) (u s : T α) :
    sub σ (body t n u s) = body (fun i => sub σ (t i)) n (sub σ u) (sub σ s) := by
  rw [body,sub,historySub,chooseSub]
  rfl

theorem applyProgram (t : Nat → Closed) (n : Nat) (u s : Closed) :
    Beta (program t n ·ₗ u ·ₗ s) (body t n u s) := by
  apply (Beta.app Beta.root .refl).trans
  rw [sub,bodySub]
  apply Beta.trans .root
  simp only [bodySub,w,BohmSeed.shift,cancel,sub,up,plug]
  exact .refl

theorem markAt (e : Beta Y (stream F A n X i)) :
    Beta (fst (snd (fst Y))) (fst (mark X i)) := by
  have u := e.trans (openStream _ _ _ _ _)
  exact .app ((Beta.app ((Beta.app u .refl).trans (fstBox _ _)) .refl).trans (sndBox _ _)) .refl

theorem blank (e : Beta Y (stream F A n X (i+1))) (P Q : Closed) :
    Beta (flag Y ·ₗ P ·ₗ Q) P := by
  have r : Beta (fst (snd (fst Y))) ident := (markAt e).trans (fstBox _ _)
  have d : Beta (flag Y) K := (Beta.app ((Beta.app r .refl).trans Beta.root) .refl).trans
    (constApply _ _)
  exact (Beta.app (Beta.app d .refl) .refl).trans
    ((Beta.app Beta.root .refl).trans (constApply _ _))

theorem marked (e : Beta Y (stream F A n X 0)) (P Q : Closed) :
    Beta (flag Y ·ₗ P ·ₗ Q) Q := by
  have r : Beta (fst (snd (fst Y))) (witness 1) := (markAt e).trans (fstBox _ _)
  have a : Beta (fst (snd (fst Y)) ·ₗ const K) K :=
    (Beta.app r .refl).trans (Beta.root.trans (constApply _ _))
  have d : Beta (flag Y ·ₗ P) ident :=
    (Beta.app (.app a .refl) .refl).trans ((Beta.app Beta.root .refl).trans (constApply _ _))
  exact (Beta.app d .refl).trans .root

theorem selects (t : Nat → Closed) (u : i ≤ m) (e : Beta Y (stream F A n X i)) :
    Beta (choose t Y m) (t i) := by
  induction m generalizing Y t i with
  | zero => cases Nat.eq_zero_of_le_zero u; exact .refl
  | succ m ih =>
    cases i with
    | zero => exact marked e _ _
    | succ i =>
      exact (blank e _ _).trans (ih (t := fun j => t (j+1)) (Nat.le_of_succ_le_succ u)
        ((Beta.app e .refl).trans (tail _ _ _ _ _)))

theorem collects (U : Closed) (e : Beta Y (stream F A n X i)) (m : Nat) :
    Beta (history U Y m) (trail n (fun j => U ·ₗ stream F A n X j) i m) := by
  induction m generalizing Y i with
  | zero => exact .refl
  | succ m ih =>
    have a := (Beta.app e .refl).trans (tail _ _ _ _ _)
    exact boxCongr (.app .refl a) (ih a)

theorem call (t : Nat → Closed) (u : i ≤ n) (U : Closed) :
    Beta (program t n ·ₗ U ·ₗ stream F A n X i)
      (controls n t (fun j => U ·ₗ stream F A n X j) i) :=
  (applyProgram _ _ _ _).trans (.app (selects t u .refl) (collects U .refl _))

end FrontierResearch.TwoCoordinate.Control
