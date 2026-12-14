import FrontierResearch.RowSeeds.Three
import FrontierResearch.Recurrence

/-! An open selector. A protected occurrence has two copies of the row
    parameter. They may reduce differently or be changed independently. -/
namespace FrontierResearch.RowSeeds.Call
open T Factor BohmSeed Bohm Spectrum Forests Three
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {X Y Z : Type} {A B Q U V W : Closed} {i j : Nat}
variable {m l r n p q : T X}

variable {e : Program}

def flipRow (Q : Closed) : Closed :=
  lam (lam (ren some (ren some Q) ·ₗ var none ·ₗ var (some none)))

def prog (Q : Closed) := compile (flipRow Q)

def send (e : Program) (i : Nat) (x d : T X) :=
  d ·ₗ tag i ·ₗ run ·ₗ dataTerm e ·ₗ x

def shell (z : T X) : T X := const (lam (var none ·ₗ ren some z))

def body (e : Program) (i : Nat) (x : T X) : T (Option X) :=
  shell (send e i (ren some x) (var none ·ₗ var none))

def arm (e : Program) (i : Nat) (x : T X) := lam (body e i x)
def both (e : Program) (i : Nat) (a b : T X) := arm e i a ·ₗ arm e i b
def pick (e : Program) (i : Nat) (x : T X) := send e i x (both e i x x)
def choose (e : Program) (i : Nat) : Closed := lam (pick e i (var none))

theorem shellSub (t : X → T Y) (m : T X) :
    sub t (shell m) = shell (sub t m) := by
  simp only [shell,const,sub,shift,up]

theorem sendSub (t : X → T Y) (u v : T X) :
    sub t (send e i u v) = send e i (sub t u) (sub t v) := by
  simp only [send,sub,tagSub,dataTerm,subFold,up,run]
  rfl

theorem armSub (t : X → T Y) (u : T X) : sub t (arm e i u) = arm e i (sub t u) := by
  simp only [arm,body,sub,shellSub,sendSub,shift,up]

theorem bothSub (t : X → T Y) (u v : T X) :
    sub t (both e i u v) = both e i (sub t u) (sub t v) := by
  rw [both,sub,armSub,armSub]; rfl

theorem chooseApply (e : Program) (i : Nat) (x : Closed) :
    Beta (choose e i ·ₗ x) (pick e i x) := by
  apply Beta.trans Beta.root
  rw [pick,sendSub,bothSub]
  exact .refl

theorem pickCongr (e : Program) (i : Nat) (a : Beta U V) :
    Beta (pick e i U) (pick e i V) :=
  (chooseApply e i U).symm.trans ((Beta.app .refl a).trans (chooseApply e i V))

theorem expose (x y : T X) : sub (plug (arm e i y)) (body e i x) =
    shell (send e i x (both e i y y)) := by
  rw [body,shellSub,sendSub,cancel]
  rfl

theorem unfoldBoth (e : Program) (i : Nat) (x y : T X) :
    Beta (both e i x y) (shell (send e i x (both e i y y))) :=
  Beta.root.trans (by rw [expose]; exact .refl)

theorem flipApply (Q x y : Closed) : Beta (flipRow Q ·ₗ y ·ₗ x) (Q ·ₗ x ·ₗ y) := by
  apply Beta.trans (.app Beta.root .refl)
  simp only [sub,shift,up,plug]
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact .refl

theorem sendShell (Q x y : Closed) (i : Nat) :
    Beta (send (prog Q) i x (shell y)) (Q ·ₗ x ·ₗ y) :=
  (Beta.app (readCongr _ (constApply (pack y) (tag i))) .refl).trans
    ((Beta.app (readPack (flipRow Q) y) .refl).trans (flipApply Q x y))

theorem sendLast (e : Program) (i : Nat) (x : T X) (h : Beta m n) :
    Beta (send e i x m) (send e i x n) := .app (.app (.app (.app h .refl) .refl) .refl) .refl

theorem shellBeta (h : Beta m n) : Beta (shell m) (shell n) :=
  constCongr (.lam (.app .refl (weaken h some)))

/-- The left copy chooses the row. The right copy chooses the recursive call. -/
theorem mixed (Q x y : Closed) (i : Nat) : Beta (both (prog Q) i x y)
    (shell (Q ·ₗ x ·ₗ pick (prog Q) i y)) :=
  (unfoldBoth _ _ _ _).trans (shellBeta
    ((sendLast _ _ _ (unfoldBoth _ _ y y)).trans (sendShell Q x (pick (prog Q) i y) i)))

theorem choice (Q x : Closed) (i : Nat) :
    Fixed (Q ·ₗ x) (pick (prog Q) i x) :=
  ((sendLast _ _ _ (unfoldBoth _ _ x x)).trans (sendShell Q x (pick (prog Q) i x) i)).symm

theorem anchor (r : Reverse Q A B) (h : ¬ AllCounts) (i : Nat) :
    Beta (pick (prog Q) i A) A ∧ Beta (pick (prog Q) i B) A := by
  have b := (r.2 _).mp (choice Q B i)
  refine ⟨?_,b⟩
  rcases (r.1.2 _).mp (choice Q A i) with a|a
  · exact a
  have u := otherWay r.1 r.2 ((chooseApply _ _ _).trans a) ((chooseApply _ _ _).trans b)
  exact (h (fun n => ⟨_,every u n⟩)).elim

theorem tagEq (h : arm e i m = arm e j n) : i = j := by
  simp only [arm,body,shell,const,send,ren,tagRen,T.lam.injEq,T.app.injEq,true_and,and_true] at h
  exact tagInj _ _ h.1

theorem stemNormal (e : Program) (i : Nat) (v : X) :
    normal (var v ·ₗ var v ·ₗ tag i ·ₗ run ·ₗ dataTerm e) = true := by
  have hd : normal (dataTerm e : T X) = true := foldNormal _ _ _ _ e
  simp only [normal,absHead,tagNormal,hd]
  rfl

abbrev Above (X : Type) := Option (Option (Option X))
def stem (e : Program) (i : Nat) : T (Above X) :=
  var (some (some none)) ·ₗ var (some (some none)) ·ₗ tag i ·ₗ run ·ₗ dataTerm e

theorem armShape (e : Program) (i : Nat) (x : Closed) :
    arm e i (closedIn x : T X) =
    lam (lam (lam (var none ·ₗ (stem e i ·ₗ closedIn x)))) := by
  simp only [arm,body,shell,const,send,ren,tagRen,renClosed,dataTerm,renFold,stem,run]
  rfl

theorem armStep {u : T X} (a : Par (arm e i (closedIn U)) u) :
    ∃ v, Par U v ∧ u = arm e i (closedIn v) := by
  rw [armShape] at a
  cases a with | lam a =>
   cases a with | lam a =>
    cases a with | lam a =>
     cases a with | app m k =>
      cases m
      cases k with | app l r =>
       obtain ⟨v,h,rfl⟩ := Recurrence.unrenameStep U r
       have f : normal (stem e i : T (Above X)) = true := stemNormal _ _ _
       rw [normalRigid f l]
       exact ⟨v,h,(armShape _ _ _).symm⟩

end FrontierResearch.RowSeeds.Call
