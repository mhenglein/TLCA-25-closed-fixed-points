import FrontierResearch.FiniteSections.Refine

/-! The closed arguments P and Q can be supplied without quotation.
The original decoder and a variable operator are two different instances. -/
namespace FrontierResearch.OpenFixedEquations.Engine
open T Factor BohmSeed Bohm Recurrence Probes
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

abbrev Key := Closed × Closed
variable {B : Type} {a b : T A} {p q r : Key}

def act (p : Key) (x : T A) := closedIn p.1 ·ₗ x ·ₗ closedIn p.2
def out (p : Key) (x : T A) := x ·ₗ closedIn p.1 ·ₗ closedIn p.2
def offers (p : Key) (x : T A) := openPack (out p x)
def halfOf (p : Key) (x : T A) :=
  lam (const (offers p (var none ·ₗ var none ·ₗ ren some x)))
def packet (p q : Key) (x : T A) := halfOf p x ·ₗ halfOf q x ·ₗ x
def solve (p : Key) (x : T A) := out p (packet p p x)
def Related (p q : Key) := Beta p.1 q.1 ∧ Beta p.2 q.2

theorem actSub (p : Key) (a : T A) (s : A → T B) :
    sub s (act p a) = act p (sub s a) := by simp only [act,sub,closedSub]

theorem outSub (p : Key) (a : T A) (s : A → T B) :
    sub s (out p a) = out p (sub s a) := by simp only [out,sub,closedSub]

theorem packSub (a : T A) (s : A → T B) :
    sub s (openPack a) = openPack (sub s a) := by rw [openPack,sub,sub,shift]; rfl

theorem offersSub (p : Key) (a : T A) (s : A → T B) :
    sub s (offers p a) = offers p (sub s a) := by rw [offers,packSub,outSub]; rfl

theorem halfSubst (p : Key) (a : T A) (s : A → T B) :
    sub s (halfOf p a) = halfOf p (sub s a) := by
  rw [halfOf,sub,const,sub,shift,offersSub,sub,shift]; rfl

theorem packSubst (p q : Key) (a : T A) (s : A → T B) :
    sub s (packet p q a) = packet p q (sub s a) := by
  simp only [packet,sub,halfSubst]

theorem solveSub (p : Key) (a : T A) (s : A → T B) :
    sub s (solve p a) = solve p (sub s a) := by
  rw [solve,outSub,packSubst]; rfl

theorem read (p : Key) (a : T A) : Beta (out p (openPack a)) (act p a) := by
  apply (Beta.app .root .refl).trans
  rw [sub,cancel]; exact .refl

theorem actCongr (v : Related p q) (h : Beta a b) : Beta (act p a) (act q b) :=
  .app (.app (weaken v.1 Empty.elim) h) (weaken v.2 Empty.elim)

theorem packEq (h : Beta a b) : Beta (openPack a) (openPack b) :=
  .lam (.app .refl (weaken h some))

theorem unroll (p q : Key) (x : T A) :
    Beta (packet p q x) (offers p (packet q q x)) := by
  apply Beta.trans (Beta.app .root .refl)
  rw [const,sub,shift,offersSub,sub,cancel]
  exact constApply _ _

theorem fixes (p : Key) (x : T A) : Beta (act p (solve p x)) (solve p x) :=
  ((Beta.app (.app (unroll p p x) .refl) .refl).trans (read p (solve p x))).symm

def direct (F : Closed) : Key := (lam (lam (var none ·ₗ var (some none))),F)
def compiled (F : Closed) : Key := (run,dataTerm (compile F))

def Implements (p : Key) (F : Closed) :=
  ∀ {D : Type} (x : T D), Beta (act p x) (closedIn F ·ₗ x)

theorem directWorks (F : Closed) : Implements (direct F) F := by
  intro D x
  apply Beta.trans (Beta.app .root .refl)
  apply Beta.trans .root
  change Beta (sub (plug (closedIn F)) (var none ·ₗ ren some x)) _
  rw [sub,cancel]; exact .refl

theorem compiledWorks (F : Closed) : Implements (compiled F) F := by
  intro D x
  exact (read _ _).symm.trans (DuplicationGroups.Context.readPackOpen F x)

theorem original (F : Closed) (x : T A) : solve (compiled F) x = FiniteSections.Tag.call F x := by
  simp only [solve,packet,halfOf,const,offers,openPack,out,compiled,
    FiniteSections.Tag.call,FiniteSections.Tag.wing,emit,closedIn,dataTerm,ren,renFold]
  rfl

theorem spread (p : Key) (z : A) :
    halfOf p (var z) = lam (lam (lam (var none ·ₗ (var (some (some none)) ·ₗ
      var (some (some none)) ·ₗ var (some (some (some z))) ·ₗ
      closedIn p.1 ·ₗ closedIn p.2)))) := by
  have d {L M : Type} (f : L → M) (X : Closed) : ren f (closedIn X) = closedIn X := by
    rw [renAsSub,closedSub]
  simp only [halfOf,const,offers,openPack,out,ren,d]
  rfl

end FrontierResearch.OpenFixedEquations.Engine
