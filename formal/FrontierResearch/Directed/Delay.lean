import FrontierResearch.Directed.Budget
import FrontierResearch.Generator

/-! A delayed solution for any closed F. Each extra binder consumes one
    application of I. Before those steps, the only possible contraction
    is on the spine. The final argument is a normal code for F. -/
namespace FrontierResearch.Directed.Delay
open T Factor Budget
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {i h : Nat} {m n p : Closed}

def chain (h : Nat) (t : T A) : T A :=
  match h with
  | 0 => t
  | k+1 => chain k (t ·ₗ I)

def suspend : Nat → Closed → Closed
  | 0, t => t
  | k+1, t => lam (ren some (suspend k t))

theorem subChain (h : Nat) (s : A → T B) (t : T A) :
    sub s (chain h t) = chain h (sub s t) := by
  induction h generalizing t with
  | zero => rfl
  | succ k ih => rw [chain,chain,ih]; rfl

theorem neutral (h : Nat) (t : T A) (a : normal t = true) (b : absHead t = false) :
    normal (chain h t) = true ∧ absHead (chain h t) = false := by
  induction h generalizing t with
  | zero => exact ⟨a,b⟩
  | succ k ih =>
    apply ih
    · rw [normal,b,a]; rfl
    · rfl

theorem suspendNormal (h : Nat) (a : normal m = true) : normal (suspend h m) = true := by
  induction h with
  | zero => exact a
  | succ k ih => rw [suspend,normal,BohmSeed.normalRen,ih]

def call (h : Nat) (v q : T A) := chain h v ·ₗ v ·ₗ q

def half (h : Nat) : Closed :=
  lam (lam (var none ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ call h (var (some none)) (var none)))

def code (F : Closed) : Closed := dataTerm (compile F)
def seed (h : Nat) := suspend h (half h)
def point (h : Nat) (F : Closed) := call h (seed h) (code F)

theorem codeNormal (F : Closed) : normal (code F) = true := foldNormal _ _ _ _ _

theorem halfNormal (h : Nat) : normal (half h) = true := by
  obtain ⟨a,b⟩ := neutral h (var (some (none : Option Empty))) rfl rfl
  simp only [half,call,normal,a,b]
  rfl

theorem seedNormal (h : Nat) : normal (seed h) = true := suspendNormal h (halfNormal h)

theorem restart (h : Nat) (F : Closed) :
    Red (half h ·ₗ seed h ·ₗ code F) (F ·ₗ point h F) := by
  apply Red.trans (Red.app Generator.fire .refl)
  simp only [call,sub,up,plug,subChain]
  apply Red.trans Generator.fire
  simp only [sub,plug,subChain,cancel]
  exact .app ((Generator.decodeRed _).trans (Generator.compileRed F)) .refl

theorem chainRed (h : Nat) (a : Red m n) : Red (chain h m) (chain h n) := by
  induction h generalizing m n with
  | zero => exact a
  | succ k ih => exact ih (.app a .refl)

theorem strip (h : Nat) (t : Closed) : Red (chain h (suspend h t)) t := by
  induction h with
  | zero => exact .refl
  | succ k ih =>
    rw [chain,suspend]
    apply Red.trans (chainRed k Generator.fire)
    rw [cancel]
    exact ih

theorem unfoldPoint (h : Nat) (F : Closed) : Red (point h F) (F ·ₗ point h F) :=
  .trans (.app (.app (strip h (half h)) .refl) .refl) (restart h F)

theorem fixed (h : Nat) (F : Closed) : Fixed F (point h F) := (unfoldPoint h F).sound.symm

/-- A stuttering round may stay at m. Every other round must go to n. -/
def Tick (m n : Closed) : Prop :=
  absHead m = false ∧ ∀ p, Par m p → p = m ∨ p = n

theorem Tick.arg (a : Tick m n) (b : normal p = true) : Tick (m ·ₗ p) (n ·ₗ p) := by
  refine ⟨rfl,?_⟩
  intro t d
  cases d with
  | app l r =>
    rw [normalRigid b r]
    rcases a.2 _ l with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  | root => cases a.1

theorem Tick.spine (a : Tick m n) (h : Nat) : Tick (chain h m) (chain h n) := by
  induction h generalizing m n with
  | zero => exact a
  | succ k ih => exact ih (a.arg (p := I) rfl)

theorem tick (a : normal m = true) : Tick (lam (ren some m) ·ₗ I) m := by
  have b : normal (ren some m) = true := (BohmSeed.normalRen some m).trans a
  refine ⟨rfl,?_⟩
  intro t d
  cases d with
  | app l r =>
    have h : normal (lam (ren some m)) = true := b
    left
    rw [normalRigid h l,normalRigid (m := I) rfl r]
  | root l r =>
    right
    rw [normalRigid b l,normalRigid (m := I) rfl r,cancel]

theorem Tick.spend {u : T (Option Empty)} (a : Tick m n)
    (d : Rounds i m (lam u)) : ∃ j, i = j+1 ∧ Rounds j n (lam u) := by
  induction i with
  | zero =>
    cases d
    cases a.1
  | succ k ih =>
    cases d with
    | more r s =>
      rcases a.2 _ r with rfl|rfl
      · obtain ⟨j,e,t⟩ := ih s
        exact ⟨k,rfl,pad t (by omega)⟩
      · exact ⟨k,rfl,s⟩

theorem cost {u : T (Option Empty)} (h : Nat) (a : normal m = true)
    (b : normal n = true) (c : normal p = true)
    (d : Rounds i (chain h (suspend h m) ·ₗ n ·ₗ p) (lam u)) :
    ∃ j, i = j+h ∧ Rounds j (m ·ₗ n ·ₗ p) (lam u) := by
  induction h generalizing i with
  | zero => exact ⟨i,rfl,d⟩
  | succ k ih =>
    rw [chain,suspend] at d
    have step := (((tick (suspendNormal k a)).spine k).arg b).arg c
    obtain ⟨j,e,t⟩ := step.spend d
    obtain ⟨l,g,q⟩ := ih t
    exact ⟨l,by omega,q⟩

theorem spent {u : T (Option Empty)} {F : Closed} (d : Rounds i (point h F) (lam u)) :
    ∃ j, i = j+h ∧ Rounds j (half h ·ₗ seed h ·ₗ code F) (lam u) :=
  cost h (halfNormal h) (seedNormal h) (codeNormal F) d

end FrontierResearch.Directed.Delay
