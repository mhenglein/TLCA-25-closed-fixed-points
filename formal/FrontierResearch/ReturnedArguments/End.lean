import FrontierResearch.ReturnedArguments.Read
import FrontierResearch.ReturnedArguments.Cycle

/-! Reading the terminal leaf on the rightmost branch. It need not be at a
fixed depth, and the applications on that branch may be contracted. -/
namespace FrontierResearch.ReturnedArguments.End
open T Recurrence Last Read
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

local infixl:70 " ·ₗ " => T.app
variable {F m x y R : Closed} {a : Head.Body} {i j : Nat}

def endAt : Closed → Closed
  | _ ·ₗ v => endAt v
  | t => t

def Keeps (a : Head.Body) (i : Nat) :=
  ∀ R, Red (output a (state a i)) R →
    ∃ S, Red (state a i) S ∧ nodes S < nodes R ∧ endAt S = endAt R

theorem follows (h : Keeps a i) : Follows (fun R => endAt R = witness i) a i := by
  refine ⟨?_,?_⟩
  · intro x; simp [endAt,witness]
  intro R r
  obtain ⟨S,g,k,e⟩ := h R r
  exact .inr ⟨S,g,k,fun f => e.symm.trans f⟩

theorem separate (h : Keeps a i) (k : Keeps a j) (e : Beta (state a i) (state a j)) :
    i = j := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  have u := Read.read (follows h) l
  have v := Read.read (follows k) r
  have eq := u.symm.trans v
  exact witnessDistinct _ _ (by rw [eq]; exact .refl)

theorem infinite (h : Acts F a) (k : ∀ i, Keeps a i) : Infinite F :=
  ⟨state a,fun _ => fixed h _,fun i j => separate (k i) (k j)⟩

def Carries (m x : Closed) :=
  ∀ R, Red m R → ∃ S, Red x S ∧ nodes S < nodes R ∧ endAt S = endAt R

theorem moves (h : Returns m) (x : Closed) : Carries (m ·ₗ x) x := by
  intro R r
  obtain ⟨_,_,rfl,_,d⟩ := Last.red h r
  exact ⟨_,d,by rw [nodes]; omega,by rw [endAt]⟩

theorem chain (h : Carries m x) (k : Carries x y) : Carries m y := by
  intro R r
  obtain ⟨_,d,w,e⟩ := h R r
  obtain ⟨_,t,p,q⟩ := k _ d
  exact ⟨_,t,Nat.lt_trans p w,q.trans e⟩

theorem onFixed (h : Acts F a) (c : ∀ x, Fixed F x → Carries (output a x) x) :
    Infinite F :=
  infinite h (fun _ => c _ (fixed h _))

def use (F : Closed) : Head.Body := ren some F ·ₗ var none

theorem plain (F x : Closed) : output (use F) x = F ·ₗ x := by
  rw [use,output,sub,cancel]
  rfl

theorem left (h : Returns m) (e : ∀ x, Beta (F ·ₗ x) (m ·ₗ x)) : Infinite F := by
  apply onFixed (a := use m)
  · intro x
    rw [plain]
    exact e x
  intro x _
  rw [plain]
  exact moves h x

theorem cyclic : Infinite Cycle.loop :=
  left Cycle.returns fun _ => .refl


end FrontierResearch.ReturnedArguments.End
