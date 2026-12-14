import FrontierResearch.SlotDepth.Single
import FrontierResearch.DuplicationGroups.Calls
import FrontierResearch.OpenProbe.Action

/-! One additional free variable suffices to test simultaneous erasure
of an arbitrary parameter family, by identification and lifting. -/
namespace FrontierResearch.SlotDepth.Erase
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open OpenProbe.Action (closedRen)
variable {B : Type} {f : A → B} {m p : T A}
variable {s t : A → T B}

def ClosedValue (m : T A) := ∃ W : Closed, Beta m (closedIn W)
def sample (c : T Bool) (X : Closed) : T Unit :=
  sub (fill (closedIn X) (var ())) c

def Preserves (X Y : Closed) :=
  ∀ c : T Bool, ClosedValue (sample c X) → ClosedValue (sample c Y)

theorem ClosedValue.rename (h : ClosedValue m) (f : A → B) : ClosedValue (ren f m) := by
  obtain ⟨_,v⟩ := h
  have e := weaken v f
  rw [closedRen] at e
  exact ⟨_,e⟩

theorem reflect (h : ClosedValue (ren f m)) : ClosedValue m := by
  obtain ⟨W,v⟩ := h
  obtain ⟨_,r,u⟩ := churchRosser.mp v
  obtain ⟨_,_,rfl⟩ := unrename W u
  obtain ⟨_,p,e⟩ := unrename m r
  rw [DuplicationGroups.Calls.reflectClosed e.symm] at p
  exact ⟨_,p.sound⟩

def Change (X Y : Closed) (s t : A → T B) :=
  ∀ i, (s i = closedIn X ∧ t i = closedIn Y) ∨ ∃ j, s i = var j ∧ t i = var j

theorem Change.bind (h : Change X Y s t) : Change X Y (up s) (up t) := by
  intro i
  cases i with
  | none => exact .inr ⟨none,rfl,rfl⟩
  | some i =>
    rcases h i with ⟨a,b⟩|⟨j,a,b⟩
    · left; rw [up,up,a,b,closedRen,closedRen]; exact ⟨rfl,rfl⟩
    right; exact ⟨some j,by rw [up,a]; rfl,by rw [up,b]; rfl⟩

def fold (z : T B) : T Unit := ren (fun _ => ()) z

theorem combine (h : Change X Y s t) (m : T A) :
    ∃ c, fold (sub s m) = sample c X ∧ fold (sub t m) = sample c Y := by
  have u (i : A) : ∃ b, fold (s i) = fill (closedIn X) (var ()) b ∧
      fold (t i) = fill (closedIn Y) (var ()) b := by
    unfold fold
    rcases h i with ⟨a,b⟩|⟨j,a,b⟩
    · exact ⟨false,by rw [a,closedRen]; rfl,by rw [b,closedRen]; rfl⟩
    exact ⟨true,by rw [a]; rfl,by rw [b]; rfl⟩
  let r i := Classical.choose (u i)
  refine ⟨ren r m,?_,?_⟩
  · rw [fold,sample,renSub,subRen]
    exact congrArg (fun f => sub f m) (funext fun j => (Classical.choose_spec (u j)).1)
  rw [fold,sample,renSub,subRen]
  exact congrArg (fun f => sub f m) (funext fun j => (Classical.choose_spec (u j)).2)

theorem extend (a : Preserves X Y) (h : Change X Y s t) (e : ClosedValue (sub s m)) :
    ClosedValue (sub t m) := by
  obtain ⟨c,l,r⟩ := combine h m
  have d : ClosedValue (fold (sub s m)) := e.rename _
  rw [l] at d
  have q := a c d
  rw [← r] at q
  exact reflect q

end FrontierResearch.SlotDepth.Erase
