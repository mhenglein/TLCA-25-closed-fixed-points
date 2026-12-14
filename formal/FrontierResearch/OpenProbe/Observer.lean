import FrontierResearch.OpenProbe.Cases

/-! One fixed function detects erasure by every closed observer. -/
namespace FrontierResearch.OpenProbe.Observer
open T Factor BohmSeed Bohm Cancel Action Boundary
open Injective (it itSub)
open Slots (instantiate)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F R H D X Y : Closed}

def Eventually (F H : Closed) :=
  ∃ n W, Beta (closedIn H ·ₗ it (closedIn F) n (var ())) (closedIn W)

def Lost (D H : Closed) :=
  ∃ W, Beta (closedIn H ·ₗ (closedIn D ·ₗ var ())) (closedIn W)

def probe (F R : Closed) := Probes.sol (action F R) 0

theorem probeFixed (F R : Closed) : Fixed (action F R) (probe F R) := Probes.solFixed _ _

theorem eraseAfter (F H : Closed) (n : Nat) {u v : T Unit} (d : ¬ Beta u v)
    (b : Beta (closedIn H ·ₗ it (closedIn F) n (var () ·ₗ u))
              (closedIn H ·ₗ it (closedIn F) n (var () ·ₗ v))) :
    Eventually F H := by
  have m (x : T Unit) : Mark () x (closedIn H) (closedIn H) :=
    fresh H Empty.elim (fun i => nomatch i)
  have p := erased ((m u).ap (markedPower F n u)) ((m v).ap (markedPower F n v)) b d
  rw [sub,itSub,closedSub,closedSub,sub] at p
  refine ⟨n,H ·ₗ it F n ident,?_⟩
  change Beta _ (closedIn H ·ₗ closedIn (it F n ident))
  rw [liftIt]
  exact p

theorem necessity (h : Lost (probe F R) H) (r : ¬ Erases R) : Eventually F H := by
  obtain ⟨W,b⟩ := h
  obtain ⟨n,k⟩ := Cut.observed (F := action F R) (i := 0) b
  have d := k (var ()) (var ()) (closedIn ident)
  rw [sub,sub] at d
  have u := (Beta.app .refl (power F R (var ()) (var ()) (n+1))).symm.trans
    (d.trans (.app .refl (power F R _ _ _)))
  apply eraseAfter F H (n+1) _ u
  intro e
  apply r
  refine ⟨n+1,it R (n+1) ident,?_⟩
  rw [liftIt]
  exact e

theorem constLift (X : Closed) : (closedIn (const X) : T A) = const (closedIn X) := by
  simp only [const,closedIn,ren,renRen]
  have g : (fun x : Empty => Option.map (Empty.elim : Empty → A) (some x)) =
      (fun x : Empty => some (Empty.elim x)) := by funext x; cases x
  rw [g]

theorem sufficient (p : Fixed (action F R) D)
    (h : Erases R ∨ Eventually F H) : Lost D H := by
  rcases h with h|⟨n,W,b⟩
  · obtain ⟨W,b⟩ := right h p
    have e := weaken b (Empty.elim : Empty → Unit)
    change Beta (closedIn D) (closedIn (const W)) at e
    rw [constLift] at e
    exact ⟨H ·ₗ W,.app .refl ((Beta.app e .refl).trans (constApply _ _))⟩
  · have d := instantiate b (fun _ => closedIn D ·ₗ it (closedIn R) n (var ()))
    rw [sub,closedSub,itSub,closedSub,sub,closedSub] at d
    exact ⟨W,(Beta.app .refl (openAt p (var ()) n)).trans d⟩

theorem criterion (F R H : Closed) :
    Lost (probe F R) H ↔ Erases R ∨ Eventually F H := by
  refine ⟨fun h => ?_,sufficient (probeFixed _ _)⟩
  by_cases r : Erases R
  · exact .inl r
  · exact .inr (necessity h r)

theorem varies (p : Fixed F X) (q : Fixed F Y)
    (d : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) : ¬ Eventually F H := by
  rintro ⟨n,W,b⟩
  have same (U : Closed) (u : Fixed F U) : Beta (H ·ₗ U) W := by
    have h := instantiate b (fun _ => U)
    rw [sub,closedSub,itSub,closedSub,sub,closedSub,closedSelf,closedSelf,closedSelf] at h
    exact (Beta.app .refl (Tail.fixedIter u n).symm).trans h
  exact d ((same X p).trans (same Y q).symm)

end FrontierResearch.OpenProbe.Observer
