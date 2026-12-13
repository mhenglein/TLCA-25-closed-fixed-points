import FrontierResearch.Canonical
import FrontierResearch.FiniteIterates

/-! One fixed sequence of canonical choices, independent of the input
    function. Each carries a universal seed when the observation varies
    at every depth. We also test what happens to the C022 classifier. -/
namespace FrontierResearch.FixedDescent.CanonicalSeeds
open T Factor BohmSeed Bohm Recurrence Generator AllPoints Probes FiniteIterates
open Injective (it itCongr)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {F X Y H W Z M D : Closed} {i k : Nat}

def step : Closed := lam (lam (var none ·ₗ (var (some none) ·ₗ var none)))
def program : Closed := pad step U
def choice (i : Nat) := sol program i

theorem asFunction (Y : Closed) :
    Beta (step ·ₗ Y) (lam (Choices.fresh ·ₗ Choices.call Y)) := .root

theorem isFpc (i : Nat) : Choices.Fpc (choice i) := by
  have h : Fixed step (choice i) := unpadFixed (solFixed _ _)
  have u := weaken (h.symm.trans (asFunction _)) (some : Empty → Option Empty)
  refine (Beta.app u .refl).trans (Beta.root.trans ?_)
  change Beta (sub (plug Choices.fresh)
    (ren (Option.map some) (Choices.fresh ·ₗ Choices.call (choice i)))) _
  rw [subRen]
  have e : (fun x : Option Empty => plug Choices.fresh (Option.map some x)) = var := by
    funext x
    cases x with
    | none => rfl
    | some x => nomatch x
  rw [e,subId]
  exact .refl

theorem eval (F Y : Closed) :
    Beta (step ·ₗ Y ·ₗ F) (F ·ₗ (Y ·ₗ F)) := by
  apply (Beta.app (asFunction _) .refl).trans
  apply Beta.trans Beta.root
  rw [Choices.call,sub,sub,cancel]
  exact .refl

theorem iterate (F X : Closed) (n : Nat) :
    Beta (it program n (const X) ·ₗ F) (it F n X) := by
  have e : Beta program step := constApply _ _
  induction n with
  | zero => exact constApply _ _
  | succ n ih =>
    rw [it,it]
    exact (Beta.app (.app e .refl) .refl).trans ((eval _ _).trans (.app .refl ih))

/-- This is the seed of the generator program, independent of F. -/
def e := compile program

theorem required (h : varies F H) (b : Beta (H ·ₗ (choice i ·ₗ F)) W) :
    ¬ Avoids e i W := by
  intro miss
  have t : Track e i Empty.elim id (H ·ₗ (choice i ·ₗ F))
      (closedIn H ·ₗ (Tail.readSeed program i (var 0) ·ₗ closedIn F)) :=
    .ap (Track.plain _) (.ap (Tail.tracked _ _) (Track.plain _))
  obtain ⟨n,r⟩ := exactTransfer t b miss
  have same (X : Closed) : Beta (H ·ₗ it F (n+1) X) W := by
    have u := r _ (nestChain e i (pack (const X)) (Nat.le_refl n))
    rw [sub,sub,closedSub,closedSub,closedSelf,closedSelf,closedSelf,
      Tail.readSeedSub,sub,Nat.sub_zero] at u
    have v := (Beta.app (Tail.truncClosed program i n (const X)) (.refl (m := F))).trans
      (iterate F X (n+1))
    exact (Beta.app .refl v.symm).trans u
  obtain ⟨x,y,a⟩ := h (n+1)
  exact a ((same x).trans (same y).symm)

theorem fromSeed (i : Nat) (D : Closed) : Generates (seed e i : Closed) D :=
  throughTerm (seedGenerates step U i) (universalU D)

theorem allTerms (h : varies F H) (b : Beta (H ·ₗ (choice i ·ₗ F)) W) : Universal W := by
  intro D
  apply Classical.byContradiction
  intro miss
  apply required h b
  intro Z d
  exact ⟨Z,.refl,lacksFromMissing (fromSeed i D) (fun g => miss (generatesBack d g))⟩

/-- A concrete negative control. The constant function discards even
    the canonical generator, leaving a rigid point without a seed. -/
theorem constant (i : Nat) : Avoids e i ident ∧
    Beta (choice i ·ₗ const ident) ident := by
  have eq := (Canonical.called (isFpc i) (C := const ident) .refl).fixed
  refine ⟨?_,eq.symm.trans (constApply _ _)⟩
  intro Z d
  have rigid : Rigid ident := rigidLam (by intro _ r; cases r; rfl)
  cases rigid.eq d
  exact ⟨_,.refl,True.intro⟩

end FrontierResearch.FixedDescent.CanonicalSeeds
