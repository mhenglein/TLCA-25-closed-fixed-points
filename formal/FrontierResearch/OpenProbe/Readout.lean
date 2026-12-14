import FrontierResearch.OpenProbe.Observer

/-! Specialize the right factor to I. One closed map gives F-fixed
    outputs. Abstracting its input is different from evaluating it. -/
namespace FrontierResearch.OpenProbe.Readout
open T Factor BohmSeed Bohm Cancel Action Boundary Observer
open Slots (instantiate)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F X Y M N H : Closed}

def choose (F : Closed) := probe F ident

theorem openFixed (F : Closed) (x : T A) :
    Beta (closedIn F ·ₗ (closedIn (choose F) ·ₗ x)) (closedIn (choose F) ·ₗ x) := by
  have t := openAt (probeFixed F ident) x 1
  exact (Beta.app .refl (.app .refl (Cut.identityStep x).symm)).trans t.symm

theorem all (F x : Closed) : Fixed F (choose F ·ₗ x) := by
  have d := openFixed F x
  rw [closedSelf,closedSelf] at d
  exact d

def tagged (F M : Closed) : Closed :=
  lam (closedIn (choose F) ·ₗ (var none ·ₗ closedIn M))

def readout (F H M : Closed) : Closed :=
  lam (closedIn H ·ₗ (closedIn (choose F) ·ₗ (var none ·ₗ closedIn M)))

theorem taggedAt (F M : Closed) (x : T A) :
    Beta (closedIn (tagged F M) ·ₗ x) (closedIn (choose F) ·ₗ (x ·ₗ closedIn M)) := by
  rw [closedIn,tagged]
  simp only [ren,closedRen,Option.map_none]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,plug]
  exact .refl

theorem readAt (F H M : Closed) (x : T A) :
    Beta (closedIn (readout F H M) ·ₗ x)
      (closedIn H ·ₗ (closedIn (choose F) ·ₗ (x ·ₗ closedIn M))) := by
  rw [closedIn,readout]
  simp only [ren,closedRen,Option.map_none]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,plug]
  exact .refl

theorem lifted (F M : Closed) : Fixed (action F ident) (tagged F M) := by
  apply (firstClosed F ident _).trans
  apply Beta.lam
  rw [body,someEmpty]
  have d := taggedAt F M (var (none : Option Empty))
  exact (Beta.app .refl ((Beta.app .refl (Cut.identityStep _)).trans d)).trans
    (openFixed F _)

/-- Reflection of β-equivalence as abstractions. The observer can be
    chosen after the map choose F. -/
theorem reflect (h : ¬ Eventually F H)
    (d : Beta (readout F H M) (readout F H N)) : Beta M N := by
  have e := (readAt F H M (var ())).symm.trans
    ((Beta.app (weaken d Empty.elim) .refl).trans (readAt F H N _))
  have m (W : Closed) : Mark () (closedIn W)
      (closedIn H ·ₗ (closedIn (choose F) ·ₗ (var () ·ₗ closedIn W)))
      (closedIn H ·ₗ (closedIn (choose F) ·ₗ var ())) :=
    .ap (fresh H Empty.elim (fun x => nomatch x))
      (.ap (fresh (choose F) Empty.elim (fun x => nomatch x)) (.hit .refl))
  apply Classical.byContradiction
  intro ne
  have u : ¬ Beta (closedIn M : T Unit) (closedIn N) := by
    intro g
    have v := instantiate g (fun _ => ident)
    rw [closedSub,closedSub,closedSelf,closedSelf] at v
    exact ne v
  have a := erased (m M) (m N) e u
  rw [sub,closedSub,sub,closedSub,sub] at a
  exact h (necessity ⟨H ·ₗ (choose F ·ₗ ident),a⟩ Cases.identity)

theorem faithful (h : ¬ Eventually F H) :
    Beta (readout F H M) (readout F H N) ↔ Beta M N :=
  ⟨reflect h, fun d => .lam (.app .refl (.app .refl (.app .refl (weaken d Empty.elim))))⟩

theorem tags (f : ¬ Erases F) :
    Beta (tagged F M) (tagged F N) ↔ Beta M N := by
  have u : ¬ Eventually F ident := by
    rintro ⟨k,W,h⟩
    exact f ⟨k,W,(Cut.identityStep _).symm.trans h⟩
  have c (X : Closed) : Beta (readout F ident X) (tagged F X) :=
    .lam (Cut.identityStep _)
  exact ⟨fun b => reflect u ((c M).trans (b.trans (c N).symm)),
    fun h => .lam (.app .refl (.app .refl (weaken h Empty.elim)))⟩

theorem finiteRange (fin : ¬ Infinite F) (a b : Closed) :
    Beta (choose F ·ₗ a) (choose F ·ₗ b) := by
  obtain ⟨z,h⟩ := Flexible.finite fin
  exact (h _ _ (all F z) (all F a)).symm.trans (h _ _ (all F z) (all F b))

theorem evaluated (fin : ¬ Infinite F) (H M N x y : Closed) :
    Beta (readout F H M ·ₗ x) (readout F H N ·ₗ y) := by
  have a := readAt F H M x
  have b := readAt F H N y
  simp only [closedSelf] at a b
  exact a.trans ((Beta.app .refl (finiteRange fin _ _)).trans b.symm)

end FrontierResearch.OpenProbe.Readout
