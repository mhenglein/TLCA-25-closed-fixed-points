import FrontierResearch.DeedBox.Basic
import FrontierResearch.Tail

namespace FrontierResearch.DeedBox
open T Factor BohmSeed Bohm Recurrence Tail
local infixl:70 " •ₗ " => T.app

/-- Even one decoded reset would force reset on every fixed point. -/
theorem transfer {f x : Closed} (i : Nat) (r : Reset (Probes.sol f i))
    (hx : Fixed f x) : Reset x := by
  have a : Avoids (compile f) i ident := by
    intro y b
    rw [Rigid.eq (normalRigid (m := ident) rfl) b]
    exact ⟨_,.refl,trivial⟩
  have t := (tracked f i).ap (Track.plain E)
  obtain ⟨k,w⟩ := exactTransfer t r a
  have b := w _ (nestChain _ _ (Probes.openPack x) (Nat.le_refl k))
  rw [sub,readSeedSub,sub,Nat.sub_zero,closedSelf] at b
  exact (Beta.app ((truncClosed f i k x).trans (fixedIter hx _)).symm .refl).trans b

theorem decodedMisses {f h : Closed} (e : Beta f (wrap h)) (i : Nat) :
    ¬ Reset (Probes.sol f i) := by
  intro r
  exact misses h 0 (transfer i r ((Beta.app e .refl).trans (Head.taggedFixed _ _)))

def outsider (i : Nat) : Closed :=
  lam (lam (lam (lam (var (some (some (some none))) •ₗ tag i •ₗ var none))))

def third : Closed := lam (lam (lam (var none)))

theorem outsideRun (i : Nat) : Beta (outsider i •ₗ E) third := by
  apply Beta.trans Beta.root
  apply Beta.lam
  apply Beta.lam
  apply Beta.lam
  exact .trans (.app .root .refl) .root

theorem outsideFixed (h : Closed) (i : Nat) : Fixed (wrap h) (outsider i) := by
  apply Beta.trans Beta.root
  simp only [body,sub,cancel]
  apply Beta.trans (Beta.app (Beta.app (Beta.app (outsideRun i) .refl) .refl) .refl)
  exact .trans (.app (.app .root .refl) .refl) (.trans (.app .root .refl) .root)

theorem outsideMisses (i : Nat) : ¬ Reset (outsider i) := by
  intro r
  cases rigidBeta (normalRigid (m := third) rfl) (normalRigid (m := ident) rfl)
    ((outsideRun i).symm.trans r)

theorem outsideNormal (i : Nat) : normal (outsider i) = true := by
  simp [outsider,normal,absHead,tagNormal]

theorem outsideDistinct (i j : Nat) (e : Beta (outsider i) (outsider j)) : i = j := by
  have q := rigidBeta (normalRigid (outsideNormal i)) (normalRigid (outsideNormal j)) e
  exact tagInj i j (app.inj (app.inj (lam.inj (lam.inj (lam.inj (lam.inj q))))).1).2

end FrontierResearch.DeedBox
