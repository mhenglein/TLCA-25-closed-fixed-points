import FrontierResearch.FiniteIterates
import FrontierResearch.Contexts

/-! A padded collision forces agreement of finite views after any closed observer. -/
namespace FrontierResearch.ObservedCut
open T Factor BohmView BohmSeed Bohm Contexts Generator AllPoints
open FiniteIterates (candidate fixedCandidate)
local infixl:70 " ·ₗ " => T.app
variable {e : Program} {i j : Nat} {t : T Bool} {v : View Empty}
variable {F H X Y : Closed}

/-- Apply the two finite cuts to the *observed* open term.
    The same view survives with both seed tails left as variables. -/
theorem cutView (h : Recovers e i j t) (hx : Fixed (later e) X)
    (a : Reads (H ·ₗ read e X) v) :
    ∃ N, Observes Empty.elim (cut e i j N (observe e H t)) v := by
  have r : Reads (sub (fill (const X) (seed e j)) (observe e H t)) v := by
    rw [observeSub]
    exact Observes.beta a (Beta.app .refl (readCongr e (h X hx).1)).symm
  have l : Reads (sub (fill (seed e i) (const X)) (observe e H t)) v := by
    rw [observeSub]
    exact Observes.beta a (Beta.app .refl (readCongr e (h X hx).2)).symm
  obtain ⟨k,p⟩ := cutRight r
  obtain ⟨l,q⟩ := cutLeft l
  let c := observe e H t
  let N := max k l
  have left : Mask false (cut e i j N c)
      (sub (fill (closedIn X) (var true)) (cut e i j N c)) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have right : Mask true (cut e i j N c)
      (sub (fill (var false) (closedIn X)) (cut e i j N c)) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  refine ⟨N,twoAxes left right ?_ ?_ (by decide) (fun x => nomatch x) (fun x => nomatch x)⟩
  · rw [cutSub]
    exact (p N (Nat.le_max_left ..) (var true)).beta
      (betaFill (nestLift hx i N).symm .refl _)
  · rw [cutSub]
    exact (q N (Nat.le_max_right ..) (var false)).beta
      (betaFill .refl (nestLift hx j N).symm _)

/-- Restore a second solution after the observation no longer needs the two tails. -/
theorem transfer (h : Recovers e i j t) (hx : Fixed (later e) X)
    (hy : Fixed (later e) Y) (a : Reads (H ·ₗ read e X) v) :
    Reads (H ·ₗ read e Y) v := by
  obtain ⟨N,d⟩ := cutView h hx a
  exact (d.instantiate (s := fill Y (loop e j)) (g := id)
    (fun x => nomatch x)).beta (observeCut h hy N)

/-- A collision is tested on the original padded candidates.
    No restriction is imposed on the observer. -/
theorem collision (h : Beta (candidate F i) (candidate F j)) (ne : i ≠ j)
    (hx : Fixed F X) (hy : Fixed F Y) : SameViews (H ·ₗ X) (H ·ₗ Y) := by
  let G := pad F U
  have l := (Probes.packSol G i).symm.trans ((packCongr h).trans (Probes.packSol G j))
  obtain ⟨t,g⟩ := BohmSeed.collision l ne
  have px := packFixed (padFixed U hx)
  have py := packFixed (padFixed U hy)
  have x := Beta.app (show Beta H H from .refl) ((readPack G X).trans (padFixed U hx))
  have y := Beta.app (show Beta H H from .refl) ((readPack G Y).trans (padFixed U hy))
  intro v
  exact ⟨fun a => Observes.beta (transfer g px py (Observes.beta a x.symm)) y,
         fun a => Observes.beta (transfer g py px (Observes.beta a y.symm)) x⟩

/-- The collision and both fixed point hypotheses hold for constant programs. -/
theorem constantControl (D H : Closed) :
    Beta (candidate (const D) 0) (candidate (const D) 1) ∧
    SameViews (H ·ₗ D) (H ·ₗ candidate (const D) 1) := by
  have u (k : Nat) : Beta D (candidate (const D) k) :=
    (constApply _ _).symm.trans (fixedCandidate _ _)
  have b := (u 0).symm.trans (u 1)
  exact ⟨b,collision b (by decide) (constApply _ _) (fixedCandidate _ _)⟩

end FrontierResearch.ObservedCut
