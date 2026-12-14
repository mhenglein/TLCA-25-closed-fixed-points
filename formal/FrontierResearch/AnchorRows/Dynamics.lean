import FrontierResearch.AnchorRows.NormalTests

/-! No other periodic paths through the two ordered rows when the two targets are selected. -/
namespace FrontierResearch.AnchorRows.Dynamics
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Pins Feedback Count Alternatives Markers
open Injective (it Periodic)
open OpenLabels.Wait (slotZero)
local infixl:70 " ·ₗ " => T.app

variable {c : Stages.Data} {g : Rule} {X Y : Closed} {i : Nat}
  (d : Search c anchors) (h : Marked d)
  (t : Table.Tape c g) (incl : Table.Subrow g (rows d))

include h

theorem outside (a : Idle d i) : ¬ anchors.mem (d.ans i) := by
  intro k
  exact ordered d h a a (symmetric k)

include t incl

theorem source (a : Idle d i) (e : Beta (R c ·ₗ X) (Z c (d.ans i))) :
    Beta X (d.arg i) := by
  obtain ⟨p,u⟩ := (supply d).total X
  have j := (Table.kernel t (supply d) incl (p := p) (q := d.ans i)).mp
    (recover ((act (gives d) u).symm.trans e)).1
  have v : E p (d.ans i) := j.elim id (fun k => (outside d h a k.2.1).elim)
  rcases branch d u with ⟨y,_⟩ | ⟨l,w,b,m⟩
  · exact (outside d h a (anchors.sat v y)).elim
  · cases different d h a w (transE (flipE v) m)
    exact b

theorem separateInputs (e : Beta (R c ·ₗ X) (R c ·ₗ Y)) : Beta X Y := by
  obtain ⟨_,u⟩ := (supply d).total X
  obtain ⟨_,v⟩ := (supply d).total Y
  rcases branch d u with a|⟨i,l,b,k⟩
  · rcases branch d v with z|⟨j,w,y,m⟩
    · exact (keeps (supply d) ⟨_,a⟩).symm.trans (e.trans (keeps (supply d) ⟨_,z⟩))
    · exact (source d h t incl w (e.trans ((act (gives d) v).trans (move d.covers m)))).trans y.symm
  · exact b.trans (source d h t incl l (e.symm.trans
      ((act (gives d) u).trans (move d.covers k)))).symm

theorem swappedOutside (a : Idle d i) : ¬ Beta (R c ·ₗ X) (Z c (d.ans i).swap) := by
  intro e
  obtain ⟨p,u⟩ := (supply d).total X
  have j := (Table.kernel t (supply d) incl (p := p) (q := (d.ans i).swap)).mp
    (recover ((act (gives d) u).symm.trans e)).1
  have no : ¬ anchors.mem (d.ans i).swap := fun w => outside d h a (anchors.rev w)
  have v : E p (d.ans i).swap := j.elim id (fun k => (no k.2.1).elim)
  rcases branch d u with ⟨y,_⟩ | ⟨_,w,_,m⟩
  · exact no (anchors.sat v y)
  · exact ordered d h w a (transE (flipE m) v)

theorem opposite (e : Beta (R c ·ₗ X) (F c ·ₗ Y)) : Fixed (F c) Y := by
  obtain ⟨p,u⟩ := (supply d).total Y
  rcases branch d u with ⟨k,b⟩|⟨i,l,_,m⟩
  · exact (action (supply d) ⟨_,k,b⟩).trans
      ((swapped b).trans ((move d.covers (flipE (symmetric k))).trans b.symm))
  · exact (swappedOutside d h t incl l (e.trans ((afterApply _ _).trans
      (swapped ((act (gives d) u).trans (move d.covers m)))))).elim

theorem commutes :
    Beta (R c ·ₗ (L ·ₗ X)) (L ·ₗ (R c ·ₗ X)) ↔ Fixed (F c) X := by
  refine ⟨fun e => opposite d h t incl (e.trans (afterApply _ _).symm),?_⟩
  intro e
  have k : On c anchors X := by
    rcases (displayed d).mp e with a|a
    · exact ⟨_,left,a⟩
    · exact ⟨_,right,a⟩
  exact (Beta.app .refl ((action (supply d) k).symm.trans e)).trans
    ((keeps (supply d) k).trans (e.symm.trans (afterApply _ _)))

include d
omit h t incl in
theorem periodic : Periodic (F c) X ↔ Fixed (F c) X := by
  constructor
  · rintro ⟨k,b⟩
    let G : Closed := lam (lam (it (ren some (ren some (F c))) k (enc (var none) (var (some none)))))
    have run (u v : Closed) : Beta (G ·ₗ u ·ₗ v) (it (F c) k (enc v u)) := by
      have itSub {D E : Type} (s : D → T E) (H Z : T D) :
          ∀ k, sub s (it H k Z) = it (sub s H) k (sub s Z) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [it,sub,ih,it]
      apply Beta.trans (.app .root .refl)
      apply Beta.trans .root
      simp only [sub,itSub,encSub,up,plug,cancel,BohmSeed.shift]
      exact .refl
    have iter : ∀ k, Beta (it (F c) k (A c)) (A c) := by
      intro n
      induction n with
      | zero => exact .refl
      | succ n ih => exact (Beta.app .refl ih).trans ((displayed d).mpr (.inl .refl))
    have shift : ∀ n, it (F c) n (F c ·ₗ X) = it (F c) (n+1) X := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (F c ·ₗ ·) ih
    have v : Beta (Call c G X) X :=
      (run _ _).trans ((Injective.itCongr .refl k (reverseAll c X).symm).trans (by rw [shift]; exact b))
    obtain ⟨_,m,u⟩ := forcedOn d ⟨G,_,left,(run _ _).trans (iter k),v⟩
    exact (action (supply d) ⟨_,m,u⟩).trans
      ((swapped u).trans ((move d.covers (flipE (symmetric m))).trans u.symm))
  · exact fun h => ⟨0,h⟩

end FrontierResearch.AnchorRows.Dynamics
