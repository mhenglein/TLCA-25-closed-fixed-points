import FrontierResearch.SlotDepth.Collision

/-! The two equations hold with the varying input still free. Work on
    the solutions themselves and read their tracked calls using Cut.power. -/
namespace FrontierResearch.GuardedOccurrences.Axes
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

def levels (F : Closed) (i k : Nat) (u : T A) (d : Nat) :=
  nest (compile F) i (openPack u) (k-d)

theorem back (F : Closed) (i k d : Nat) :
    Beta (levels F i k (closedIn (sol F i) : T A) d) (seed (compile F) i) := by
  have h := weaken (seedBack F i (k-d)) (Empty.elim : Empty → A)
  rw [seedRen,renAsSub,nestSub] at h
  unfold pack at h
  rw [sub,sub,shift,← renAsSub] at h
  exact h

def binary (F : Closed) (i j k : Nat) (t : T Slot) : T Bool :=
  sub (onSide (levels F i k (var false)) (levels F j k (var true))) t

theorem binarySub (F : Closed) (i j k : Nat) (t : T Slot) (u v : T A) :
    sub (fill u v) (binary F i j k t) =
      sub (onSide (levels F i k u) (levels F j k v)) t := by
  rw [binary,subSub]
  congr 1
  funext s
  rcases s with ⟨b,d⟩
  cases b <;> simp only [onSide,levels,nestSub,openPack,sub,shift] <;> rfl

theorem openAxes (eq : Beta (sol F i) (sol F j)) (ne : i ≠ j) :
    ∃ (k : Nat) (v : T Bool), ∀ {D : Type} (u : T D),
      Beta (sub (fill u (closedIn (sol F i))) v) (it (closedIn F) (k+1) u) ∧
      Beta (sub (fill (closedIn (sol F i)) u) v) (it (closedIn F) (k+1) u) := by
  obtain ⟨_,a,b⟩ := churchRosser.mp eq
  obtain ⟨_,l,k,r⟩ := (tracked _ _).red a
  obtain ⟨_,w,h,z⟩ := (tracked _ _).red b
  obtain ⟨t,s⟩ := byDepth l w ne Empty.elim (fun d => (false,d)) (fun d => (true,d))
  let N := max k h
  refine ⟨N,binary F i j N t,?_⟩
  intro D u
  constructor
  · refine (betaFill .refl (weaken eq Empty.elim) _).trans ?_
    change Beta (sub (fill u (closedIn (sol F j))) (binary F i j N t)) _
    rw [binarySub]
    refine (betaSub (t := onSide (levels F i N u) (fun _ => seed (compile F) j)) ?_ t).trans ?_
    · rintro ⟨b,d⟩
      cases b with
      | false => exact .refl
      | true => exact back _ _ _ _
    rw [(s _ (levels F i N u) (fun x => nomatch x)).1 (fun _ => rfl) (fun _ => rfl)]
    have a := r (levels F i N u) (nestChain _ _ _ (Nat.le_max_left k h))
    rw [readSeedSub,sub] at a
    exact a.symm.trans (OpenProbe.Cut.power F i N u)
  · rw [binarySub]
    refine (betaSub (t := onSide (fun _ => seed (compile F) i) (levels F j N u)) ?_ t).trans ?_
    · rintro ⟨b,d⟩
      cases b with
      | false => exact back _ _ _ _
      | true => exact .refl
    rw [(s _ (levels F j N u) (fun x => nomatch x)).2 (fun _ => rfl) (fun _ => rfl)]
    have a := z (levels F j N u) (nestChain _ _ _ (Nat.le_max_right k h))
    rw [readSeedSub,sub] at a
    exact a.symm.trans (OpenProbe.Cut.power F j N u)

end FrontierResearch.GuardedOccurrences.Axes
