# A single equality class for every searchable saturated test · Lean input

28 December 2026 · [Reproduction](rows-replay.md)

[Test history](moving.md) and [review](../../reviews/moves28/rows.md). Replayed separately from the combined theorem.

SHA-256 `b961409f683d517371e318a9e41d7fe5cd2c3d2abdb7bfc4bf2a0bb639ca8130`

```lean
import FrontierResearch.JointImages.Main
namespace FrontierResearch.W26.Gate
open T Factor Bohm Histories JointImages.Block JointImages.Test
open Injective (fst snd box fstBox sndBox boxCongr)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def agrees (x : Closed) := Beta (fst x) (snd x)

theorem agreesSearch : Search agrees :=
  JointImages.Test.compare (fstBuild .input) (sndBuild .input) (fun _ => rfl) (fun _ => rfl)

theorem agreesStable : ClosedUnder agrees := by
  intro x y g h
  exact (Beta.app g.symm .refl).trans (h.trans (.app g .refl))

theorem agreesPair (x y : Closed) : agrees (box x y) ↔ Beta x y := by
  exact ⟨fun a => (fstBox _ _).symm.trans (a.trans (sndBox _ _)),
    fun h => (fstBox _ _).trans (h.trans (sndBox _ _).symm)⟩

theorem selected : ∃ C, Exact agrees C :=
  partition agreesSearch agreesStable ((agreesPair I I).mpr .refl)

noncomputable def test := Classical.choose selected
noncomputable def anchor : Closed := test ·ₗ box I I
noncomputable def reader (a b : Closed) : Closed :=
  lam (closedIn test ·ₗ box (closedIn a ·ₗ var none) (closedIn b ·ₗ var none))

theorem testPair (x y : Closed) : Beta (test ·ₗ box x y) anchor ↔ Beta x y := by
  rw [anchor,test,Classical.choose_spec selected]
  constructor
  · intro h
    apply (agreesPair x y).mp
    rcases h with e|⟨a,_⟩
    · exact agreesStable e.symm ((agreesPair I I).mpr .refl)
    exact a
  exact fun h => .inr ⟨(agreesPair _ _).mpr h,(agreesPair _ _).mpr .refl⟩

theorem run (a b x : Closed) :
    Beta (reader a b ·ₗ x) (test ·ₗ box (a ·ₗ x) (b ·ₗ x)) := by
  apply Beta.trans Beta.root
  simp only [sub,Injective.subBox,closedSub,closedSelf,plug]
  exact .refl

theorem allPredicates {P : Closed → Prop} (d : Search P) (c : ClosedUnder P) :
    ∃ r : Closed, ∀ x, P x ↔ Beta (r ·ₗ x) anchor := by
  obtain ⟨a,b,t⟩ := JointImages.Main.equation d c
  refine ⟨reader a b,fun x => ?_⟩
  rw [t,←testPair]
  exact ⟨fun e => (run a b x).trans e, fun e => (run a b x).symm.trans e⟩

#print axioms allPredicates
end FrontierResearch.W26.Gate
```
