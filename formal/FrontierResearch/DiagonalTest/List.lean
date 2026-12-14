import FrontierResearch.DiagonalTest.Distinct
import FrontierResearch.LiteralReturn.Dispatch

/-! Transfer from literal weak head selection, including reductions
that work in an unchosen branch. A finite range here is syntactic. -/
namespace FrontierResearch.DiagonalTest.List
open T Stages LiteralReturn LiteralReturn.Dispatch Steps Stop Distinct
open Injective (box)
open PairedReturn.Read (boxRed)
set_option autoImplicit false
variable {c : Data} {f X Y : Nat → Closed} {a k w : Closed} {i : Nat}

def Outputs (c : Data) (f : Nat → Closed) (a : Closed) :=
  ∀ n, Builds c (n,false) (box (f n) (f n)) ∧ Builds c (n,true) (box a a)

theorem source {u v z : Closed} {j : Address} (h : Builds c j (box z z))
    (p : Red (program c j) (box u v)) : Red z u ∧ Red z v := by
  rcases stops h p with ⟨_,_,l,_⟩|t
  · cases l
  obtain ⟨_,_,e,g,r⟩ := boxRed t
  obtain ⟨rfl,rfl⟩ := separateBox e
  exact ⟨g,r⟩

theorem prints (q : Outputs c f a) {S : Closed → Prop} (m : S a) (h : ∀ n, S (f n)) :
    Prints c S := by
  rintro _ ⟨n,rfl|rfl⟩ u v p
  · exact ⟨_,h n,source (q n).1 p⟩
  · exact ⟨_,m,source (q n).2 p⟩

theorem connected (q : Outputs c f a) (n : Nat) :
    Beta (cell c (f n) (f n)) (cell c a a) :=
  linked ⟨n,(reaches (q n).1).sound.symm,(reaches (q n).2).sound.symm⟩

theorem guard (q : Outputs c f a) (u : Beta (cell c a a) k)
    (v : ∃ i, f i = k)
    (bad : Beta (X 0) (Y 0) → ∃ d : List Closed, ∀ z, z ∈ d ↔ z = a ∨ ∃ i, f i = z) :
    Guard c k X Y := by
  intro hit
  obtain ⟨d,l⟩ := bad hit
  refine ⟨d,prints q ((l _).mpr (.inl rfl)) (fun n => (l _).mpr (.inr ⟨n,rfl⟩)),
    (l k).mpr (.inr v),?_⟩
  intro y b
  rcases (l _).mp b with rfl|⟨n,rfl⟩
  · exact u
  · exact (connected q n).trans u

theorem full (q : Outputs c f a) (u : Beta (cell c a a) k)
    (cover : ∀ z, ∃ i, Beta z (f i)) :
    Prints c (fun _ => True) ∧ ∀ z, Beta (cell c z z) k := by
  refine ⟨prints q trivial (fun _ => trivial),?_⟩
  intro z
  obtain ⟨n,h⟩ := cover z
  exact (Steps.congr c h h).trans ((connected q n).trans u)

end FrontierResearch.DiagonalTest.List
