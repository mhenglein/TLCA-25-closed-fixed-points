import FrontierResearch.ReverseEdge.Descent

/-! Assemble signed reports from data-valued leaves without assuming projections on arbitrary slots. -/
namespace FrontierResearch.ReverseEdge.Reports
open T Factor RawChange.Ground Slots Projection SwapLabels SlotReturns Selector Reset Fiber Perturb Signed
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (Extend)
open Injective (box boxCongr)
variable {a b c e : Closed}

theorem constant (X : Closed) : Reports C Y X X :=
  ⟨fun _ => X,fun _ => X,fun _ _ => Program.lit _,fun _ _ => Program.lit _,
    fun _ _ => .refl,.refl,.refl⟩

theorem app (p : Reports C Y a b) (q : Reports C Y c e) :
    Reports C Y (a ·ₗ c) (b ·ₗ e) := by
  obtain ⟨f,g,h,j,v,w,t⟩ := p
  obtain ⟨l,m,u,k,x,i,n⟩ := q
  exact ⟨fun z => f z ·ₗ l z,fun z => g z ·ₗ m z,
    fun _ r => Program.apply (h _ r) (u _ r),fun _ r => Program.apply (j _ r) (k _ r),
    fun _ r => .app (v _ r) (x _ r),.app w i,.app t n⟩

theorem pair (p : Reports C Y a b) (q : Reports C Y c e) :
    Reports C Y (box a c) (box b e) := by
  obtain ⟨f,g,h,j,v,w,t⟩ := p
  obtain ⟨l,m,u,k,x,i,n⟩ := q
  exact ⟨fun z => box (f z) (l z),fun z => box (g z) (m z),
    fun _ r => Program.pair (h _ r) (u _ r),fun _ r => Program.pair (j _ r) (k _ r),
    fun _ r => boxCongr (v _ r) (x _ r),boxCongr w i,boxCongr t n⟩

theorem move (p : Reports C Y a b) (v : Beta a c) (w : Beta b e) : Reports C Y c e := by
  obtain ⟨f,g,h,j,x,s,t⟩ := p
  exact ⟨f,g,h,j,x,s.trans v,t.trans w⟩

theorem assemble (d : Retracts C R) (u : AllUnits C) (p : InRange C a) (q : InRange C b)
    (t : InRange C W) (l : Extend Y (R ·ₗ Y) a W) (m : Extend Y (R ·ₗ Y) b (L ·ₗ W))
    (h : Beta X (enc (label C x y) (label C U V)))
    (i : Beta a (out C x y)) (j : Beta b (out C U V)) :
    Reports C Y X W := by
  obtain ⟨J,_,_,v⟩ := necessary d
  obtain ⟨s,t,r⟩ := rangeIff.mp t
  have f := app (constant J) (read d u p (rangeIff.mpr ⟨_,_,r⟩) l)
  have g := app (constant J) (read d u q (rangeIff.mpr ⟨_,_,exchange r⟩) m)
  refine move (app (app (constant (Slots.w ·ₗ Slots.w)) f) g) ?_ ?_
  · exact (encCongr ((Beta.app .refl i).trans (v _ _))
      ((Beta.app .refl j).trans (v _ _))).trans h.symm
  · exact (encCongr ((Beta.app .refl r).trans (v _ _))
      ((Beta.app .refl (exchange r)).trans (v _ _))).trans r.symm

theorem forbids (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : Quiet C (Branches.node C R i X))
    (e : Reports C (Branches.node C R i X) X (R ·ₗ X)) : InRange C X := by
  have t := pair (constant (witness i)) e
  have p : Beta (side C (witness i) X (R ·ₗ X)) (alpha C) :=
    force r d u s t .refl
  exact (d.1 X).transport (Injective.project (collision r p)).2

end FrontierResearch.ReverseEdge.Reports
