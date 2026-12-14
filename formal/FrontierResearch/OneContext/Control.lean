import FrontierResearch.OneContext.Certificate
import FrontierResearch.OneContext.Distance
import FrontierResearch.SuffixReturn.Controls

namespace FrontierResearch.OneContext.Control
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open LiteralReturn Stages SuffixReturn SuffixReturn.Rules
open Certificate (Raw Includes)
open Paths (WithRange)
open Spine (row)
open Slots (uniform recover)
open Reversible (Eqn)
variable {p q : Pair} {c : Data} {f : Family}

theorem passPair (i : Maps.Incoming c f) (g : Covers c) (u : Includes f)
    {x y : Closed} (a : Raw x y p q) :
    WithRange (op c 0) x y (datum c p) (datum c q) := by
  obtain ⟨h,r,v⟩ := Certificate.pass i g u (Certificate.twoRows a)
  exact ⟨_,r,v _ _ (List.mem_cons_self),v _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem passAllDistances (i : Maps.Incoming c f) (g : Covers c) (u : Includes f) (n : Nat) :
    WithRange (op c 0) (row 0) (row 1) (Distance.datum (op c 0) 0) (Distance.datum (op c 0) n) := by
  have h : Eqn (row 0) (row 1) (row 0) (row n) := by
    induction n with
    | zero => exact .base .refl
    | succ n ih => exact .chain (.add ⟨rfl,rfl⟩) (.apply ih (.base .refl))
  exact passPair i g u (p := (row 0,ident)) (q := (row n,ident)) (.coords h (.base .refl))

theorem twoFixed (s : Table.ListData c f) (d : Descent.Numbers c) (z : Close c f)
    (b : Requests c f) (g : Covers c)
    (a : WithRange (op c 0) (datum c p) (datum c q) (datum c p) (datum c q)) : E p q := by
  obtain ⟨h,r,x,y⟩ := a
  obtain ⟨_,_,t⟩ := rangeIff.mp (r (row 0))
  obtain ⟨M,N,w⟩ := uniform (R := h) t
  obtain ⟨_,_,e⟩ := rangeIff.mp (r (mixed c p q))
  exact Conflict.mixedTest s d z b g (M := M)
    (recover ((w _).symm.trans x)).1 (recover ((w _).symm.trans y)).1
    (recover ((w _).symm.trans e)).1

/-- For any two data, the trivial equation about the data is provable.
    For this example even raw certificates using this equation as a
    hypothesis exist only if the two points were identical. -/
theorem gap (s : Table.ListData c f) (d : Descent.Numbers c) (z : Close c f)
    (b : Requests c f) (g : Covers c) (i : Maps.Incoming c f) (u : Includes f) :
    Raw (datum c p) (datum c q) p q ↔ E p q :=
  ⟨fun h => twoFixed s d z b g (passPair i g u h),Raw.same⟩

theorem failsSigned (s : Table.ListData c f) (d : Descent.Numbers c) (z : Close c f)
    (b : Requests c f) (g : Covers c) (e : ¬ E p p.swap) :
    ¬ WithRange (op c 0) (box (datum c p) (datum c p.swap))
      (box (datum c p.swap) (datum c p)) (datum c p) (datum c p.swap) := by
  rintro ⟨h,r,x,y⟩
  let j : Closed := lam (box (var none) (ren some Slots.L ·ₗ var none))
  have point (p : Pair) : Beta (j ·ₗ datum c p) (box (datum c p) (datum c p.swap)) := by
    apply Beta.trans Beta.root
    simp only [subBox,sub,cancel,plug]
    exact boxCongr .refl (Slots.swap _ _)
  exact e (twoFixed s d z b g ⟨plugArg h j,fun _ => (r _).transport (argEq _ _ _),
    (argEq _ _ _).trans ((Beta.app .refl (point p)).trans x),
    (argEq _ _ _).trans ((Beta.app .refl (point p.swap)).trans y)⟩)

end FrontierResearch.OneContext.Control
