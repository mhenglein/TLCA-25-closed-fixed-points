import FrontierResearch.SlotEvaluation.Data

/-! Both finite coverage and a single return can be tested on slots alone.
The two finite requests in the reverse direction are independent. -/
namespace FrontierResearch.SlotEvaluation.Return
open T Factor Projection Slots SwapLabels FiniteInterpolation Route Action
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box boxCongr fst snd fstBox sndBox)
open OneContext.Local (Hit)
variable {D : Closed}

/-- The second requirement is indexed by the same raw coordinates. -/
def Pass (C H : Closed) (p : Closed × Closed) :=
  InRange C (H ·ₗ enc p.1 p.2) ∧ Fixed H (out C p.1 p.2)

def Covers (C : Closed) :=
  ∀ l : List (Closed × Closed), ∃ H, ∀ p ∈ l, Pass C H p

theorem transport (e : Beta X Y) (v : Fixed H X) : Fixed H Y :=
  (Beta.app .refl e.symm).trans (v.trans e)

theorem outside (r : Realizes n C) : ∃ X : Closed, ¬ InRange C (enc X X) := by
  obtain ⟨a,b,h⟩ := proper r
  refine ⟨label C a b,?_⟩
  intro d
  obtain ⟨s,t,e⟩ := rangeIff.mp d
  obtain ⟨v,u⟩ := Slots.recover e
  exact h (u.trans (SwapLabels.reverse r v).symm)

theorem split (d : ¬ InRange C (enc X X)) (v : InRange C (H ·ₗ enc X X)) :
    ∃ U V, Acts H (output U V) := by
  obtain ⟨_,_,e⟩ := rangeIff.mp v
  rcases casesAt (D := H) (X := X) (Y := X) ⟨_,_,e⟩ with c|c|c
  · exact (d (v.transport (c _ _).symm)).elim
  · exact (d (v.transport (c X X).symm)).elim
  exact c

theorem fixes (a : Acts H (output U V)) (v : Fixed H (out C x y)) :
    Fixed (total U V) (out C x y) := (reduction a _).mpr ⟨v,_,_,.refl⟩

theorem range (d : InRange C (D ·ₗ enc (U ·ₗ X) (V ·ₗ X))) :
    InRange C (compose D (total U V) ·ₗ X) :=
  d.transport ((comp _ _ _).trans (.app .refl (compute _ _ _)))

theorem fixBoth (v : Fixed (total U V) X) (h : Fixed D X) :
    Fixed (compose D (total U V)) X :=
  (comp _ _ _).trans ((Beta.app .refl v).trans h)

theorem globalIff (r : Realizes n C) :
    (∃ H, ∀ p, Pass C H p) ↔ ∃ R, Retracts C R := by
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨X,d⟩ := outside r
    obtain ⟨U,V,a⟩ := split d (h (X,X)).1
    refine ⟨compose H (total U V),fun x => range (h (_, _)).1,?_⟩
    intro Y b
    obtain ⟨u,v,e⟩ := rangeIff.mp b
    have t : Fixed H (out C u v) := (h (u,v)).2
    exact transport e.symm (fixBoth (fixes a t) t)
  rintro ⟨R,h⟩
  exact ⟨R,fun p => ⟨h.1 _,h.2 _ (onRange _ _ _)⟩⟩

theorem forward (s : Trial.FiniteTests C) : Covers C := by
  intro l
  obtain ⟨H,h⟩ := s ((l.map fun p => enc p.1 p.2) ++ (l.map fun p => box p.1 p.2))
  refine ⟨H,?_⟩
  rintro ⟨a,b⟩ m
  have e : Beta (P C ·ₗ box a b) (out C a b) := by
    apply (applyP _ _).trans
    exact encCongr (.app .refl (boxCongr (fstBox a b) (sndBox a b)))
      (.app .refl (boxCongr (sndBox a b) (fstBox a b)))
  exact ⟨(h _ (List.mem_append_left _ (List.mem_map_of_mem m))).1,
    transport e (h _ (List.mem_append_right _ (List.mem_map_of_mem m))).2⟩

def coords (w : Closed) : Closed × Closed := (fst w,snd w)

theorem back (r : Realizes n C) (s : Covers C) : Trial.FiniteTests C := by
  intro l
  obtain ⟨z,d⟩ := outside r
  obtain ⟨H,h⟩ := s ((z,z) :: l.map coords)
  obtain ⟨U,V,a⟩ := split d (h _ List.mem_cons_self).1
  obtain ⟨D,k⟩ := s (l.map coords ++ l.map (fun w => (U ·ₗ w,V ·ₗ w)))
  refine ⟨compose D (total U V),?_⟩
  intro w m
  have b : Fixed H (out C (fst w) (snd w)) :=
    (h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))).2
  have c : Fixed D (out C (fst w) (snd w)) :=
    (k _ (List.mem_append_left _ (List.mem_map_of_mem m))).2
  exact ⟨range (k _ (List.mem_append_right _ (List.mem_map_of_mem m))).1,
    transport (applyP _ _).symm (fixBoth (fixes a b) c)⟩

theorem finiteIff (r : Realizes n C) : Covers C ↔ Trial.FiniteTests C :=
  ⟨back r,forward⟩

end FrontierResearch.SlotEvaluation.Return
