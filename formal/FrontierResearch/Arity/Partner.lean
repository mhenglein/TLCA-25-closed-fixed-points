import FrontierResearch.Arity.Labels

/-! An explicit closed partner if both operations choose coordinates. -/
namespace FrontierResearch.Arity.Partner
open T SwapLabels MixedGrid.Sample MixedGrid.Cells MixedGrid.Graph MixedGrid.Packing
open RawChange.Ground Masks Labels
open Injective (box subBox)
local infixl:70 " ·ₗ " => T.app

variable {C U V : Closed} {I : Type}

/-- Finite range for these observations, using one protected sample. -/
theorem constant (f : Obs) (k : respects f)
    (small : ∀ p, ∃ i : Fin 2, Beta (f p p) (rep C i)) (p q : Raw) :
    Beta (f p p) (f q q) := by
  let g (i : Fin 2) : Obs := fun _ _ => rep C i
  let fs := f :: (List.ofFn g)
  have all (h) (e : h ∈ fs) : respects h := by
    rcases List.mem_cons.mp e with rfl | e
    · exact k
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
    exact fun {_} t {_ _ _ _} _ _ _ _ => hold t _
  obtain ⟨z,r⟩ := MixedGrid.Sample.choose fs all
  obtain ⟨i,u⟩ := small (atIndex z 0)
  have a := r f (List.mem_cons_self ..) (g i)
    (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) 0 0 0 0 u
  exact (a (fun _ => p)).trans (a (fun _ => q)).symm

def probe (C U V : Closed) : Obs := fun p _ =>
  cell U (cell V (rep (n := 1) C 0) (name C p)) (cell U (name C p) (rep (n := 1) C 0))

theorem stable (C U V : Closed) : respects (probe C U V) :=
  fun {_} t {_ _ _ _} i j _ _ => context t _ (boxEq t
    (context t _ (boxEq t (hold t _) (labels t i j)))
    (context t _ (boxEq t (labels t i j) (hold t _))))

noncomputable def value (r : Realizes 1 C) (t : Splits C U V) :=
  test (m r t) (Dual (star r) (m r t)) (star r) (anchor C)

theorem computes (r : Realizes 1 C) (t : Splits C U V) (p : Raw) :
    Beta (probe C U V p p) (read (value r t (tag C p))) := by
  let x := tag C p
  have a : Beta (rep (n := 1) C 0) (read (anchor C)) := spell C (witness 0,witness 0)
  have b : Beta (name C p) (read x) := spell C p
  have l := (both r t (x := anchor C) (y := star r x) a (by rw [inv]; exact b)).2
  have h := (both r t (x := x) (y := anchor C) b (by rw [self]; exact a)).1
  unfold value test Dual
  rw [self,inv]
  exact (both r t (y := star r (m r t x (anchor C))) l (by rw [inv]; exact h)).1

theorem two (r : Realizes 1 C) (x : S C) (h : star r x = x) :
    ∃ i : Fin 2, Beta (read x) (rep C i) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  have b : tag C p = tag C p.swap := h.symm
  obtain ⟨i,u⟩ := (symmIff r p.1 p.2).mp (Quotient.exact b)
  exact ⟨i,(spell C p).symm.trans u⟩

theorem vanishes (r : Realizes 1 C) (t : Splits C U V)
    (h : ∀ x, star r (value r t x) = value r t x) (x : S C) :
    value r t x = anchor C := by
  have a (p : Raw) : ∃ i : Fin 2, Beta (probe C U V p p) (rep C i) := by
    obtain ⟨i,e⟩ := two r _ (h (tag C p))
    exact ⟨i,(computes r t p).trans e⟩
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  have b : value r t (anchor C) = anchor C := by
    rw [value,test,self,other,diag]
  have eq := (constant _ (stable C U V) a p (witness 0,witness 0)).trans
    (computes r t (witness 0,witness 0))
  exact (same (computes r t p) eq).trans b

def candidate (U V : Closed) : Closed :=
  lam (ren some U ·ₗ box (ren some V ·ₗ box (var none) (var none)) (var none))

theorem applyCandidate (U V x : Closed) :
    Beta (candidate U V ·ₗ x) (cell U (cell V x x) x) := by
  apply Beta.trans Beta.root
  simp only [sub,subBox,cancel]; exact .refl

/-- No decoder or assumption about computing star is used as input. -/
theorem partner (r : Realizes 1 C) (t : Splits C U V)
    {H : (I → S C) → S C} {A B : I → Bool}
    (d : ∀ x, H (fun _ => x) = x)
    (p : Selects H (m r t) A) (q : Selects H (Dual (star r) (m r t)) B) :
    MixedGrid.Graph.Partner C (candidate U V) := by
  have z := vanishes r t (symmetric d p q (inv r) (self r))
  intro a b
  let x := tag C (a,b)
  have f : Beta (label C a b) (read x) := spell C (a,b)
  have g : Beta (label C a b) (read (star r (star r x))) := by rw [inv]; exact f
  have l := (both r t f g).2
  have j := (both r t l g).1
  have w := Masks.recover d p q (diag r t) (other r t) z (star r x) x
  rw [Dual,inv] at w
  rw [w] at j
  exact (applyCandidate _ _ _).trans (j.trans (spell C (b,a)).symm)

end FrontierResearch.Arity.Partner
