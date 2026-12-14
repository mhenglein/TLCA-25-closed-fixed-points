import FrontierResearch.FiniteInterpolation.Sequence

/-! Fixed classes on expressions in a varying parameter. Equality here means
    ordinary beta conversion at every sufficiently late index. -/
namespace FrontierResearch.FiniteInterpolation.Count
open T Factor Slots SwapLabels Projection Histories Thin Sequence
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open FrontierResearch.FiniteInterpolation.Trial

variable {q : Nat → Closed}

def Same (q : Nat → Closed) (s t : Closed) :=
  Late fun i => Beta (s ·ₗ q i) (t ·ₗ q i)

def Solves (q : Nat → Closed) (t : Closed) :=
  Late fun i => Fixed (after (q i)) (t ·ₗ q i)

theorem names (q : Nat → Closed) (x y : Closed) :
    Same q (const x) (const y) ↔ Beta x y := by
  constructor
  · rintro ⟨k,h⟩
    exact (constApply _ _).symm.trans ((h k (Nat.le_refl k)).trans (constApply _ _))
  intro e
  exact ⟨0,fun i _ => (constApply _ _).trans (e.trans (constApply _ _).symm)⟩

theorem ground (q : Nat → Closed) (t d : Closed) :
    Same q t (const d) ↔ Late fun i => Beta (t ·ₗ q i) d := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,fun i w => (h i w).trans (constApply _ _)⟩
  rintro ⟨k,h⟩
  exact ⟨k,fun i w => (h i w).trans (constApply _ _).symm⟩

theorem one (m : Good C h x) (k : Fixed (after h) x) :
    InRange C x ∧ Fixed L x := by
  have u := (afterApply h x).symm.trans k
  have f : Beta (h ·ₗ x) x := (Beta.app .refl u.symm).trans (m.2.trans u)
  exact ⟨m.1.1.transport f.symm,(Beta.app .refl f.symm).trans u⟩

theorem agrees (a : Runs C q) (d : InRange C x) :
    Late fun i => Fixed (q i) x := by
  obtain ⟨w,e⟩ := d
  obtain ⟨k,b⟩ := constant a w
  exact ⟨k,fun i u => (Beta.app .refl e).trans ((b i u).1.2.trans e.symm)⟩

theorem survives (a : Runs C q) (d : InRange C x) (s : Fixed L x)
    (b : Same q t (const x)) : Solves q t := by
  obtain ⟨k,m⟩ := bothLate (agrees a d) ((ground _ _ _).mp b)
  refine ⟨k,?_⟩
  intro i u
  obtain ⟨p,e⟩ := m i u
  exact (afterApply _ _).trans ((Beta.app .refl ((Beta.app .refl e).trans p)).trans
    (s.trans e.symm))

theorem test (t d : Closed) :
    Histories.Search (fun h : Closed => Beta (t ·ₗ h) d) := by
  obtain ⟨f,k,u⟩ := TestPair.eq (TestPair.app (lit t) first) (lit d)
  exact ⟨fun x u => f (Data.D.p x (Data.syntaxOf d)) u,
    k.two (.pair (.left .input) (.fixed _)) (.right .input),fun x => u x d⟩

theorem exhaust (r : Realizes n C) (s : Stable q) (a : Runs C q) (t : Closed) :
    Solves q t ↔ ∃ i : Fin (n+1), Same q t (const (pointAt C i)) := by
  constructor
  · intro b
    apply Classical.byContradiction
    intro m
    have v (j : Fin (n+1)) :
        Late fun i => ¬ Beta (t ·ₗ q i) (pointAt C j) := by
      rcases s _ (test t (pointAt C j)) with h | h
      · exact (m ⟨j,(ground _ _ _).mpr h⟩).elim
      exact h
    obtain ⟨k,d⟩ := bothLate (bothLate (a t) b) (Thin.finite
      (T := fun j i => ¬ Beta (t ·ₗ q i) (pointAt C j)) (List.finRange (n+1))
      (fun j _ => v j))
    obtain ⟨⟨u,h⟩,w⟩ := d k (Nat.le_refl k)
    obtain ⟨j,e⟩ := (restrictedIff r _).mp (one u h)
    exact w j (by simp) e
  · rintro ⟨i,b⟩
    obtain ⟨d,h⟩ := (restrictedIff r (pointAt C i)).mpr ⟨i,.refl⟩
    exact survives a d h b

theorem separate (r : Realizes n C) (q : Nat → Closed) (i j : Fin (n+1))
    (e : Same q (const (pointAt C i)) (const (pointAt C j))) : i = j :=
  pointAtDistinct r _ _ ((names _ _ _).mp e)

def call (t : Closed) : Closed :=
  lam (L ·ₗ (var none ·ₗ (ren some t ·ₗ var none)))

theorem callRun (t h : Closed) :
    Beta (call t ·ₗ h) (L ·ₗ (h ·ₗ (t ·ₗ h))) := by
  apply Beta.trans .root
  simp only [sub,plug,cancel]
  exact .refl

theorem squareStep (m : Good C h x) :
    Beta (after h ·ₗ (after h ·ₗ x)) (h ·ₗ x) :=
  (afterApply _ _).trans ((Beta.app .refl ((Beta.app .refl (afterApply _ _)).trans
    m.2)).trans (involution m.1.1).2)

theorem idempotent (m : Good C h x) (u : Good C h (L ·ₗ (h ·ₗ x))) :
    Fixed h (h ·ₗ x) := by
  have e := (Beta.app (Beta.refl (m := (L : Closed))) m.2).trans (involution m.1.1).2
  exact (Beta.app .refl e.symm).trans (u.2.trans e)

/-- Querying the same test at the reversed answer supplies idempotence
    also at the unreversed answer. -/
theorem full (a : Runs C q) (t : Closed) : Late fun i =>
    let h := q i
    let x := t ·ₗ h
    Fixed h (h ·ₗ x) ∧
    Beta (after h ·ₗ (after h ·ₗ x)) (h ·ₗ x) ∧
    Beta (after h ·ₗ (after h ·ₗ (after h ·ₗ x))) (after h ·ₗ x) := by
  obtain ⟨k,d⟩ := bothLate (a t) (a (call t))
  refine ⟨k,?_⟩
  intro i b
  obtain ⟨m,u⟩ := d i b
  have e := idempotent m (transport .refl (callRun _ _) u)
  have v := squareStep m
  exact ⟨e,v,(Beta.app .refl v).trans ((afterApply _ _).trans
    ((Beta.app .refl e).trans (afterApply _ _).symm))⟩

end FrontierResearch.FiniteInterpolation.Count
