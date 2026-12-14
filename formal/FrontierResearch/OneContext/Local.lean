import FrontierResearch.ZeroReturn.Interpolation
import FrontierResearch.OneContext.Paths

namespace FrontierResearch.OneContext.Local
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Data D Histories ZeroReturn
open DeedBox.Missed (ClosedUnder)

variable {A : Closed → Prop} {x y C h : Closed} {l : List Closed}

/-- The challenge w is used once as an arbitrary argument and once as
    the raw input of P. No return on any other argument is presumed. -/
def Hit (C h w : Closed) :=
  InRange C (h ·ₗ w) ∧ Beta (h ·ₗ (P C ·ₗ w)) (P C ·ₗ w)

theorem stable (e : Beta x y) (a : Hit C h x) : Hit C h y :=
  ⟨a.1.transport (.app .refl e.symm), (Beta.app .refl (.app .refl e.symm)).trans
    (a.2.trans (.app .refl e))⟩

theorem positive (C h : Closed) : Histories.Search (Hit C h) := by
  have b : Histories.Search (fun w => Beta (h ·ₗ (P C ·ₗ w)) (P C ·ₗ w)) :=
    ⟨fun w d => comparison.verify (p (p (p (syntaxOf h) (p (syntaxOf (P C)) w))
      (p (syntaxOf (P C)) w)) d),
     comparison.build.after (.pair (.pair (.pair (.fixed _) (.pair (.fixed _) (.left .input)))
       (.pair (.fixed _) (.left .input))) (.right .input)),fun _ => comparison.correct _ _⟩
  exact Interpolation.bothTest (Search.image h (P C)) b

theorem full : (∀ w, Hit C h w) ↔ Retracts C h := by
  constructor
  · intro a
    refine ⟨fun x => (a x).1,?_⟩
    rintro x ⟨w,e⟩
    exact (Beta.app .refl e).trans ((a w).2.trans e.symm)
  exact fun d w => ⟨d.1 w,d.2 _ ⟨w,.refl⟩⟩

theorem miss (m : ¬ Retracts C h) : Search.Avoid (Hit C h) := by
  obtain ⟨x,u⟩ := Classical.not_forall.mp (mt full.mp m)
  exact Search.avoidable (positive C h) x (fun _ b j => u (stable b j))

/-- A can include the successes of an infinite remainder. It only
    needs a positive test and one missed class. The members of l may
    pass at different arguments and have different reasons to fail. -/
theorem extract (s : Histories.Search A) (b : ClosedUnder A) (n : ¬ A x)
    (a : ∀ w, OpenLabels.Wait.Zero w → ¬ A w → ∃ h ∈ l, Hit C h w) :
    ∃ h ∈ l, Retracts C h := by
  apply Classical.byContradiction
  intro e
  have t := Search.finite (Tst := Hit C) l (fun h i => miss (fun u => e ⟨h,i,u⟩))
  have k := Search.avoidable s x (fun _ v j => n (b v j))
  obtain ⟨w,z,r⟩ := Search.zeroMiss (Search.union k t)
  exact r (.inr (a w z (fun q => r (.inl q))))

def Other (C : Closed) (S : Closed → Prop) (l : List Closed) (x : Closed) :=
  ∃ h, S h ∧ h ∉ l ∧ Hit C h x

theorem select {S : Closed → Prop} (s : Histories.Search (Other C S l))
    (n : ¬ Other C S l x) (a : ∀ w, OpenLabels.Wait.Zero w → ∃ h, S h ∧ Hit C h w) :
    ∃ h ∈ l, Retracts C h := by
  apply extract s _ n
  · intro w z r
    obtain ⟨h,i,t⟩ := a w z
    exact ⟨h,Classical.byContradiction fun m => r ⟨h,i,m,t⟩,t⟩
  · rintro u v e ⟨h,i,m,t⟩
    exact ⟨h,i,m,stable e t⟩

def Sparse (C : Closed) :=
  ∃ S l x, (∀ h ∈ l, S h) ∧ Histories.Search (Other C S l) ∧
    (¬ Other C S l x) ∧ ∀ w, OpenLabels.Wait.Zero w → ∃ h, S h ∧ Hit C h w

theorem criterion (r : Realizes 1 C) : Sparse C ↔ ∃ U V, Laws C U V := by
  constructor
  · rintro ⟨_,_,_,_,s,n,a⟩
    obtain ⟨_,_,d⟩ := select s n a
    exact necessary d
  rintro ⟨U,V,i⟩
  let h := assemble U V
  have no : Other C (fun a => a = h) [h] = (fun _ => False) := by
    funext w
    apply propext
    exact ⟨fun ⟨_,e,m,_⟩ => m (List.mem_singleton.mpr e),False.elim⟩
  refine ⟨fun a => a = h,[h],ident,fun _ e => List.mem_singleton.mp e,?_,?_,
    fun w _ => ⟨h,rfl,full.mpr (sufficient r i) w⟩⟩
  · rw [no]; exact emptySearch
  · rw [no]; exact id

/-- Literal membership in l matters. This effective list needs just
    one β-class of functions at each individual argument. -/
def Constants (C h : Closed) := ∃ y, h = const (P C ·ₗ y)

theorem localConstant (C x : Closed) : ∃ h, Constants C h ∧ Hit C h x :=
  ⟨const (P C ·ₗ x),⟨x,rfl⟩,⟨x,constApply _ _⟩,constApply _ _⟩

theorem onlyOne (i : Constants C h) (a : Hit C h x) :
    Beta h (const (P C ·ₗ x)) := by
  obtain ⟨y,rfl⟩ := i
  have e := (constApply (P C ·ₗ y) (P C ·ₗ x)).symm.trans a.2
  exact .lam (Factor.weaken e _)

end FrontierResearch.OneContext.Local
