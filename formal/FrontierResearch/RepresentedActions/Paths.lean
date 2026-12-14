import FrontierResearch.RepresentedActions.Delay

/-! An arbitrary replacement has disjoint complete histories avoiding
    the data. An infinite forward orbit on the data also gives such histories
    without repetitions. -/
namespace FrontierResearch.RepresentedActions.Paths
open T Stages Recurrence LiteralReturn Tags Cover Choice Delay Histories
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

open Injective (itAdd)
open Data
variable {s : System α} {t : α → α} {W : Closed}

def Hit (s : System α) (c : Stages.Data) (W X : Closed) :=
  ∃ k, inside s c (it W k X)

theorem check (v : Search (inside s c)) (W : Closed) : Search (Hit s c W) := by
  obtain ⟨f,g,h⟩ := v
  let test := fun x d => f (Histories.power (syntaxOf W) (l d) x) (r d)
  refine ⟨test,g.two ((powerBuild _).two (.left (.right .input)) (.left .input))
    (.right (.right .input)),?_⟩
  intro X
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨d,b⟩ := (h _).mp e
    exact ⟨D.p (unary n) d,by simp only [test,l,r,powerCode,depthUnary]; exact b⟩
  · rintro ⟨d,b⟩
    simp only [test,powerCode] at b
    exact ⟨_,(h _).mpr ⟨_,b⟩⟩

theorem safe (h : ¬Hit s c W X) : Safe W X (Hit s c W) := by
  rintro n Y e ⟨k,d⟩
  apply h
  refine ⟨n+k,?_⟩
  rw [itAdd]
  exact insideClosed _ _ (itCongr .refl _ e) d

theorem meetsData (f : Correct s c W) (a : α) (e : Meet W X (copy s c a)) :
    Hit s c W X := by
  obtain ⟨i,j,h⟩ := e
  exact ⟨i,_,h.trans (follows _ f j)⟩

variable (m : Menu s c) (rev : Reversible s) (p : Test s c t) (f : Correct s c W)
include m rev p f

theorem miss : ∃ X, ¬ Hit s c W X := by
  obtain ⟨_,_,_,⟨z,h⟩,a⟩ := covered m rev p
  exact ⟨z,fun ⟨k,d⟩ => h (a _ ⟨W,k,f,d⟩)⟩

theorem family : Family W (Hit s c W) := by
  obtain ⟨z,h⟩ := miss m rev p f
  obtain ⟨a,_,_⟩ := p.two
  exact families listing (meetSearch comparison W) (check p.recognize W)
    (safe h) (fun _ => meetsData f a)

theorem free (a : α) (h : ∀ i j, Cover.power s.step i a = Cover.power s.step j a → i = j) :
    Family W (fun X => Hit s c W X ∨ Repeats W X) := by
  have u : ¬Repeats W (copy s c a) := by
    rintro ⟨i,j,e⟩
    have v := h i (i+(j+1)) ((Cover.eq m).mp
      ((follows a f i).symm.trans (e.trans (follows a f _))))
    omega
  obtain ⟨_,d⟩ := miss m rev p f
  have search := check p.recognize W
  have repTest := repeatSearch comparison W
  obtain ⟨_,_,r,q⟩ := Histories.avoid listing search repTest (safe d) (safeRepeat u)
  exact families listing (meetSearch comparison W) (search.union repTest)
    (fun i x e b => b.elim (safe r i x e) (safeRepeat q i x e))
    (fun _ g => .inl (meetsData f a g))

end FrontierResearch.RepresentedActions.Paths
