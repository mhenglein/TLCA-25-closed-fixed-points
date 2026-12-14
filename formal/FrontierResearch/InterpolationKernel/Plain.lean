import FrontierResearch.InterpolationKernel.Limit

/-! An unconditional control. Lift an arbitrary closed operator to settling
stages with exactly its fixed classes, transported along a fixed injection. -/
namespace FrontierResearch.InterpolationKernel.Plain
open T Projection Gate FiniteInterpolation Thin Sequence Print Read Matrix Diagonal
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box subBox boxCongr project snd sndBox)
open ZeroReturn.Sequence (prog)

def pack (x : Closed) := box ident x

theorem reflects : Embeds pack :=
  ⟨fun b => boxCongr .refl b,fun h => (project h).2⟩

def start : Closed := const (const Factor.K)
def enter (H x z : Closed) := pack (x ·ₗ start ·ₗ (H ·ₗ snd x) ·ₗ const z)
def stage (H t : Closed) : Closed :=
  lam (box (ren some ident) (var none ·ₗ ren some start ·ₗ (ren some H ·ₗ snd (var none)) ·ₗ
    const (ren some t ·ₗ var none)))

theorem apply (H t x : Closed) : Beta (stage H t ·ₗ x) (enter H x (t ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [subBox,cancel]
  simp only [const,enter,pack,snd,sub,cancel,Head.shift,plug,Factor.I]
  exact .refl

theorem copied (H t x : Closed) : Beta (stage H t ·ₗ put x) (pack (t ·ₗ put x)) :=
  (apply _ _ _).trans (reflects.carry ((get _ _ _ _).trans (constApply _ _)))

theorem choose (x : Closed) : Beta (pack x ·ₗ start) Factor.K := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)

theorem action (H t x : Closed) : Beta (stage H t ·ₗ pack x) (pack (H ·ₗ x)) := by
  apply (apply _ _ _).trans
  apply reflects.carry
  apply (Beta.app (Beta.app (choose x) (.app .refl (sndBox _ _))) .refl).trans
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem image (H t x : Closed) : ∃ y, Beta (stage H t ·ₗ x) (pack y) :=
  ⟨_,apply _ _ _⟩

theorem fixed (H t X : Closed) : Fixed (stage H t) X ↔
    ∃ x, Beta X (pack x) ∧ Fixed H x := by
  constructor
  · intro e
    obtain ⟨x,b⟩ := image H t X
    have u := e.symm.trans b
    exact ⟨_,u,reflects.reflect ((action _ _ _).symm.trans ((Beta.app .refl u.symm).trans b))⟩
  rintro ⟨x,b,f⟩
  exact (Beta.app .refl b).trans ((action _ _ _).trans ((reflects.carry f).trans b.symm))

theorem liftCount (h : Exactly (Fixed H) n) (t : Closed) :
    Exactly (Fixed (stage H t)) n := by
  obtain ⟨p,r,b⟩ := h
  refine ⟨fun i => pack (p i),fun i j e => r i j (reflects.reflect e),fun X => ?_⟩
  rw [fixed]
  constructor
  · rintro ⟨x,v,s⟩
    obtain ⟨i,e⟩ := (b x).mp s
    exact ⟨i,v.trans (reflects.carry e)⟩
  rintro ⟨i,v⟩
  exact ⟨_,v,(b _).mpr ⟨i,.refl⟩⟩

variable {m : Stages.Data}

def maps (m : Stages.Data) (H : Closed) (i : Nat) :=
  stage H (Gate.quote m (grid (approx m pack i) i))

def Bound (q : Nat → Closed) := ∀ i x,
    Often (fun j => Beta (q j ·ₗ put x) (prog i ·ₗ put x)) → ∃ k < i, Beta (prog k) (put x)

theorem avoids (b : Bound q) (H : Closed) :
    ∃ x, ¬ Often (fun j => Beta (q j ·ₗ put x) (H ·ₗ put x)) := by
  obtain ⟨i,e⟩ := listed H
  obtain ⟨j,d⟩ := finite (T := fun k j => ¬ Beta (prog k) (put (witness j)))
    (List.range i) (fun k _ => Bounds.fresh _)
  refine ⟨witness j,fun a => ?_⟩
  have g : Often fun k => Beta (q k ·ₗ put (witness j)) (prog i ·ₗ put (witness j)) := by
    intro n
    obtain ⟨k,c,h⟩ := a n
    exact ⟨_,c,h.trans (.app e.symm .refl)⟩
  obtain ⟨k,t,v⟩ := b i (witness j) g
  exact d j (Nat.le_refl _) k (List.mem_range.mpr t) v

theorem answers (w : Prints m) (p : Earliest X k) :
    Late fun i => Beta (Gate.quote m (grid (approx m pack i) i) ·ₗ X)
      (tag m X (grid (answer m pack) k)) := by
  obtain ⟨u,h⟩ := stabilizes w p (converges m pack)
  exact ⟨u,fun i b => (quoteAt _ _ _).trans (h i b)⟩

theorem all (w : Prints m) (H : Closed) : Settles (maps m H) ∧ Bound (maps m H) := by
  constructor
  · intro x
    obtain ⟨k,e⟩ := existsEarliest x
    obtain ⟨u,h⟩ := answers w e
    refine ⟨enter H x (tag m x (grid (answer m pack) k)),u,fun i b => ?_⟩
    exact (apply _ _ _).trans (reflects.carry (.app .refl (.lam (Factor.weaken (h i b) some))))
  intro i x o
  obtain ⟨k,p⟩ := existsEarliest (put x)
  refine ⟨k,Nat.lt_of_not_ge fun a => ?_,p.1⟩
  obtain ⟨u,h⟩ := answers w p
  obtain ⟨j,b,e⟩ := o u
  exact rejects m pack w reflects p a (e.symm.trans
    ((copied _ _ _).trans (reflects.carry (h j b))))

theorem control (H : Closed) :
    ∃ q, Settles q ∧ Bound q ∧ (∀ i x, ∃ y, Beta (q i ·ₗ x) (pack y)) ∧
      (∀ i x, Beta (q i ·ₗ pack x) (pack (H ·ₗ x))) ∧
      (∀ i X, Fixed (q i) X ↔ ∃ x, Beta X (pack x) ∧ Fixed H x) ∧
      (∀ n, Exactly (Fixed H) n → ∀ i, Exactly (Fixed (q i)) n) := by
  obtain ⟨m,w⟩ := Print.build
  have a := all w H
  exact ⟨_,a.1,a.2,fun i => image _ _,fun i => action _ _,fun i => fixed _ _,
    fun _ h i => liftCount h _⟩

theorem returns :
    ∃ q, Settles q ∧ Bound q ∧ (∀ i x, ∃ y, Beta (q i ·ₗ x) (pack y)) ∧
      (∀ i x, Fixed (q i) (pack x)) := by
  obtain ⟨q,a,b,d,f,_⟩ := control ident
  exact ⟨q,a,b,d,fun i x => (f i x).trans (reflects.carry (identFixed x))⟩

theorem single (u : Closed) :
    ∃ q, Settles q ∧ Bound q ∧ (∀ i x, Beta (q i ·ₗ (q i ·ₗ x)) (pack u)) ∧
      (∀ i X, Fixed (q i) X ↔ Beta X (pack u)) := by
  obtain ⟨q,a,b,d,f,g,_⟩ := control (const u)
  refine ⟨q,a,b,?_,?_⟩
  · intro i x
    obtain ⟨y,e⟩ := d i x
    exact (Beta.app .refl e).trans ((f i y).trans (reflects.carry (constApply _ _)))
  intro i X
  rw [g]
  constructor
  · rintro ⟨x,e,h⟩
    exact e.trans (reflects.carry (h.symm.trans (constApply _ _)))
  exact fun e => ⟨_,e,constApply _ _⟩

end FrontierResearch.InterpolationKernel.Plain
