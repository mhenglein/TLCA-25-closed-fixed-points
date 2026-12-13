import FrontierResearch.Slots
import FrontierResearch.SwapLabels

/-! Exact counts on the range of one closed term.
    The partition premise and the retraction premise are separate. -/
namespace FrontierResearch.Projection
open T Factor Slots SwapLabels
open Injective (box boxCongr fst snd subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
variable {n : Nat} {C X Y R F U V a b : Closed}

def out (C a b : Closed) := enc (label C a b) (label C b a)

def P (C : Closed) : Closed := lam (enc
  (ren some C ·ₗ box (fst (var none)) (snd (var none)))
  (ren some C ·ₗ box (snd (var none)) (fst (var none))))

def InRange (C X : Closed) : Prop := ∃ Y : Closed, Beta X (P C ·ₗ Y)

theorem applyP (C X : Closed) : Beta (P C ·ₗ X) (out C (fst X) (snd X)) := by
  apply Beta.trans Beta.root
  rw [encSub,sub,sub,cancel,subBox,subBox]
  exact .refl

theorem rangeIff : InRange C X ↔ ∃ a b, Beta X (out C a b) := by
  constructor
  · rintro ⟨Y,h⟩
    exact ⟨_,_,h.trans (applyP C Y)⟩
  · rintro ⟨a,b,h⟩
    refine ⟨box a b,h.trans ((applyP _ _).trans ?_).symm⟩
    exact encCongr (.app .refl (boxCongr (fstBox a b) (sndBox a b)))
      (.app .refl (boxCongr (sndBox a b) (fstBox a b)))

theorem InRange.transport (h : InRange C X) (e : Beta Y X) : InRange C Y := by
  obtain ⟨A,g⟩ := h
  exact ⟨A,e.trans g⟩

theorem onRange (C a b : Closed) : InRange C (out C a b) :=
  rangeIff.mpr ⟨a,b,.refl⟩

theorem exchange (h : Beta X (out C a b)) : Beta (L ·ₗ X) (out C b a) :=
  (Beta.app .refl h).trans (swap _ _)

theorem involution (h : InRange C X) : InRange C (L ·ₗ X) ∧ Beta (L ·ₗ (L ·ₗ X)) X := by
  obtain ⟨a,b,e⟩ := rangeIff.mp h
  exact ⟨rangeIff.mpr ⟨_,_,exchange e⟩,(exchange (exchange e)).trans e.symm⟩

theorem fixedIff (h : Beta X (out C a b)) :
    Fixed L X ↔ Beta (label C a b) (label C b a) := by
  constructor
  · intro f
    exact (recover (h.symm.trans (f.symm.trans (exchange h)))).1
  · intro e
    exact (exchange h).trans ((encCongr e.symm e).trans h.symm)

def pointAt (C : Closed) (i : Fin (n + 1)) : Closed := enc (rep C i) (rep C i)

def Exactly (S : Closed → Prop) (k : Nat) : Prop :=
  ∃ f : Fin k → Closed, (∀ i j, Beta (f i) (f j) → i = j) ∧
    ∀ X : Closed, S X ↔ ∃ i, Beta X (f i)

theorem pointAtDistinct (r : Realizes n C) (i j : Fin (n+1))
    (h : Beta (pointAt C i) (pointAt C j)) : i = j :=
  distinct r (recover h).1

theorem restrictedIff (r : Realizes n C) (X : Closed) :
    InRange C X ∧ Fixed L X ↔ ∃ i : Fin (n+1), Beta X (pointAt C i) := by
  constructor
  · rintro ⟨h,f⟩
    obtain ⟨a,b,e⟩ := rangeIff.mp h
    have d := (fixedIff e).mp f
    obtain ⟨i,g⟩ := (symmIff r a b).mp d
    exact ⟨i,e.trans (encCongr g (d.symm.trans g))⟩
  · rintro ⟨i,e⟩
    obtain ⟨a,b,u,v⟩ := occurs r i
    have d : Beta X (out C a b) := e.trans (encCongr u v).symm
    exact ⟨rangeIff.mpr ⟨a,b,d⟩,(fixedIff d).mpr (u.trans v.symm)⟩

theorem restricted (r : Realizes n C) :
    Exactly (fun X => InRange C X ∧ Fixed L X) (n+1) :=
  ⟨pointAt C,pointAtDistinct r,restrictedIff r⟩

theorem zeroBlocks (r : Realizes 0 C) :
    Exactly (fun X => InRange C X ∧ Fixed L X) 1 := restricted r

theorem properCycle (r : Realizes n C) :
    ∃ X, InRange C X ∧ ¬ Fixed L X ∧ Beta (L ·ₗ (L ·ₗ X)) X := by
  obtain ⟨a,b,h⟩ := proper r
  have g := onRange C a b
  exact ⟨_,g,fun p => h ((fixedIff .refl).mp p),(involution g).2⟩

def Retracts (C R : Closed) : Prop :=
  (∀ X, InRange C (R ·ₗ X)) ∧ ∀ X, InRange C X → Fixed R X

def Laws (C U V : Closed) : Prop :=
  (∀ X : Closed, ∃ a b, Beta (U ·ₗ X) (label C a b) ∧ Beta (V ·ₗ X) (label C b a)) ∧
  ∀ a b, Beta (U ·ₗ out C a b) (label C a b)

theorem necessary (h : Retracts C R) : ∃ U V, Laws C U V := by
  obtain ⟨_,_,e⟩ := rangeIff.mp (h.1 omegaTerm)
  obtain ⟨U,V,g⟩ := uniform e
  refine ⟨U,V,?_,?_⟩
  · intro X
    obtain ⟨a,b,t⟩ := rangeIff.mp (h.1 X)
    exact ⟨a,b,recover ((g X).symm.trans t)⟩
  · intro a b
    exact (recover ((g _).symm.trans (h.2 _ (onRange C a b)))).1

def assemble (U V : Closed) : Closed :=
  lam (enc (ren some U ·ₗ var none) (ren some V ·ₗ var none))

theorem assembleApply (U V X : Closed) :
    Beta (assemble U V ·ₗ X) (enc (U ·ₗ X) (V ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [encSub,sub,cancel]
  exact .refl

theorem sufficient (r : Realizes n C) (h : Laws C U V) : Retracts C (assemble U V) := by
  constructor
  · intro X
    obtain ⟨a,b,p,q⟩ := h.1 X
    exact rangeIff.mpr ⟨a,b,(assembleApply U V X).trans (encCongr p q)⟩
  · intro X k
    obtain ⟨a,b,e⟩ := rangeIff.mp k
    obtain ⟨u,v,p,q⟩ := h.1 (out C a b)
    have l := h.2 a b
    have t := q.trans (SwapLabels.reverse r (p.symm.trans l))
    exact (Beta.app .refl e).trans ((assembleApply _ _ _).trans ((encCongr l t).trans e.symm))

theorem criterion (r : Realizes n C) :
    (∃ R, Retracts C R) ↔ ∃ U V, Laws C U V := by
  constructor
  · rintro ⟨_,h⟩
    exact necessary h
  · rintro ⟨_,_,h⟩
    exact ⟨_,sufficient r h⟩

def after (R : Closed) : Closed := lam (L ·ₗ (ren some R ·ₗ var none))

theorem afterApply (R X : Closed) : Beta (after R ·ₗ X) (L ·ₗ (R ·ₗ X)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel]
  exact .refl

theorem afterRange (h : Retracts C R) (X : Closed) : InRange C (after R ·ₗ X) :=
  (involution (h.1 X)).1.transport (afterApply R X)

theorem afterIff (h : Retracts C R) (X : Closed) :
    Fixed (after R) X ↔ InRange C X ∧ Fixed L X := by
  constructor
  · intro g
    have k := (afterRange h X).transport g.symm
    exact ⟨k,(Beta.app .refl (h.2 X k).symm).trans ((afterApply R X).symm.trans g)⟩
  · rintro ⟨k,g⟩
    exact (afterApply R X).trans ((Beta.app .refl (h.2 X k)).trans g)

theorem square (h : Retracts C R) (X : Closed) :
    Beta (after R ·ₗ (after R ·ₗ X)) (R ·ₗ X) :=
  (afterApply _ _).trans ((Beta.app .refl ((h.2 _ (afterRange h X)).trans
    (afterApply R X))).trans (involution (h.1 X)).2)

theorem cube (h : Retracts C R) (X : Closed) :
    Beta (after R ·ₗ (after R ·ₗ (after R ·ₗ X))) (after R ·ₗ X) :=
  (square h _).trans (h.2 _ (afterRange h X))

theorem unrestricted (r : Realizes n C) (h : Retracts C R) :
    Exactly (Fixed (after R)) (n+1) :=
  ⟨pointAt C,pointAtDistinct r,fun X => (afterIff h X).trans (restrictedIff r X)⟩

theorem fromLaws (r : Realizes n C) (h : Laws C U V) :
    ∃ F : Closed, Exactly (Fixed F) (n+1) ∧
      ∀ X : Closed, Beta (F ·ₗ (F ·ₗ (F ·ₗ X))) (F ·ₗ X) :=
  ⟨_,unrestricted r (sufficient r h),cube (sufficient r h)⟩

/-- The infinite tail uses first component 0 and second component above n.
    The latter can never be a selected index or the diagonal. -/
theorem tailEq (r : Realizes n C) {i : Nat} {a b : Closed}
    (h : Beta (out C (witness 0) (witness (n+i+1))) (out C a b)) :
    Beta (witness 0) a ∧ Beta (witness (n+i+1)) b := by
  rcases (r _ _ _ _).mp (recover h).1 with p | p | ⟨j,p,_⟩
  · exact p
  · have e := witnessDistinct _ _ p.1
    exact False.elim (by omega)
  · rcases p with p | p
    · have e := witnessDistinct _ _ p.2
      exact False.elim (by omega)
    · have e := witnessDistinct _ _ p.1
      exact False.elim (by omega)

theorem properFamily (r : Realizes n C) :
    ∃ f : Nat → Closed, (∀ i, InRange C (f i) ∧ Beta (L ·ₗ (L ·ₗ f i)) (f i)) ∧
      (∀ i j, Beta (f i) (f j) → i = j) ∧ (∀ i j, ¬ Beta (f i) (L ·ₗ f j)) := by
  refine ⟨fun i => out C (witness 0) (witness (n+i+1)),fun i => ?_,?_,?_⟩
  · exact ⟨onRange _ _ _,(involution (onRange _ _ _)).2⟩
  · intro i j h
    have d := witnessDistinct _ _ (tailEq r h).2
    omega
  · intro i j h
    have d := witnessDistinct _ _ (tailEq r (h.trans (swap _ _))).1
    omega

/-- Both laws alone can hold with no separation of the labels. -/
theorem constantLaws (A : Closed) : Laws (const A) (const A) (const A) := by
  have e : ∀ X a b : Closed, Beta (const A ·ₗ X) (label (const A) a b) :=
    fun X a b => (constApply _ _).trans (constApply _ _).symm
  exact ⟨fun X => ⟨ident,ident,e X _ _,e X _ _⟩,fun _ _ => e _ _ _⟩

theorem noConstant (n : Nat) (A : Closed) : ¬ Realizes n (const A) := by
  intro r
  obtain ⟨a,b,h⟩ := proper r
  exact h ((constApply _ _).trans (constApply _ _).symm)

end FrontierResearch.Projection
