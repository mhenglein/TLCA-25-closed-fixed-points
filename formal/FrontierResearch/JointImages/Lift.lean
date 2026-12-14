import FrontierResearch.JointImages.Test

/-! Two differently tagged copies of the identity lift.
    Only the checked one-block classifier is used. -/
namespace FrontierResearch.JointImages.Lift
open T Block Test
open Injective (box fst fstBox project boxCongr subBox OneToOne lift
  unfoldLift back backPeriod)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {C t u x y a b v : Closed}

def tagged (C t : T α) := lam (ren some C ·ₗ box (ren some t) (var none))
def op (C t : Closed) := lift (tagged C t) ident
def mark (C : Closed) := C ·ₗ raw base ident ident
def showAt (C v : Closed) := box v (mark C)
def Shared (f g z : Closed) := ∃ x y, Beta z (f ·ₗ x) ∧ Beta z (g ·ₗ y)

theorem taggedApp (C t x : Closed) : Beta (tagged C t ·ₗ x) (C ·ₗ box t x) := by
  apply Beta.trans Beta.root
  rw [sub,subBox,cancel,cancel]
  exact .refl

theorem opens (C t x : Closed) :
    Beta (op C t ·ₗ x) (box (fst x) (C ·ₗ raw t (op C t) x)) :=
  (unfoldLift _ _ _).trans (boxCongr (identFixed _) (taggedApp _ _ _))

theorem over (C t v : Closed) : ∃ x, Fixed (op C t) x ∧ Beta (fst x) v :=
  ⟨back (tagged C t) ident 0 v,backPeriod (n := 0) _ (identFixed v),fstBox _ _⟩

theorem many (C t : Closed) : Infinite (op C t) := by
  refine ⟨fun i => back (tagged C t) ident 0 (witness i),
    fun _ => backPeriod (n := 0) _ (identFixed _),?_⟩
  intro i j e
  exact witnessDistinct _ _ (project e).1

theorem inj (h : Exact accept C) (t : Closed) : OneToOne (op C t) := by
  intro x y w
  have e := (project ((opens _ _ _).symm.trans (w.trans (opens _ _ _)))).2
  rcases (h _ _).mp e with d|⟨l,r⟩
  · exact (project (project d).2).2
  have p := ((reads _ _ _).mp l).1
  have q := ((reads _ _ _).mp r).1
  exact p.symm.trans (w.trans q)

theorem display (h : Exact accept C) (d : Fixed (op C t) x) (k : test t x) :
    Beta x (showAt C (fst x)) := by
  have e : Beta (C ·ₗ raw t (op C t) x) (mark C) :=
    (h _ _).mpr (.inr ⟨(reads _ _ _).mpr ⟨d,k⟩,
      (reads _ _ _).mpr ⟨identFixed _,always _⟩⟩)
  exact d.symm.trans ((opens _ _ _).trans (boxCongr .refl e))

theorem present (h : Exact accept C) (v : Closed) :
    Fixed (op C base) (showAt C v) := by
  obtain ⟨x,d,e⟩ := over C base v
  exact (Spectrum.fixedCongr .refl ((display h d (always _)).trans (boxCongr e .refl))).mp d

theorem accepts (h : Exact accept C) (i : Nat) (e : Beta (a ·ₗ v) (b ·ₗ v)) :
    Fixed (op C (tag i a b)) (showAt C v) := by
  obtain ⟨x,d,w⟩ := over C (tag i a b) v
  have k : test (tag i a b) x :=
    (checks _ _ _ _).mpr ((iffOf (.app .refl w) (.app .refl w)).mpr e)
  exact (Spectrum.fixedCongr .refl ((display h d k).trans (boxCongr w .refl))).mp d

def Selected (C a b x : Closed) :=
  ∃ v, Beta (a ·ₗ v) (b ·ₗ v) ∧ Beta x (showAt C v)

theorem crossing (h : Exact accept C)
    (e : Beta (op C base ·ₗ x) (op C (tag 1 a b) ·ₗ y)) :
    Beta x y ∧ Selected C a b x := by
  have w := (project ((opens _ _ _).symm.trans (e.trans (opens _ _ _)))).2
  rcases (h _ _).mp w with d|⟨l,r⟩
  · exact (different a b (project d).1).elim
  have i := ((reads _ _ _).mp l).1
  obtain ⟨j,k⟩ := (reads _ _ _).mp r
  have same := i.symm.trans (e.trans j)
  exact ⟨same,_,(checks _ _ _ _).mp k,same.trans (display h j k)⟩

theorem fixes (h : Exact accept C) (s : Selected C a b x) :
    Fixed (op C base) x ∧ Fixed (op C (tag 1 a b)) x := by
  obtain ⟨v,d,e⟩ := s
  exact ⟨(Spectrum.fixedCongr .refl e).mpr (present h _),
    (Spectrum.fixedCongr .refl e).mpr (accepts h _ d)⟩

theorem shared (h : Exact accept C) (a b x : Closed) :
    Shared (op C base) (op C (tag 1 a b)) x ↔ Selected C a b x := by
  constructor
  · rintro ⟨u,v,l,r⟩
    have w := (crossing h (l.symm.trans r)).2
    have t := l.trans (fixes h w).1
    obtain ⟨z,i,j⟩ := w
    exact ⟨z,i,t.trans j⟩
  intro s
  exact ⟨_,_,(fixes h s).1.symm,(fixes h s).2.symm⟩

theorem common (h : Exact accept C) (a b x : Closed) :
    Fixed (op C base) x ∧ Fixed (op C (tag 1 a b)) x ↔ Selected C a b x :=
  ⟨fun e => (crossing h (e.1.trans e.2.symm)).2,fixes h⟩

def family (C : Closed) :=
  lam (lift (tagged (ren some C) (var none)) Factor.I)

theorem familyApp (C t : Closed) : Beta (family C ·ₗ t) (op C t) := by
  apply Beta.trans Beta.root
  simp only [lift,point,delta,sub,BohmSeed.shift,Injective.builder,Injective.bodySub,
    tagged,subBox,cancel]
  exact .refl

end FrontierResearch.JointImages.Lift
