import FrontierResearch.Injective

/-! One extra preimage at each selected fixed class. We reuse the feedback
    construction for arbitrary second coordinates. The partition theorem
    enters only through the explicit hypothesis 'Realizes a C'. -/
namespace FrontierResearch.Anchors
open T Factor Injective
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {F G H X Y Z W C : Closed} {n k : Nat} {a z : Fin n → Closed}

def evaluator : T A := lam (var none ·ₗ J ·ₗ S ·ₗ K ·ₗ I)
def anchor (Z : Closed) : Closed := lam (lam (var none ·ₗ dataTerm (compile Z)))
def view (X : Closed) : Closed := fst X ·ₗ evaluator

theorem viewCongr (h : Beta X Y) : Beta (view X) (view Y) :=
  .app (.app h .refl) .refl

theorem anchorNormal (Z : Closed) : normal (anchor Z) = true := by
  change (true && normal (fold _ _ _ _ _)) = true
  rw [foldNormal]
  rfl

theorem ignores (Z U : Closed) :
    Beta (anchor Z ·ₗ U) (lam (var none ·ₗ dataTerm (compile Z))) := by
  apply Beta.trans Beta.root
  simp only [sub,dataTerm,subFold,up]
  exact .refl

theorem viewAnchor (Z : Closed) : Beta (view (anchor Z)) Z := by
  apply Beta.trans (Beta.app (ignores _ _) .refl)
  apply Beta.trans Beta.root
  simp only [sub,dataTerm,subFold,up]
  apply Beta.trans Beta.root
  exact (decode _).trans (compileSound _)

theorem outsideBox (Z X Y : Closed) : ¬ Beta (anchor Z) (box X Y) := by
  intro h
  have aux (u : Closed) : Beta (lam (var none ·ₗ dataTerm (compile Z))) u := by
    apply Beta.trans (ignores _ (const (const u))).symm
    apply Beta.trans (Beta.app h .refl)
    apply Beta.trans Beta.root
    rw [sub,sub,cancel,cancel]
    exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)
  cases witnessDistinct 0 1 ((aux _).symm.trans (aux _))

def delay (F : Closed) : Closed :=
  lam (const (ren some F ·ₗ (var none ·ₗ evaluator)))

theorem constCongr (h : Beta X Y) : Beta (const X) (const Y) :=
  .lam (weaken h some)

theorem delayApp (F X : Closed) :
    Beta (delay F ·ₗ X) (const (F ·ₗ (X ·ₗ evaluator))) := by
  apply Beta.trans Beta.root
  rw [const,sub,BohmSeed.shift,sub,cancel]
  exact .refl

def action (C F : Closed) : Closed := lift C (delay F)

theorem step (C F X : Closed) :
    Beta (action C F ·ₗ X) (box (const (F ·ₗ view X)) (C ·ₗ box (action C F) X)) :=
  (unfoldLift _ _ _).trans (boxCongr (delayApp _ _) .refl)

theorem outside (Z C F X : Closed) : ¬ Beta (anchor Z) (action C F ·ₗ X) :=
  fun h => outsideBox _ _ _ (h.trans (step _ _ _))

theorem projected (C F X : Closed) (k : Nat) :
    Beta (view (it (action C F) k X)) (it F k (view X)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    apply Beta.trans (viewCongr (step _ _ _))
    apply Beta.trans (Beta.app (fstBox _ _) .refl)
    exact (constApply _ _).trans (.app .refl ih)

theorem delayed (F Z : Closed) (k : Nat) :
    Beta (it (delay F) k (const Z)) (const (it F k Z)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    apply Beta.trans (Beta.app .refl ih)
    exact (delayApp _ _).trans (constCongr (.app .refl (constApply _ _)))

theorem returnView (h : Beta (it (action C F) (k+1) X) X) :
    Beta (it F (k+1) (view X)) (view X) :=
  (projected C F X _).symm.trans (viewCongr h)

theorem returnBack (C : Closed) (h : Beta (it F (k+1) Z) Z) :
    Beta (it (action C F) (k+1) (back C (delay F) k (const Z))) (back C (delay F) k (const Z)) :=
  backPeriod C ((delayed _ _ _).trans (constCongr h))

theorem viewBack (C F : Closed) (k : Nat) (Z : Closed) :
    Beta (view (back C (delay F) k (const Z))) Z :=
  (Beta.app (fstBox _ _) .refl).trans (constApply _ _)

/-- Membership in the larger domain used to form blocks. -/
def selected (a : Fin n → Closed) (G X : Closed) : Prop :=
  Periodic G X ∨ ∃ i, Beta X (a i)

theorem selectedCongr (h : Beta F G) (e : Beta X Y) :
    selected a F X → selected a G Y
  | .inl p => .inl (periodicCongr h e p)
  | .inr ⟨i,d⟩ => .inr ⟨i,e.symm.trans d⟩

def fiber (a : Fin n → Closed) (G Z t : Closed) : Prop :=
  ∃ x, Beta t (box G x) ∧ selected a G x ∧ Beta (view x) Z

theorem saturatedFiber (u : fiber a G Z X) (e : Beta X Y) : fiber a G Z Y := by
  obtain ⟨x,h,p,b⟩ := u
  exact ⟨x,e.symm.trans h,p,b⟩

theorem fiberBox : fiber a G Z (box F X) ↔
    Beta F G ∧ selected a F X ∧ Beta (view X) Z := by
  constructor
  · rintro ⟨x,e,p,d⟩
    obtain ⟨b,c⟩ := project e
    exact ⟨b,selectedCongr b.symm c.symm p,(viewCongr c).trans d⟩
  · rintro ⟨b,p,d⟩
    exact ⟨X,boxCongr b .refl,selectedCongr b .refl p,d⟩

theorem subsetFiber (u : fiber a F Z X) (v : fiber a G W X) (w : fiber a F Z Y) :
    fiber a G W Y := by
  obtain ⟨x,h,_,d⟩ := u
  obtain ⟨e,_,k⟩ := fiberBox.mp (saturatedFiber v h)
  obtain ⟨y,c,p,r⟩ := w
  exact ⟨y,c.trans (boxCongr e .refl),selectedCongr e .refl p,r.trans (d.symm.trans k)⟩

theorem overlap (u : fiber a F Z X) (v : fiber a G W X) (t : Closed) :
    fiber a F Z t ↔ fiber a G W t := ⟨subsetFiber u v,subsetFiber v u⟩

/-- The precise external partition-realization hypothesis. -/
def Realizes (a : Fin n → Closed) (C : Closed) : Prop := ∀ M N : Closed,
  Beta (C ·ₗ M) (C ·ₗ N) ↔ Beta M N ∨ ∃ G Z, fiber a G Z M ∧ fiber a G Z N

theorem imageEq (r : Realizes a C) (F X Y : Closed) :
    Beta (action C F ·ₗ X) (action C F ·ₗ Y) ↔ Beta X Y ∨
      (selected a (action C F) X ∧ selected a (action C F) Y ∧ Beta (view X) (view Y)) := by
  constructor
  · intro h
    have e := (project ((step _ _ _).symm.trans (h.trans (step _ _ _)))).2
    rcases (r _ _).mp e with d | ⟨g,z,b,c⟩
    · exact .inl (project d).2
    obtain ⟨_,p,u⟩ := fiberBox.mp b
    obtain ⟨_,q,v⟩ := fiberBox.mp c
    exact .inr ⟨p,q,u.trans v.symm⟩
  · rintro (e | ⟨p,q,d⟩)
    · exact .app .refl e
    apply Beta.trans (step _ _ _)
    refine Beta.trans (boxCongr (constCongr (.app .refl d)) ?_) (step _ _ _).symm
    exact (r _ _).mpr (.inr ⟨_,_,fiberBox.mpr ⟨.refl,p,d⟩,fiberBox.mpr ⟨.refl,q,.refl⟩⟩)

theorem reflectView (r : Realizes a C) (p : Periodic (action C F) X)
    (q : Periodic (action C F) Y) (d : Beta (view X) (view Y)) : Beta X Y :=
  cancelPeriodic p q ((imageEq r _ _ _).mpr (.inr ⟨.inl p,.inl q,d⟩))

theorem liftUnique (r : Realizes a C) (h : Beta (it F (k+1) Z) Z) :
    ∃ X, Beta (it (action C F) (k+1) X) X ∧ Beta (view X) Z ∧
      ∀ Y, Periodic (action C F) Y → Beta (view Y) Z → Beta Y X :=
  ⟨_,returnBack C h,viewBack _ _ _ _,
   fun _ p d => reflectView r p ⟨k,returnBack C h⟩ (d.trans (viewBack _ _ _ _).symm)⟩

theorem periods (r : Realizes a C) (p : Periodic (action C F) X) (k : Nat) :
    Beta (it (action C F) (k+1) X) X ↔ Beta (it F (k+1) (view X)) (view X) := by
  refine ⟨returnView,fun h => ?_⟩
  obtain ⟨y,d,_,u⟩ := liftUnique r h
  have e := u X p .refl
  exact (itCongr .refl _ e).trans (d.trans e.symm)

def iso (r : Realizes a C) (F : Closed) : Iso (Classes F) (Classes (action C F)) where
  toFun := classMap (fun Z => back C (delay F) 0 (const Z))
    (fun h => returnBack (k := 0) C h) (fun e => backCongr _ _ (constCongr e))
  fromFun := classMap view (fun h => returnView (k := 0) h) viewCongr
  left := by
    intro x
    obtain ⟨⟨u,_⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (viewBack _ _ _ _)
  right := by
    intro x
    obtain ⟨⟨u,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (reflectView r
      ⟨0,returnBack C (returnView (k := 0) h)⟩ ⟨0,h⟩ (viewBack _ _ _ _))

def marks (z : Fin n → Closed) (i : Fin n) := anchor (z i)
def hit (C F : Closed) (z : Fin n → Closed) (i : Fin n) := action C F ·ₗ marks z i

theorem viewHit (F C : Closed) (i : Fin n) (h : Fixed F (z i)) :
    Beta (view (hit C F z i)) (z i) :=
  (projected C F (marks z i) 1).trans ((Beta.app .refl (viewAnchor _)).trans h)

theorem hitsFixed (r : Realizes (marks z) C) (i : Fin n) (h : Fixed F (z i)) :
    Fixed (action C F) (hit C F z i) := by
  obtain ⟨x,d,e,_⟩ := liftUnique (k := 0) r h
  have p : Beta (hit C F z i) x :=
    ((imageEq r F _ _).mpr (.inr
      ⟨.inr ⟨i,.refl⟩,.inl ⟨0,d⟩,(viewAnchor _).trans e.symm⟩)).trans d
  exact (Beta.app .refl p).trans (d.trans p.symm)

theorem hitInj (hz : ∀ i, Fixed F (z i)) (sep : ∀ i j, Beta (z i) (z j) → i = j)
    (i j : Fin n) (e : Beta (hit C F z i) (hit C F z j)) : i = j :=
  sep i j ((viewHit _ _ _ (hz i)).symm.trans ((viewCongr e).trans (viewHit _ _ _ (hz j))))

theorem periodicMatching (r : Realizes (marks z) C) (hz : ∀ i, Fixed F (z i))
    (i : Fin n) (p : Periodic (action C F) X) (e : Beta (view X) (z i)) :
    Beta X (hit C F z i) :=
  reflectView r p ⟨0,hitsFixed r i (hz i)⟩ (e.trans (viewHit _ _ _ (hz i)).symm)

/-- All collisions, on arbitrary closed inputs. -/
theorem exactPairs (r : Realizes (marks z) C) (hz : ∀ i, Fixed F (z i))
    (sep : ∀ i j, Beta (z i) (z j) → i = j) (X Y : Closed) :
    Beta (action C F ·ₗ X) (action C F ·ₗ Y) ↔ Beta X Y ∨ ∃ i,
      (Beta X (marks z i) ∧ Beta Y (hit C F z i)) ∨
      (Beta X (hit C F z i) ∧ Beta Y (marks z i)) := by
  constructor
  · intro h
    rcases (imageEq r _ _ _).mp h with e | ⟨px,py,d⟩
    · exact .inl e
    rcases px with p | ⟨i,u⟩ <;> rcases py with q | ⟨j,v⟩
    · exact .inl (cancelPeriodic p q h)
    · exact .inr ⟨j,.inr ⟨periodicMatching r hz j p
        (d.trans ((viewCongr v).trans (viewAnchor _))),v⟩⟩
    · exact .inr ⟨i,.inl ⟨u,periodicMatching r hz i q
        (d.symm.trans ((viewCongr u).trans (viewAnchor _)))⟩⟩
    · have b : i = j := hitInj hz sep i j
        ((Beta.app .refl u.symm).trans (h.trans (.app .refl v)))
      subst j
      exact .inl (u.trans v.symm)
  · rintro (e | ⟨i,⟨u,v⟩ | ⟨u,v⟩⟩)
    · exact .app .refl e
    · exact (Beta.app .refl u).trans ((hitsFixed r i (hz i)).symm.trans (.app .refl v.symm))
    · exact (Beta.app .refl u).trans ((hitsFixed r i (hz i)).trans (.app .refl v.symm))

theorem allPeriodic (r : Realizes (marks z) C) (hz : ∀ i, Fixed F (z i)) :
    (∀ Y, Periodic F Y → ∃ i, Beta Y (z i)) ↔
    (∀ X, Periodic (action C F) X → ∃ i, Beta X (hit C F z i)) := by
  constructor
  · intro h x p
    obtain ⟨k,t⟩ := p
    obtain ⟨i,d⟩ := h _ ⟨k,returnView t⟩
    exact ⟨i,periodicMatching r hz i ⟨k,t⟩ d⟩
  · rintro h y ⟨k,t⟩
    obtain ⟨x,b,d,_⟩ := liftUnique r t
    obtain ⟨i,e⟩ := h x ⟨k,b⟩
    exact ⟨i,d.symm.trans ((viewCongr e).trans (viewHit _ _ _ (hz i)))⟩

/-! Controls. The singleton returns to itself. The lifted swap still has
    a proper two-cycle. Neither fact uses an external existence axiom. -/
theorem constantOrbit (Z Y : Closed) (p : Periodic (const Z) Y) : Beta Y Z := by
  obtain ⟨k,h⟩ := p
  exact h.symm.trans (constApply _ _)

theorem singleton (Z : Closed) (r : Realizes (marks (fun _ : Fin 1 => Z)) C) :
    ∀ X, Periodic (action C (const Z)) X →
      Beta X (action C (const Z) ·ₗ anchor Z) := by
  intro x p
  obtain ⟨i,h⟩ := (allPeriodic r (F := const Z) (fun _ => constApply _ _)).mp
    (fun y q => ⟨0,constantOrbit Z y q⟩) x p
  exact h

theorem swapSurvives (C : Closed) :
    ∃ X, Beta (it (action C swap) 2 X) X ∧ ¬ Fixed (action C swap) X := by
  obtain ⟨x,p,b⟩ := twoCycle
  refine ⟨_,returnBack (k := 1) C p,fun f => b ?_⟩
  exact (Beta.app .refl (viewBack _ _ _ _).symm).trans
    ((returnView (k := 0) f).trans (viewBack _ _ _ _))

theorem noConstRealizer (a : Fin n → Closed) (W : Closed) : ¬ Realizes a (const W) := by
  intro r
  have e : Beta (const W ·ₗ box ident (anchor (witness 0)))
      (const W ·ₗ box ident (anchor (witness 1))) :=
    (constApply _ _).trans (constApply _ _).symm
  have d : Beta (view (anchor (witness 0))) (view (anchor (witness 1))) := by
    rcases (r _ _).mp e with h | ⟨g,z,u,v⟩
    · exact viewCongr (project h).2
    exact (fiberBox.mp u).2.2.trans (fiberBox.mp v).2.2.symm
  cases witnessDistinct 0 1 ((viewAnchor _).symm.trans (d.trans (viewAnchor _)))

end FrontierResearch.Anchors
