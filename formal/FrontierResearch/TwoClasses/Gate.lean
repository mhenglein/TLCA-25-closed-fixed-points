import FrontierResearch.TwoClasses.Range

/-! The second classifier enters only through Links. The first needs the
    explicit syntax of Stages.classifier and the exclusion of its A₀ tags
    from the list. The existence of the two partitions is outside Lean. -/
namespace FrontierResearch.TwoClasses.Gate
open Return Range
open T Slots Recurrence WeakHead
open Injective (box boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {X Y R J : Closed} {s : Stages.Data}

def tag0 (x : T A) := box (box x (BohmSeed.tag 0)) (BohmSeed.tag 2)
def tagAt (i : Nat) (h x : T A) := box (box h x) (BohmSeed.tag i)
def image (j k h x : T A) := box (j ·ₗ tag0 x) (k ·ₗ tagAt 2 h x)
def gateBody (j k h : T A) :=
  lam (image (ren some j) (ren some k) (ren some h) (var none))
def gateHalf (j k : T A) :=
  lam (gateBody (ren some j) (ren some k) (var none ·ₗ var none))
def gate (j k : T A) := gateHalf j k ·ₗ gateHalf j k

def companion (j k : T A) := lam (box
  (ren some j ·ₗ tag0 (L ·ₗ var none))
  (ren some k ·ₗ tagAt 3 (ren some (gate j k)) (var none)))

theorem imageSub (ρ : A → T B) (j k h x : T A) :
    sub ρ (image j k h x) = image (sub ρ j) (sub ρ k) (sub ρ h) (sub ρ x) := by
  simp only [image,subBox,sub,tag0,tagAt,BohmSeed.tagSub]

theorem bodySub (ρ : A → T B) (j k h : T A) :
    sub ρ (gateBody j k h) = gateBody (sub ρ j) (sub ρ k) (sub ρ h) := by
  simp only [gateBody,sub,imageSub,BohmSeed.shift]; rfl

theorem headOne (j k : Closed) : WeakHead.Head (gate j k) (gateBody j k (gate j k)) := by
  apply Stages.fire
  rw [bodySub,cancel,cancel]; rfl

theorem headTwo (j k X : Closed) :
    WeakHead.Head (gateBody j k (gate j k) ·ₗ X) (image j k (gate j k) X) := by
  apply Stages.fire
  rw [imageSub,cancel,cancel,cancel]; rfl

theorem gateApply (j k X : Closed) :
    Beta (gate j k ·ₗ X) (image j k (gate j k) X) :=
  (Beta.app (headOne j k).par.sound .refl).trans (headTwo j k X).par.sound

theorem gateBoxed (j k : Closed) : Boxed (gate j k) :=
  fun X => ⟨_,_,gateApply j k X⟩

theorem companionApply (j k X : Closed) : Beta (companion j k ·ₗ X)
    (box (j ·ₗ tag0 (L ·ₗ X)) (k ·ₗ tagAt 3 (gate j k) X)) := by
  apply Beta.trans Beta.root
  simp only [subBox,sub,cancel,tag0,tagAt,BohmSeed.tagSub]
  exact .refl

/-- Only the indicated links on concrete inputs are needed. -/
def Links (k h : Closed) : Prop :=
  ∀ a b, Beta (k ·ₗ tagAt 3 h (showPair h a b)) (k ·ₗ tagAt 2 h (showPair h b a))

theorem returnsGate {j k : Closed} (links : Links k (gate j k)) :
    Returns (gate j k) (companion j k) := by
  intro a b
  refine (companionApply j k _).trans (Beta.trans ?_ (gateApply j k _).symm)
  exact boxCongr (.app .refl (boxCongr (boxCongr (exchange _ _ _) .refl) .refl)) (links a b)

def Pending (X R : Closed) := ∃ f t, R = f ·ₗ t ∧ Red X t

theorem pending {f : Closed} (e : Below (f ·ₗ X) R) : Pending X R := by
  cases e with | app _ r => exact ⟨_,_,rfl,r⟩

theorem pendingSmaller (l : Pending X R) (r : Pending Y R) : Shorten.Smaller X Y R := by
  obtain ⟨_,_,rfl,i⟩ := l
  obtain ⟨_,_,e,j⟩ := r
  obtain ⟨rfl,rfl⟩ := app.inj e
  exact ⟨_,i,j,by rw [nodes]; omega⟩

theorem mixed {b : T (Option Empty)} (l : Pending X R) (r : Red (lam b) R) : False := by
  obtain ⟨_,_,rfl,_⟩ := l
  obtain ⟨_,e,_⟩ := Shorten.binder r
  cases e

theorem classifierCases (e : Red (Stages.classifier s ·ₗ X) R) :
    Pending X R ∨ Red (Shorten.out (Stages.body s) X) R := by
  have a : WeakHead.Head (Stages.classifier s ·ₗ X) (Shorten.out (Stages.body s) X) := .root
  exact (Shorten.expose a e).imp pending id

theorem classifierSmaller (off : ¬ Stages.Listed s X)
    (l : Red (Stages.classifier s ·ₗ X) R) (r : Red (Stages.classifier s ·ₗ Y) R) :
    Shorten.Smaller X Y R := by
  rcases classifierCases l with i | i <;> rcases classifierCases r with j | j
  · exact pendingSmaller i j
  · exact (mixed i j).elim
  · exact (mixed j i).elim
  · exact Payload.shorten off i j

theorem gateCases {j k : Closed} (e : Red (gate j k ·ₗ X) R) :
    Pending X R ∨ Red (image j k (gate j k) X) R := by
  rcases Shorten.expose (.left (headOne j k)) e with p | r
  · exact .inl (pending p)
  exact (Shorten.expose (headTwo j k X) r).imp pending id

def Off (s : Stages.Data) := ∀ X : Closed, ¬ Stages.Listed s (tag0 X)

theorem gateReads (s : Stages.Data) (k : Closed) (off : Off s) :
    Reads (gate (Stages.classifier s) k) := by
  intro a b c d R l r
  rcases gateCases l with i | i <;> rcases gateCases r with j | j
  · obtain ⟨_,u,v,h⟩ := pendingSmaller i j
    obtain ⟨_,p,q,t⟩ := encSmaller u v
    exact ⟨_,p,q,Nat.lt_trans t h⟩
  · exact (mixed i j).elim
  · exact (mixed j i).elim
  · obtain ⟨_,u,v,h⟩ := boxSmaller i j
    obtain ⟨_,p,q,t⟩ := classifierSmaller (off _) u v
    obtain ⟨_,f,g,m⟩ := boxSmaller p q
    obtain ⟨_,x,y,n⟩ := boxSmaller f g
    obtain ⟨_,l',r',z⟩ := encSmaller x y
    exact ⟨_,l',r',by omega⟩

def candidate (s : Stages.Data) (k : Closed) :=
  Projection.after (retract (gate (Stages.classifier s) k) (companion (Stages.classifier s) k))

theorem gateInfinite (off : Off s) (links : Links J (gate (Stages.classifier s) J)) :
    Infinite (candidate s J) :=
  many (returnsGate links) (gateReads _ _ off) (gateBoxed _ _)

theorem gateFixed (off : Off s) (links : Links J (gate (Stages.classifier s) J)) (X : Closed) :
    Fixed (candidate s J) X ↔ ∃ a, Beta X (showPair (gate (Stages.classifier s) J) a a) :=
  allFixed (returnsGate links) (gateReads _ _ off) X

/-- Control with an actual finite list program. This is a different list
    from the partition construction. No existence premise is used. -/
def control : Stages.Data := ⟨const ident,ident,ident,ident⟩

theorem controlOff : Off control := by
  intro X h
  have bad : ¬ Beta (tag0 X) ident := by
    intro e
    obtain ⟨_,l,r⟩ := churchRosser.mp e
    have t : Rigid ident := rigidLam (by intro _ k; cases k; rfl)
    cases t.eq r
    obtain ⟨_,w,d⟩ := Shorten.binder l
    cases lam.inj w
    obtain ⟨_,_,j,_,_⟩ := Payload.aRed d
    cases j
  obtain ⟨k,e | e⟩ := h <;> exact bad (e.trans (constApply _ _))

theorem controlInfinite : Infinite (candidate control (const ident)) := by
  apply gateInfinite controlOff
  intro a b
  exact (constApply _ _).trans (constApply _ _).symm

/-- The endpoint assumption cannot be supplied for an erasing constant. -/
theorem constantFails : ¬ Reads (const ident) := by
  intro r
  have p (x : Closed) : Red (const ident ·ₗ enc x ident) ident :=
    .step (.root (.refl _) (.refl _)) .refl
  obtain ⟨_,l,g,_⟩ := r _ _ _ _ _ (p (witness 0)) (p (witness 1))
  exact Nat.zero_ne_one (witnessDistinct _ _ (l.sound.trans g.sound.symm))

end FrontierResearch.TwoClasses.Gate
