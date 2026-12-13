import FrontierResearch.PairedReturn.Laws

/-! Two changed coordinates. This control satisfies the reversal and
    every prescribed value, but still has infinitely many fixed classes.
    The constant control satisfies the range condition and just one probe. -/
namespace FrontierResearch.PairedReturn.Controls
open T Slots Obstruction Laws
open TwoClasses.Return TwoClasses.Range TwoClasses.Gate TwoClasses.Data
open Injective (box project)
open Stages (classifier)
local infixl:70 " ·ₗ " => T.app
variable {s : Stages.Data} {H K X Y : Closed} {n i j : Nat}

def pre (H G : Closed) : Closed := lam (ren some H ·ₗ (ren some G ·ₗ var none))

theorem preApply (H G X : Closed) : Beta (pre H G ·ₗ X) (H ·ₗ (G ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel]
  exact .refl

theorem exchangeReturn (H : Closed) : Returns H (pre H L) :=
  fun _ _ => (preApply _ _ _).trans (.app .refl (exchange _ _ _))

def big (H : Closed) := retract H (pre H L)
def left (H : Closed) := pre H (big H)
def right (H : Closed) := pre (pre H L) (big H)
def run (H : Closed) := put H (left H) (right H)

theorem runAll (H X : Closed) :
    Beta (run H ·ₗ X) (big H ·ₗ X) ∧ Reversal H (left H) (right H) X := by
  have d := retractApply H (pre H L) X
  have l := (preApply H (big H) X).trans (.app .refl d)
  have r := (preApply (pre H L) (big H) X).trans
    ((Beta.app .refl d).trans (exchangeReturn H _ _))
  have a := returnAt l r
  exact ⟨a.1.trans d.symm,a.2⟩

theorem runData (H a b : Closed) :
    Beta (left H ·ₗ showPair H a b) (H ·ₗ showPair H a b) ∧
    Beta (right H ·ₗ showPair H a b) (H ·ₗ showPair H b a) := by
  have f := retractFix (exchangeReturn H) a b
  exact ⟨(preApply _ _ _).trans (.app .refl f),
    (preApply _ _ _).trans ((Beta.app .refl f).trans (exchangeReturn H a b))⟩

theorem distinctTest (H : Closed) : ¬ Beta (big H ·ₗ Obstruction.test) Obstruction.test := by
  intro h
  have e := Slots.recover ((retractApply H (pre H L) _).symm.trans h)
  obtain ⟨_,l,r⟩ := churchRosser.mp e.1
  have t : Rigid ident := Factor.normalRigid (by rfl)
  cases t.eq r
  exact Descent.noCallLam l

/-- The new first map genuinely identifies two distinct classes. -/
theorem merged (H : Closed) :
    Beta (left H ·ₗ Obstruction.test) (left H ·ₗ (big H ·ₗ Obstruction.test)) := by
  have d := retractApply H (pre H L) Obstruction.test
  have f := (Beta.app (Beta.refl (m := big H)) d).trans
    ((retractFix (exchangeReturn H) _ _).trans d.symm)
  exact (preApply _ _ _).trans ((Beta.app .refl f.symm).trans (preApply _ _ _).symm)

theorem changed (off : Off s) (K : Closed) :
    let h := gate (classifier s) K
    ¬ Beta (left h ·ₗ Obstruction.test) (h ·ₗ Obstruction.test) := by
  intro h e
  exact distinctTest h (injective off ((preApply _ _ _).symm.trans e))

theorem readL (X : Closed) : Beta (L ·ₗ X ·ₗ ident) X := by
  apply Beta.trans (.app Beta.root .refl)
  rw [wrapSub,sub,plug]
  apply Beta.trans Beta.root
  rw [sub,sub,plug,cancel]
  exact .root

/-- The second coordinate differs from the original selective companion at the test. -/
theorem changedRight (off : Off s) (K : Closed) :
    let h := gate (classifier s) K
    ¬ Beta (right h ·ₗ Obstruction.test) (companion (classifier s) K ·ₗ Obstruction.test) := by
  intro h e
  have p := (preApply (pre h L) (big h) Obstruction.test).trans
    ((preApply h L _).trans (gateApply _ _ _))
  have q := project (p.symm.trans (e.trans (companionApply _ _ _)))
  obtain ⟨_,l,r⟩ := churchRosser.mp q.1
  obtain ⟨_,i,j,_⟩ := classifierSmaller (off _) l r
  have a := (project (project (i.sound.trans j.sound.symm)).1).1
  exact distinctTest h ((readL _).symm.trans ((Beta.app a .refl).trans (readL _)))

theorem missesRange (b : Bounded s n) (K : Closed) :
    ¬ ∃ u v, Beta (left (gate (classifier s) K) ·ₗ Obstruction.test) (target s K u v) := by
  intro a
  have f (i : Nat) : Hit s K (left (gate (classifier s) K)) i := (runData _ _ _).1
  have e := atMostOne b a (by omega : n < n+1) (by omega : n < n+2) (f _) (f _)
  omega

/-- The first C016 slot can be recovered on the data alone. -/
def slotMap (H : Closed) : Closed := lam (ren some (call H) ·ₗ
  box (ren some H ·ₗ var none) (ren some (pre H L) ·ₗ var none))

theorem slotOnData (s : Stages.Data) (K u v : Closed) :
    Beta (slotMap (gate (classifier s) K) ·ₗ Projection.out (Labels.code s K) u v)
      (SwapLabels.label (Labels.code s K) u v) := by
  apply Beta.trans (.app .refl (Labels.outCode _ _ _ _))
  apply Beta.trans Beta.root
  simp only [sub,Injective.subBox,cancel]
  apply Beta.trans _ (Labels.applyCode _ _ _ _).symm
  apply Beta.trans _ (returnSlot _ _ _).symm
  exact .app .refl (Injective.boxCongr .refl (exchangeReturn _ _ _))

theorem slotMiss (b : Bounded s n) (K : Closed) :
    ¬ ∃ u v, Beta (slotMap (gate (classifier s) K) ·ₗ Obstruction.test)
      (SwapLabels.label (Labels.code s K) u v) :=
  fun a => Labels.noSlot b K _ a (slotOnData s K)

theorem runFixed (read : Reads H) (X : Closed) :
    Fixed (Projection.after (run H)) X ↔ ∃ a, Beta X (showPair H a a) := by
  have e := (Projection.afterApply (run H) X).trans
    ((Beta.app .refl (runAll H X).1).trans (Projection.afterApply (big H) X).symm)
  exact Iff.trans ⟨fun p => e.symm.trans p, fun p => e.trans p⟩
    (allFixed (exchangeReturn H) read X)

theorem leak (off : Off s) (K : Closed) :
    Infinite (Projection.after (run (gate (classifier s) K))) := by
  have read := gateReads s K off
  refine ⟨fun i => outside (gate (classifier s) K) (witness i),fun _ => ?_,?_⟩
  · exact (runFixed read _).mpr ⟨_,.refl⟩
  · intro i j e
    exact witnessDistinct i j ((outsideIff (gateBoxed _ _) read).mp e)

/-- An inhabited list instance. All entries are the pair of identities. -/
def diagonal : Stages.Data := ⟨const (box ident ident),ident,ident,ident⟩

theorem boundedDiagonal : Bounded diagonal 1 := by
  rintro X ⟨_,t | t⟩ <;> exact .inl ⟨ident,t.trans (constApply _ _)⟩

theorem concrete :
    (∀ M N, ¬ Paired diagonal (const ident) M N) ∧
    Infinite (Projection.after (run (gate (classifier diagonal) (const ident)))) :=
  ⟨noPaired boundedDiagonal _,leak (offOfClean (cleanOfBounded boundedDiagonal)) _⟩

def pin (s : Stages.Data) (K : Closed) (i : Nat) := const (target s K (witness 0) (witness i))
def mate (s : Stages.Data) (K : Closed) (i : Nat) := const (target s K (witness i) (witness 0))

theorem pinRange (s : Stages.Data) (K : Closed) (i : Nat) (X : Closed) :
    ∃ u v, Beta (pin s K i ·ₗ X) (target s K u v) ∧ Beta (mate s K i ·ₗ X) (target s K v u) :=
  ⟨_,_,constApply _ _,constApply _ _⟩

theorem sharp (b : Bounded s n) (K : Closed) (l : n < i) (r : n < j) :
    Hit s K (pin s K i) j ↔ i = j := by
  have p : Hit s K (pin s K i) i := constApply _ _
  exact ⟨atMostOne b ⟨_,_,constApply _ _⟩ l r p, fun e => e ▸ p⟩

theorem pinUnique (s : Stages.Data) (K : Closed) (i : Nat) :
    Unique (Projection.after (put (gate (classifier s) K) (pin s K i) (mate s K i))) := by
  let H := gate (classifier s) K
  let R := put H (pin s K i) (mate s K i)
  have a (X : Closed) : Beta (Projection.after R ·ₗ X) (L ·ₗ probe s K i) := by
    have e : Beta (R ·ₗ X) (probe s K i) :=
      (returnAt (M := pin s K i) (N := mate s K i)
        (constApply _ _) (constApply _ _)).1
    exact (Projection.afterApply _ _).trans (.app .refl e)
  exact ⟨_,a _,fun Y f => f.symm.trans (a Y)⟩

end FrontierResearch.PairedReturn.Controls
