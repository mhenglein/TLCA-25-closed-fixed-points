import FrontierResearch.Probes
import FrontierResearch.Contexts

/-! Observing inputs arbitrarily deep in the range of a combinator.
    A constant bound must work for *all* closed inputs at once. -/
namespace FrontierResearch.Tail
open T Factor BohmView BohmSeed Bohm Recurrence Generator AllPoints
open Injective (it itCongr itAdd Periodic)
open Probes (sol solFixed nestIter openPack)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {F G H X Y Z W D : Closed} {i j k : Nat} {v : T Bool}

def deep (F X : Closed) := ∀ n, ∃ Y, Beta (it F n Y) X
def twiceDeep (F Z : Closed) := ∀ n, ∃ X, Beta (it F n X) Z ∧ deep F X
def settles (F H W : Closed) := ∃ n, ∀ Y : Closed, Beta (H ·ₗ it F n Y) W

theorem once (u : twiceDeep F Z) : deep F Z := by
  intro n
  obtain ⟨x,a,_⟩ := u n
  exact ⟨x,a⟩

theorem periodDeep (p : Periodic F Z) : twiceDeep F Z := by
  obtain ⟨k,d⟩ := p
  have aux {x : Closed} (h : Beta (it F (k+1) x) x) (m : Nat) :
      Beta (it F m (it F (k*m) x)) x := by
    have w := Injective.times h m
    rw [Nat.add_mul,Nat.one_mul,itAdd] at w
    exact w
  intro n
  refine ⟨_,aux d n,?_⟩
  have h := itCongr (.refl (m := F)) (k*n) d
  rw [← itAdd,Nat.add_comm,itAdd] at h
  exact fun m => ⟨_,aux h m⟩

theorem injectiveDeep (p : Injective.OneToOne F) (h : deep F Z) : twiceDeep F Z := by
  have cancelIt (n : Nat) {x y : Closed} (e : Beta (it F n x) (it F n y)) :
      Beta x y := by
    induction n with
    | zero => exact e
    | succ n ih => exact ih (p _ _ e)
  intro n
  obtain ⟨x,a⟩ := h n
  refine ⟨x,a,?_⟩
  intro m
  obtain ⟨y,b⟩ := h (m+n)
  rw [itAdd] at b
  exact ⟨y,cancelIt n (b.trans a.symm)⟩

theorem changeF (e : Beta F G) (h : twiceDeep F Z) : twiceDeep G Z := by
  intro n
  obtain ⟨x,a,w⟩ := h n
  refine ⟨x,(itCongr e.symm n .refl).trans a,?_⟩
  intro m
  obtain ⟨y,b⟩ := w m
  exact ⟨y,(itCongr e.symm m .refl).trans b⟩

/-- Replace only the seed of one specific tagged solution. -/
def readSeed (F : Closed) (i : Nat) (u : T A) : T A :=
  u ·ₗ closedIn (tag i) ·ₗ closedIn run ·ₗ closedIn (dataTerm (compile F))

theorem readSeedSub (F : Closed) (i : Nat) (u : T A) (s : A → T B) :
    sub s (readSeed F i u) = readSeed F i (sub s u) := by
  simp only [readSeed,sub,closedSub]

theorem tracked (F : Closed) (i : Nat) :
    Track (compile F) i Empty.elim id (sol F i) (readSeed F i (var 0)) :=
  .ap (.ap (.ap (.token 0) (Track.plain _)) (Track.plain _)) (Track.plain _)

def trunc (F : Closed) (i n : Nat) (x : T A) :=
  readSeed F i (nest (compile F) i (openPack x) n)

theorem truncSub (F : Closed) (i n : Nat) (x : T A) (s : A → T B) :
    sub s (trunc F i n x) = trunc F i n (sub s x) := by
  rw [trunc,readSeedSub,nestSub,openPack,sub,sub,shift]; rfl

theorem truncClosed (F : Closed) (i n : Nat) (x : Closed) :
    Beta (trunc F i n x) (it F (n+1) x) := by
  simp only [trunc,readSeed,closedSelf]
  exact (readCongr _ (nestIter F x i n)).trans (readPack _ _)

theorem truncLift (F : Closed) (i n : Nat) (x : Closed) :
    Beta (trunc F i n (closedIn x : T A)) (closedIn (it F (n+1) x)) := by
  have d := weaken (truncClosed F i n x) (Empty.elim : Empty → A)
  rw [renAsSub _ (trunc _ _ _ _),truncSub,← renAsSub] at d
  exact d

/-- Cutting the recursion in the second slot leaves a free variable.
    The input in the first slot need not itself be fixed. -/
theorem openRight (b : Beta (sub (fill X (sol F j)) v) W)
    (a : Avoids (compile F) j W) :
    ∃ k, ∀ n, k ≤ n →
      Beta (sub (fill (closedIn X) (trunc F j n (var true))) v) (closedIn W) := by
  have t : Track (compile F) j Empty.elim id (sub (fill X (sol F j)) v)
      (sub (fill (closedIn X) (readSeed F j (var 0))) v) := by
    apply trackSub
    intro z
    cases z with
    | false => exact Track.plain _
    | true => exact tracked _ _
  obtain ⟨k,w⟩ := exactTransfer t b a
  refine ⟨k,?_⟩
  intro n p
  have d := w _ (nestChain _ _ (openPack (var true)) p)
  rw [subFill,closedSub,readSeedSub,sub,Nat.sub_zero] at d
  exact d

theorem openLeft (b : Beta (sub (fill (sol F i) X) v) W)
    (a : Avoids (compile F) i W) :
    ∃ k, ∀ n, k ≤ n →
      Beta (sub (fill (trunc F i n (var false)) (closedIn X)) v) (closedIn W) := by
  have t : Track (compile F) i Empty.elim id (sub (fill (sol F i) X) v)
      (sub (fill (readSeed F i (var 0)) (closedIn X)) v) := by
    apply trackSub
    intro z
    cases z with
    | false => exact tracked _ _
    | true => exact Track.plain _
  obtain ⟨k,w⟩ := exactTransfer t b a
  refine ⟨k,?_⟩
  intro n p
  have d := w _ (nestChain _ _ (openPack (var false)) p)
  rw [subFill,readSeedSub,closedSub,sub,Nat.sub_zero] at d
  exact d

def both (F : Closed) (i j n : Nat) (v : T Bool) :=
  sub (fill (trunc F i n (var false)) (trunc F j n (var true))) v

theorem fillBoth (F : Closed) (i j n : Nat) (v : T Bool) (x y : Closed) :
    Beta (sub (fill x y) (both F i j n v))
      (sub (fill (it F (n+1) x) (it F (n+1) y)) v) := by
  rw [both,subFill,truncSub,truncSub]
  exact betaFill (truncClosed _ _ _ _) (truncClosed _ _ _ _) _

theorem fixedIter (h : Fixed F X) (n : Nat) : Beta (it F n X) X := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact (Beta.app .refl ih).trans h

/-- Both free arguments can be specialized after the open equations
    have been compared, at one bound independent of the specialization. -/
theorem uniformCut (p : deep F X)
    (u : Beta (sub (fill X (sol F j)) v) W)
    (w : Beta (sub (fill (sol F i) X) v) W)
    (ai : Avoids (compile F) i W) (aj : Avoids (compile F) j W) :
    ∃ n, ∀ Y : Closed, Beta (sub (fill (it F n Y) (sol F j)) v) W := by
  obtain ⟨k,l⟩ := openRight u aj
  obtain ⟨m,r⟩ := openLeft w ai
  let n := max k m
  obtain ⟨z,hz⟩ := p (n+1)
  let c := both F i j n v
  have a : Mask false c (sub (fill (closedIn z) (var true)) c) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have b : Mask true c (sub (fill (var false) (closedIn z)) c) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have e (j : Nat) : Beta (trunc F j n (closedIn z : T Bool)) (closedIn X) :=
    (truncLift _ _ _ _).trans (weaken hz Empty.elim)
  have left : Beta (sub (fill (closedIn z) (var true)) c) (closedIn W) := by
    unfold c both
    rw [subFill,truncSub,truncSub]
    exact (betaFill (e _) .refl _).trans (l n (Nat.le_max_left ..))
  have right : Beta (sub (fill (var false) (closedIn z)) c) (closedIn W) := by
    unfold c both
    rw [subFill,truncSub,truncSub]
    exact (betaFill .refl (e _) _).trans (r n (Nat.le_max_right ..))
  have proj (y : Closed) : Beta (sub (fill y (sol F j)) c)
      (sub (fill (it F (n+1) y) (sol F j)) v) :=
    (fillBoth F i j n v y _).trans (betaFill .refl (fixedIter (solFixed _ _) _) _)
  refine ⟨n+1,?_⟩
  intro y
  exact (proj y).symm.trans ((perpendicular a b left right _ _).trans
    ((proj z).trans ((betaFill hz .refl _).trans u)))

/-- Collision implies one uniform depth on all inputs. -/
theorem collisionBound (p : twiceDeep F Z) (b : Beta (H ·ₗ Z) W)
    (eq : Beta (sol F i) (sol F j)) (ne : i ≠ j)
    (ai : Avoids (compile F) i W) (aj : Avoids (compile F) j W) :
    settles F H W := by
  obtain ⟨k,a⟩ := Probes.axes eq ne
  obtain ⟨t,h⟩ := a k (Nat.le_refl _)
  obtain ⟨x,e,d⟩ := p (k+1)
  let c := closedIn H ·ₗ t
  have obs (s : Bool → Closed) : sub s c = H ·ₗ sub s t := by
    unfold c; rw [sub,closedSub,closedSelf]
  have left : Beta (sub (fill x (sol F j)) c) W := by
    rw [obs]; exact (Beta.app .refl ((h x).1.trans e)).trans b
  have right : Beta (sub (fill (sol F i) x) c) W := by
    rw [obs]; exact (Beta.app .refl ((h x).2.trans e)).trans b
  obtain ⟨m,u⟩ := uniformCut d left right ai aj
  refine ⟨m+(k+1),?_⟩
  intro y
  have s := u y
  rw [obs] at s
  rw [itAdd]
  exact (Beta.app .refl (h _).1.symm).trans s

theorem tailOrSequence (p : twiceDeep F Z) (b : Beta (H ·ₗ Z) W)
    (a : ∀ i, k ≤ i → Avoids (compile F) i W) :
    settles F H W ∨ Infinite F := by
  by_cases u : settles F H W
  · exact .inl u
  right
  refine ⟨fun i => sol F (k+i),fun i => solFixed _ _,?_⟩
  intro i j eq
  apply Nat.add_left_cancel (n := k)
  by_cases ne : k+i = k+j
  · exact ne
  exact False.elim (u (collisionBound p b eq ne (a _ (Nat.le_add_right ..))
    (a _ (Nat.le_add_right ..))))

theorem missing (p : twiceDeep F Z) (b : Beta (H ·ₗ Z) W) (a : ¬ Generates W D) :
    settles F H W ∨ Infinite F := by
  have avoid (i : Nat) : Avoids (compile (pad F D)) i W := by
    intro t u
    exact ⟨_,.refl,lacksFromMissing (seedGenerates F D i) (fun s => a (generatesBack u s))⟩
  have e : Beta (pad F D) F := constApply _ _
  rcases tailOrSequence (changeF e.symm p) b (k := 0) (fun i _ => avoid i) with
    ⟨n,s⟩ | ⟨v,h,d⟩
  · exact .inl ⟨n,fun y => (Beta.app .refl (itCongr e.symm n .refl)).trans (s y)⟩
  · exact .inr ⟨v,fun i => unpadFixed (h i),d⟩

/-- One simple representative of a single observed class suffices. -/
theorem observation (p : twiceDeep F Z) (b : Beta (H ·ₗ Z) W)
    (a : Recurrent W ∨ ¬ Universal W) : settles F H W ∨ Infinite F := by
  rcases a with r | h
  · exact tailOrSequence (k := nodes W) p b (fun _ m => recurrentAvoids _ r m)
  apply Classical.byContradiction
  exact fun k => h (fun d => Classical.byContradiction
    (fun u => k (missing (D := d) p b u)))

theorem periodicObservation (p : Periodic F Z) (b : Beta (H ·ₗ Z) W)
    (a : Recurrent W ∨ ¬ Universal W) : settles F H W ∨ Infinite F :=
  observation (periodDeep p) b a

def constantAt (F Z : Closed) : Prop := ∃ n, ∀ X : Closed, Beta (it F n X) Z

theorem direct (p : twiceDeep F Z) (a : Recurrent Z ∨ ¬ Universal Z) :
    constantAt F Z ∨ Infinite F := by
  rcases observation p (identFixed Z) a with ⟨n,h⟩ | u
  · exact .inl ⟨n,fun y => (identFixed _).symm.trans (h y)⟩
  · exact .inr u

theorem normalPoint (p : Fixed F Z) (h : normal Z = true) :
    constantAt F Z ∨ Infinite F := by
  have r : Recurrent Z := by
    intro y w
    rw [Rigid.eq (normalRigid h) w]
    exact .refl
  exact direct (periodDeep ⟨0,p⟩) (.inl r)

theorem onlyDeep (p : constantAt F Z) (h : deep F X) : Beta X Z := by
  obtain ⟨n,d⟩ := p
  obtain ⟨y,w⟩ := h n
  exact w.symm.trans (d y)

theorem constantFixed (p : constantAt F Z) : Fixed F Z := by
  obtain ⟨n,d⟩ := p
  have h := d (F ·ₗ Z)
  have e := itAdd F 1 n Z
  rw [Nat.add_comm] at e
  exact (Beta.app .refl (d Z).symm).trans (e ▸ h : Beta (it F (n+1) Z) Z)

theorem constantUnique (p : constantAt F Z) : Unique F :=
  ⟨Z,constantFixed p,fun _ h => onlyDeep p (once (periodDeep ⟨0,h⟩))⟩

theorem properCycle (p : Periodic F Z) (h : ¬ Fixed F Z)
    (a : Recurrent Z ∨ ¬ Universal Z) : Infinite F :=
  (direct (periodDeep p) a).elim (fun d => (h (constantFixed d)).elim) id

theorem observeDeep (u : settles F H W) (h : deep F X) : Beta (H ·ₗ X) W := by
  obtain ⟨n,d⟩ := u
  obtain ⟨y,w⟩ := h n
  exact (Beta.app .refl w.symm).trans (d y)

theorem separated (p : twiceDeep F Z) (b : Beta (H ·ₗ Z) W)
    (a : Recurrent W ∨ ¬ Universal W) (q : deep F X) (r : deep F Y)
    (h : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) : Infinite F :=
  (observation p b a).elim (fun s => (h ((observeDeep s q).trans
    (observeDeep s r).symm)).elim) id

/-! Controls. A different input on the first step, one uniform value on
    the second. A periodic normal pair witnesses the other alternative. -/
open Injective (box fst snd fstBox sndBox boxCongr project swap swapBox)

def shiftPair : Closed := lam (box I (fst (var none)))

theorem move (x : Closed) : Beta (shiftPair ·ₗ x) (box I (fst x)) := by
  apply Beta.trans Beta.root
  rw [Injective.subBox]
  exact .refl

theorem twoSteps : ∀ x : Closed, Beta (it shiftPair 2 x) (box I I) := by
  intro x
  exact (move _).trans (boxCongr .refl
    ((Beta.app (move _) .refl).trans (fstBox _ _)))

theorem oneStepFails :
    ¬ Beta (shiftPair ·ₗ box (witness 0) I) (shiftPair ·ₗ box (witness 1) I) := by
  intro e
  have h := (project ((move _).symm.trans (e.trans (move _)))).2
  cases witnessDistinct 0 1 ((fstBox _ _).symm.trans (h.trans (fstBox _ _)))

theorem shiftUnique : Unique shiftPair := constantUnique ⟨2,twoSteps⟩

theorem swapInfinite : Infinite swap := by
  let z := box (witness 0) (witness 1)
  have p : Periodic swap z :=
    ⟨1,(Beta.app .refl (swapBox _ _)).trans (swapBox _ _)⟩
  have h : ¬ Fixed swap z := by
    intro e
    cases witnessDistinct 0 1 (project (e.symm.trans (swapBox _ _))).1
  have r : Recurrent z := by
    intro y w
    rw [Rigid.eq (normalRigid (m := z) rfl) w]
    exact .refl
  exact properCycle p h (.inl r)

theorem identityNotConstant (Z : Closed) : ¬ constantAt ident Z := by
  intro h
  have a (x : Closed) := onlyDeep h (once (periodDeep (Injective.idPeriod x)))
  cases witnessDistinct 0 1 ((a _).trans (a _).symm)

end FrontierResearch.Tail
