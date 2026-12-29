# Feedback with a state in the last operand · Lean input

28 December 2026 · [Reproduction](diagonal-replay.md)

[Proof](diagonal.md). Prepend the extra import and Surface13 as specified in the runner. The full input SHA-256 is `b49c0b04a3e8c5c92f9870b1106c400d3bc0ca87685b7a4af2fbc594afaf5813`. Read Result, complete and diagonalResult. The fixedness test for arbitrary transitions requires the specified initial parameter inequality.

SHA-256 `553acf55af1e3ef6d855aab7526208279cc27bb35dda9eedae338d41b117cddd`

```lean
namespace FrontierResearch.W27
open T Factor Recurrence FixedTraces Shorten WeakHead W26 W26.Switch
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
noncomputable section
variable {A B : Type} {c : Stages.Data} {q s X Y U : Closed}

def echoAt (r x : T A) : T A :=
  lam (ren some r ·ₗ ren some r ·ₗ var none ·ₗ ren some x)

def frame (c : Stages.Data) (q s r f x : T A) : T A :=
  surface c (q ·ₗ echoAt r x) f (r ·ₗ r ·ₗ f ·ₗ (s ·ₗ x))

def hold (c : Stages.Data) (q s r f : T A) :=
  lam (frame c (ren some q) (ren some s) (ren some r) (ren some f) (var none))

def pointAt (c : Stages.Data) (q s r : T A) :=
  lam (hold c (ren some q) (ren some s) (ren some r) (var none))

def staff (c : Stages.Data) (q s : T A) :=
  lam (pointAt c (ren some q) (ren some s) (var none))

def path (c : Stages.Data) (q s f x : T A) :=
  staff c q s ·ₗ staff c q s ·ₗ f ·ₗ x

def loop (c : Stages.Data) (q s x : T A) := echoAt (staff c q s) x

theorem echoSub (r x : T A) (v : A → T B) :
    sub v (echoAt r x) = echoAt (sub v r) (sub v x) := by
  simp only [echoAt,sub,BohmSeed.shift,up]

theorem frameSub (c : Stages.Data) (q s r f x : T A) (v : A → T B) :
    sub v (frame c q s r f x) =
    frame c (sub v q) (sub v s) (sub v r) (sub v f) (sub v x) := by
  simp only [frame,surfaceSub,sub,echoSub]

theorem holdSub (c : Stages.Data) (q s r f : T A) (v : A → T B) :
    sub v (hold c q s r f) = hold c (sub v q) (sub v s) (sub v r) (sub v f) := by
  simp only [hold,sub,frameSub,BohmSeed.shift,up]

theorem pointSub (c : Stages.Data) (q s r : T A) (v : A → T B) :
    sub v (pointAt c q s r) = pointAt c (sub v q) (sub v s) (sub v r) := by
  simp only [pointAt,sub,holdSub,BohmSeed.shift,up]

theorem staffSub (c : Stages.Data) (q s : T A) (v : A → T B) :
    sub v (staff c q s) = staff c (sub v q) (sub v s) := by
  simp only [staff,sub,pointSub,BohmSeed.shift,up]

theorem loopSub (c : Stages.Data) (q s x : T A) (v : A → T B) :
    sub v (loop c q s x) = loop c (sub v q) (sub v s) (sub v x) := by
  rw [loop,echoSub,staffSub]; rfl

theorem staffRen (c : Stages.Data) (q s : T A) (v : A → B) :
    ren v (staff c q s) = staff c (ren v q) (ren v s) := by
  simpa only [BohmSeed.renAsSub] using staffSub c q s (fun x => var (v x))

theorem loopRen (c : Stages.Data) (q s x : T A) (v : A → B) :
    ren v (loop c q s x) = loop c (ren v q) (ren v s) (ren v x) := by
  simpa only [BohmSeed.renAsSub] using loopSub c q s x (fun x => var (v x))

theorem firstStep (c : Stages.Data) (q s f x : T A) :
    Head (path c q s f x) (pointAt c q s (staff c q s) ·ₗ f ·ₗ x) := by
  let r := staff c q s
  have t : Head (r ·ₗ r) (sub (plug r) (pointAt c (ren some q) (ren some s) (var none))) := .root
  rw [pointSub,cancel,cancel] at t
  exact .left (.left t)

theorem secondStep (c : Stages.Data) (q s f x : T A) :
    Head (pointAt c q s (staff c q s) ·ₗ f ·ₗ x) (hold c q s (staff c q s) f ·ₗ x) := by
  let r := staff c q s
  have t : Head (pointAt c q s r ·ₗ f)
    (sub (plug f) (hold c (ren some q) (ren some s) (ren some r) (var none))) := .root
  rw [holdSub,cancel,cancel,cancel] at t
  exact .left t

theorem thirdStep (c : Stages.Data) (q s f x : T A) :
    Head (hold c q s (staff c q s) f ·ₗ x)
      (surface c (q ·ₗ loop c q s x) f (path c q s f (s ·ₗ x))) := by
  let r := staff c q s
  have t : Head (hold c q s r f ·ₗ x)
    (sub (plug x) (frame c (ren some q) (ren some s) (ren some r) (ren some f) (var none))) := .root
  rw [frameSub,cancel,cancel,cancel,cancel] at t
  exact t

def supplier (c : Stages.Data) (q s : Closed) : Closed :=
  lam (loop c (ren some q) (ren some s) (var none))

theorem supplierAt (c : Stages.Data) (q s x : Closed) :
    Beta (supplier c q s ·ₗ x) (loop c q s x) := by
  apply Beta.trans Beta.root
  rw [loopSub,cancel,cancel]
  exact .refl

theorem loopAt (c : Stages.Data) (q s x f : Closed) :
    Beta (loop c q s x ·ₗ f) (path c q s f x) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug,path]
  exact .refl

theorem leftLaw (c : Stages.Data) (q s x : Closed) :
    Beta (loop c q s x) (switch c (q ·ₗ loop c q s x) ·ₗ loop c q s (s ·ₗ x)) := by
  apply Beta.trans _ (opens _ _ _).symm
  apply Beta.lam
  simp only [ren,loopRen]
  unfold loop echoAt
  rw [staffRen]
  apply (firstStep _ _ _ _ _).par.sound.trans
  apply (secondStep _ _ _ _ _).par.sound.trans
  apply (thirdStep _ _ _ _ _).par.sound.trans
  have d : Beta (ren some (loop c q s (s ·ₗ x)) ·ₗ (var (none : Option Empty)))
      (path c (ren some q) (ren some s) (var none) (ren some s ·ₗ ren some x)) := by
    have a := Factor.openBinder (m := loop c q s (s ·ₗ x))
      (b := ren some (staff c q s) ·ₗ ren some (staff c q s) ·ₗ var none ·ₗ ren some (s ·ₗ x)) .refl
    simp only [staffRen,ren] at a
    exact a
  rw [loopRen] at d
  exact .app .refl (Loom.rowCongr _ _ _ _ (.app .refl d.symm))

#print axioms leftLaw

theorem examinePath {r : Closed} (a : Red (path c q s I X) r) :
    (∃ h t, r = h ·ₗ t ∧ (∀ b, h ≠ o ·ₗ b) ∧ Red X t) ∨
    (∃ b p, r = o ·ₗ b ·ₗ p ∧
      Red (Shell.L (listAt c I) (stamp I (q ·ₗ loop c q s X) (path c q s I (s ·ₗ X)))) p) := by
  obtain ⟨_,u,v⟩ := WeakHead.factor a
  cases u with
  | refl =>
    cases v with
    | app h r =>
      cases h with
      | app m _ =>
        cases m with
        | app k _ =>
          unfold staff at k
          cases k with
          | lam e =>
            obtain ⟨_,b,d⟩ := WeakHead.factor e
            unfold pointAt at b
            cases b with
            | step k _ => cases k
            | refl =>
              cases d
              exact .inl ⟨_,_,rfl,(by intro b h; cases h),r⟩
  | step h p =>
    cases h.det (firstStep c q s I X)
    cases p with
    | refl =>
      cases v with
      | app h r =>
        cases h with
        | app m _ =>
          unfold pointAt at m
          cases m
          exact .inl ⟨_,_,rfl,(by intro b h; cases h),r⟩
    | step g p =>
      cases g.det (secondStep c q s I X)
      cases p with
      | refl =>
        cases v with
        | app l r =>
          unfold hold at l
          cases l
          exact .inl ⟨_,_,rfl,(by intro b h; cases h),r⟩
      | step k p =>
        cases k.det (thirdStep c q s I X)
        have t := p.red.trans v.red
        rw [surfaceClosed] at t
        obtain ⟨_,_,a,_,b⟩ := headOnly _ _ t
        exact .inr ⟨_,_,a,b⟩

open Injective

def Avoids (c : Stages.Data) (q s x : Closed) :=
  ∀ n : Nat, ¬ Beta (q ·ₗ loop c q s (it s n x)) core

theorem nextAvoids (u : Avoids c q s X) : Avoids c q s (s ·ₗ X) := by
  intro n
  have t := u (1+n)
  rw [itAdd] at t
  exact t

theorem descend {X Y r : Closed} (ne : Avoids c q s X)
    (l : Red (path c q s I X) r) (g : Red (path c q s I Y) r) :
    ∃ n, Beta (it s n X) (it s n Y) := by
  rcases examinePath l with ⟨_,_,rfl,u1,u2⟩ | ⟨m,p,rfl,lp⟩
  · rcases examinePath g with ⟨_,_,h,_,w2⟩ | ⟨_,_,h,_⟩
    · obtain ⟨rfl,rfl⟩ := app.inj h
      exact ⟨0,u2.sound.trans w2.sound.symm⟩
    · exact (u1 _ (app.inj h).1).elim
  · rcases examinePath g with ⟨_,_,h,t1,_⟩ | ⟨_,_,h,rp⟩
    · exact (t1 _ (app.inj h).1.symm).elim
    obtain ⟨_,rfl⟩ := app.inj h
    let a := listAt c I
    have d0 : Track.Ends a
        (fun t => t = stamp I (q ·ₗ loop c q s Y) (path c q s I (s ·ₗ Y)) ∨ Select.Literal a t) :=
      fun k => ⟨.inr ((Select.ends a k).1),.inr ((Select.ends a k).2)⟩
    obtain ⟨_,w,r0,r1,r2,sz⟩ :=
      Select.look d0 .atHead (.step (.inl rfl) .nil) lp rp
    rcases r0 with rfl | q
    · obtain ⟨_,y,rfl,_,a0⟩ := headOnly _ _ r1
      obtain ⟨_,_,u,_,b0⟩ := headOnly _ _ r2
      rw [← (app.inj u).2] at b0
      have hy : nodes y < nodes (o ·ₗ m ·ₗ p) := by
        simp only [nodes] at sz ⊢
        omega
      obtain ⟨n,f⟩ := descend (nextAvoids ne) a0 b0
      exact ⟨1+n,by rw [itAdd,itAdd]; exact f⟩
    · exact (missed (ne 0) q (r1.sound.trans r2.sound.symm)).elim
termination_by nodes r

#print axioms examinePath
#print axioms descend


def diagonal (c : Stages.Data) (q : Closed) : Closed :=
  lam (switch c (ren some q ·ₗ var none) ·ₗ var none)

theorem diagApply (c : Stages.Data) (q x : Closed) :
    Beta (diagonal c q ·ₗ x) (switch c (q ·ₗ x) ·ₗ x) := by
  apply Beta.trans Beta.root
  simp only [sub,switchSub,cancel,plug]
  exact .refl

theorem loopCongr (c : Stages.Data) (q s : Closed) (h : Beta X Y) :
    Beta (loop c q s X) (loop c q s Y) :=
  (supplierAt _ _ _ _).symm.trans ((Beta.app .refl h).trans (supplierAt _ _ _ _))

theorem allLoops (c : Stages.Data) (q X : Closed) :
    Fixed (diagonal c q) (loop c q I X) := by
  apply (diagApply _ _ _).trans
  apply Beta.trans _ (leftLaw _ _ _ _).symm
  exact .app .refl (loopCongr _ _ _ (Beta.root (m := var none) (n := X)).symm)

theorem fixedSupplier (c : Stages.Data) (q X : Closed) :
    Fixed (diagonal c q) (supplier c q I ·ₗ X) := by
  have t := supplierAt c q I X
  exact (Beta.app .refl t).trans ((allLoops _ _ _).trans t.symm)

theorem recoverAlong (ne : Avoids c q s X)
    (e : Beta (loop c q s X ·ₗ I) (loop c q s Y ·ₗ I)) :
    ∃ n, Beta (it s n X) (it s n Y) := by
  obtain ⟨_,u,f⟩ := churchRosser.mp ((loopAt _ _ _ _ _).symm.trans
    (e.trans (loopAt _ _ _ _ _)))
  exact descend ne u f

theorem offLoop (ne : ¬ Beta (q ·ₗ loop c q I X) core)
    (e : Beta (loop c q I X ·ₗ I) (loop c q I Y ·ₗ I)) : Beta X Y := by
  have u : Avoids c q I X := by
    intro n h
    exact ne ((Beta.app .refl (loopCongr _ _ _ (identityDrive n X))).symm.trans h)
  obtain ⟨n,d⟩ := recoverAlong u e
  exact (identityDrive _ _).symm.trans (d.trans (identityDrive _ _))

theorem flat (fin : ¬ Infinite (diagonal c q)) (x y : Closed) :
    Beta (loop c q I x) (loop c q I y) := by
  obtain ⟨z,t⟩ := Flexible.finite fin
  have h (u : Closed) := t _ _ (fixedSupplier c q z) (fixedSupplier c q u)
  exact (supplierAt _ _ _ _).symm.trans (((h x).symm.trans (h y)).trans (supplierAt _ _ _ _))

theorem returnToCore (fin : ¬ Infinite (diagonal c q)) (x : Closed) :
    Beta (q ·ₗ loop c q I x) core := by
  apply Classical.byContradiction
  intro d
  have k (y : Closed) : Beta x y := offLoop d (.app (flat fin x y) .refl)
  exact TagA.keyDistinct ((k _).symm.trans (k _))

#print axioms returnToCore


section
open FrontierResearch.Data FrontierResearch.Data.D
open OpenLabels.Wait (Zero)
open DeedBox.Missed (ClosedUnder)
variable {P : Closed → Prop} {t : Closed}

-- Argument search and room from GrantEdge, with the same saturation predicate.
theorem argumentSearch (s : Histories.Search P) (a : ClosedUnder P) :
    Histories.Search (fun g => ∃ x : Closed, P (g ·ₗ x)) := by
  obtain ⟨f,h,c⟩ := s
  refine ⟨fun x d => f (p x (syntaxOf (Interpret.term (l d)))) (r d),
    h.two (.pair (.left .input) (Interpret.codeBuild.after (.left (.right .input))))
      (.right (.right .input)),?_⟩
  intro g
  constructor
  · rintro ⟨x,u⟩
    obtain ⟨d,w⟩ := Interpret.covers x
    obtain ⟨s,v⟩ := (c _).mp (a (Beta.app .refl w.symm) u)
    exact ⟨p d s,v⟩
  · rintro ⟨d,v⟩
    exact ⟨Interpret.term (l d),(c _).mpr ⟨r d,v⟩⟩

theorem room (s : Histories.Search P) (a : ClosedUnder P) (h : ¬ P t) :
    ∃ g, Zero g ∧ ∀ x : Closed, ¬ P (g ·ₗ x) := by
  have b : ZeroReturn.Search.Avoid (fun g => ∃ x : Closed, P (g ·ₗ x)) := by
    refine ZeroReturn.Search.avoidable (argumentSearch s a) (const t) ?_
    rintro g e ⟨x,v⟩
    exact h (a ((Beta.app e .refl).trans (constApply _ _)) v)
  obtain ⟨g,z,m⟩ := ZeroReturn.Search.zeroMiss b
  exact ⟨g,z,fun x k => m ⟨x,k⟩⟩

theorem liftedSearch (M : Closed) (s : Histories.Search P) :
    Histories.Search (fun x => P (M ·ₗ x)) := by
  obtain ⟨f,h,c⟩ := s
  exact ⟨fun x d => f (p (syntaxOf M) x) d,
    h.two (.pair (.fixed _) (.left .input)) (.right .input),fun x => c (M ·ₗ x)⟩

theorem onSearch (c : Stages.Data) (q : Closed) :
    Histories.Search (fun x => Beta (q ·ₗ (supplier c q I ·ₗ x)) core) := by
  apply liftedSearch (P := fun w => Beta (q ·ₗ w) core) (supplier c q I)
  exact JointImages.Test.compare (M := fun w => q ·ₗ w) (N := fun _ => core) (.pair (.fixed (syntaxOf q)) .input)
    (.fixed (syntaxOf (core : Closed))) (fun _ => rfl) (fun _ => rfl)

theorem avoidSeed (d : ¬ Beta (q ·ₗ loop c q I X) core)
    (s : Histories.Search P) (a : ClosedUnder P) (e : ¬ P (loop c q I X)) :
    ∃ g, Zero g ∧ ∀ x : Closed, ¬ Beta (q ·ₗ loop c q I (g ·ₗ x)) core ∧
        ¬ P (loop c q I (g ·ₗ x)) := by
  have v := (onSearch c q).union (liftedSearch (supplier c q I) s)
  let Y := supplier c q I
  have r : ClosedUnder (fun x => Beta (q ·ₗ (Y ·ₗ x)) core ∨ P (Y ·ₗ x)) := by
    intro x y g
    exact Or.imp (fun b => (Beta.app .refl (Beta.app .refl g)).symm.trans b) (a (.app .refl g))
  have no : ¬ (Beta (q ·ₗ (Y ·ₗ X)) core ∨ P (Y ·ₗ X)) := by
    have j := supplierAt c q I X
    exact fun k => k.elim (fun h => d ((Beta.app .refl j).symm.trans h)) (fun h => e (a j h))
  obtain ⟨g,z,w⟩ := room v r no
  refine ⟨g,z,fun x => ?_⟩
  have h := supplierAt c q I (g ·ₗ x)
  exact ⟨fun b => w x (.inl ((Beta.app .refl h).trans b)),fun b => w x (.inr (a h.symm b))⟩

structure Escape (c : Stages.Data) (q : Closed) (P : Closed → Prop) (j : Closed) : Prop where
  fixed : ∀ x, Fixed (diagonal c q) (j ·ₗ x)
  off : ∀ x, ¬ Beta (q ·ₗ (j ·ₗ x)) core
  outside : ∀ x, ¬ P (j ·ₗ x)
  sep : ∀ x y, Beta (j ·ₗ x ·ₗ I) (j ·ₗ y ·ₗ I) → Beta x y

theorem escape (d : ¬ Beta (q ·ₗ loop c q I X) core)
    (s : Histories.Search P) (a : ClosedUnder P) (e : ¬ P (loop c q I X)) :
    ∃ j, Escape c q P j := by
  obtain ⟨g,z,w⟩ := avoidSeed d s a e
  let J := DeedBox.Missed.post (supplier c q I) g
  have j (x : Closed) : Beta (J ·ₗ x) (loop c q I (g ·ₗ x)) :=
    (DeedBox.Missed.applyPost _ _ _).trans (supplierAt _ _ _ _)
  refine ⟨J,?_,?_,?_,?_⟩
  · intro x
    exact (Beta.app .refl (j x)).trans ((allLoops _ _ _).trans (j x).symm)
  · exact fun x h => (w x).1 ((Beta.app .refl (j x)).symm.trans h)
  · exact fun x h => (w x).2 (a (j x) h)
  intro x y b
  have r := offLoop (w x).1
    ((Beta.app (j x) .refl).symm.trans (b.trans (.app (j y) .refl)))
  exact (ZeroReturn.Sequence.cancelBoth z z r).2

theorem Escape.many {j : Closed} (u : Escape c q P j) : Infinite (diagonal c q) :=
  ⟨fun n => j ·ₗ witness n,fun _ => u.fixed _,
    fun _ _ e => witnessDistinct _ _ (u.sep _ _ (.app e .refl))⟩

theorem injectOff (d : ¬ Beta (q ·ₗ loop c q I X) core) :
    ∃ j, Escape c q (fun _ => False) j := by
  have s : Histories.Search (fun _ => False) :=
    ⟨fun _ _ => p z z,.fixed _,by intro; constructor <;> simp⟩
  exact escape d s (fun _ k => k) (fun h => h)
#print axioms escape
#print axioms injectOff
end

open W26.Conclusion
open W26.Loom (atData)
abbrev DataOK (c : Stages.Data) (D : Closed) :=
  Spectrum (fun i => act i (atData c i)) (switch c core) D

variable {D : Closed}

theorem exactlyRow :
    Fixed (diagonal c q) U ↔ Fixed (switch c (q ·ₗ U)) U :=
  ⟨fun f => (diagApply _ _ _).symm.trans f,fun r => (diagApply _ _ _).trans r⟩

theorem diagonalLaw (c : Stages.Data) (q U : Closed) (i : Bool) :
    Beta (diagonal c q ·ₗ U ·ₗ key i) (act i (atData c i) ·ₗ (U ·ₗ key i)) :=
  (Beta.app (diagApply _ _ _) .refl).trans (seen _ _ _ _)

theorem oneTuple (a : DataOK c D) (p : Periodic (diagonal c q) U) :
    ∀ i, Beta (U ·ₗ key i) (D ·ₗ key i) := by
  obtain ⟨k,d⟩ := p
  apply (a.allTuples (fun i => U ·ₗ key i)).mp
  refine ⟨⟨U,fun _ => .refl⟩,?_⟩
  intro i
  have t (n : Nat) :
      Beta (it (diagonal c q) n U ·ₗ key i) (it (act i (atData c i)) n (U ·ₗ key i)) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact (diagonalLaw _ _ _ _).trans (.app .refl ih)
  exact ⟨k,(t _).symm.trans (.app d .refl)⟩

theorem fixedBase (a : DataOK c D) :
    Fixed (diagonal c q) D ↔ Beta (q ·ₗ D) core := by
  rw [exactlyRow]
  exact ⟨fun d => distinct (.app (d.trans a.fixed.symm) .refl),
    fun e => (Beta.app (alias c e) .refl).trans a.fixed⟩

theorem fixedTests (a : DataOK c D) (f : Fixed (diagonal c q) U) :
    (Beta (q ·ₗ U) core ↔ Beta U D) ∧ (Beta (U ·ₗ I) (D ·ₗ I) ↔ Beta U D) := by
  have e := exactlyRow.mp f
  have k (h : Beta (U ·ₗ I) (D ·ₗ I)) : Beta (q ·ₗ U) core :=
    distinct ((Beta.app e .refl).trans (h.trans (Beta.app a.fixed .refl).symm))
  have g (b : Beta (q ·ₗ U) core) : Beta U D :=
    (a.allH _).mp ⟨0,(Beta.app (alias _ b).symm .refl).trans e⟩
  exact ⟨⟨g,fun h => k (.app h .refl)⟩,⟨fun h => g (k h),fun h => .app h .refl⟩⟩

theorem exactKernel (a : DataOK c D) (q x y : Closed) :
    Beta (loop c q I x ·ₗ I) (loop c q I y ·ₗ I) ↔
      Beta x y ∨ (Beta (loop c q I x) D ∧ Beta (loop c q I y) D) := by
  constructor
  · intro h
    by_cases v : Beta (q ·ₗ loop c q I x) core
    · have d := (fixedTests a (allLoops _ _ _)).1.mp v
      exact .inr ⟨d,(fixedTests a (allLoops _ _ _)).2.mp (h.symm.trans (.app d .refl))⟩
    exact .inl (offLoop v h)
  rintro (e|⟨u,v⟩)
  · exact .app (loopCongr _ _ _ e) .refl
  · exact .app (u.trans v.symm) .refl

theorem allCollapse (a : DataOK c D) (fin : ¬ Infinite (diagonal c q)) :
    Beta (q ·ₗ D) core ∧ Fixed (diagonal c q) D ∧ ∀ x, Beta (loop c q I x) D := by
  have z (x : Closed) := (fixedTests a (allLoops _ _ _)).1.mp (returnToCore fin x)
  have g := (Beta.app (Beta.refl (m := q)) (z I)).symm.trans (returnToCore fin I)
  exact ⟨g,(fixedBase a).mpr g,z⟩

theorem noD (a : DataOK c D) (n : ¬ Beta (q ·ₗ D) core) :
    Escape c q (fun t => Beta t D) (supplier c q I) := by
  have e (x : Closed) : ¬ Beta (supplier c q I ·ₗ x) D := by
    intro h
    exact n ((fixedBase a).mp (DeedBox.Missed.transport h (fixedSupplier _ _ _)))
  have o (x : Closed) := fun h => e x ((fixedTests a (fixedSupplier c q x)).1.mp h)
  refine ⟨fixedSupplier c q,o,e,?_⟩
  intro x y g
  have r := supplierAt c q I x
  have t := supplierAt c q I y
  have v : ¬ Beta (q ·ₗ loop c q I x) core :=
    fun h => o x ((Beta.app .refl r).trans h)
  exact offLoop v ((Beta.app r .refl).symm.trans (g.trans (.app t .refl)))

theorem overflow (a : DataOK c D) (h : ¬ Beta (loop c q I X) D) :
    ∃ j, Escape c q (fun t => Beta t D) j := by
  have w := (fixedTests a (allLoops c q X)).1
  have k : Histories.Search (fun t => Beta t D) :=
    JointImages.Test.compare .input (.fixed (Data.syntaxOf D)) (fun _ => rfl) (fun _ => rfl)
  exact escape (fun n => h (w.mp n)) k (fun e v => e.symm.trans v) h

def ConstantOnTuple (q D : Closed) :=
  ∀ x, (∀ i, Beta (x ·ₗ key i) (D ·ₗ key i)) → Beta (q ·ₗ x) (q ·ₗ D)

theorem tupleOutcome (a : DataOK c D) (q : Closed) (b : ConstantOnTuple q D) :
    (Unique (diagonal c q) ↔ Beta (q ·ₗ D) core) ∧
    (Infinite (diagonal c q) ↔ ¬ Beta (q ·ₗ D) core) := by
  have t (e : Beta (q ·ₗ D) core) : Unique (diagonal c q) := by
    refine ⟨D,(fixedBase a).mpr e,fun x g => ?_⟩
    exact (fixedTests a g).1.mp ((b _ (oneTuple a ⟨0,g⟩)).trans e)
  have w (d : ¬ Beta (q ·ₗ D) core) := (noD a d).many
  exact ⟨⟨fun u => Classical.byContradiction (fun n => clash u (w n)),t⟩,
    ⟨fun m e => clash (t e) m,w⟩⟩

#print axioms oneTuple
#print axioms fixedTests
#print axioms exactKernel
#print axioms allCollapse
#print axioms noD
#print axioms overflow
#print axioms tupleOutcome

def SameLabels (c : Stages.Data) (q s x : Closed) :=
  ∀ n : Nat, Beta (q ·ₗ loop c q s (it s n x)) (q ·ₗ loop c q s x)

theorem stateRead (e : ¬ Beta (q ·ₗ loop c q s X) core)
    (u : Beta (loop c q s X ·ₗ I) (loop c q s Y ·ₗ I)) :
    Beta (q ·ₗ loop c q s X) (q ·ₗ loop c q s Y) ∧
    Beta (loop c q s (s ·ₗ X) ·ₗ I) (loop c q s (s ·ₗ Y) ·ₗ I) := by
  apply (sameRow c e).mp
  exact (Beta.app (leftLaw _ _ _ _) .refl).symm.trans (u.trans (.app (leftLaw _ _ _ _) .refl))

theorem exactFixed (e : ¬ Beta (q ·ₗ loop c q s X) core) :
    Fixed (diagonal c q) (loop c q s X) ↔
      SameLabels c q s X ∧ ∃ n, Beta (it s n X) (it s (n+1) X) := by
  constructor
  · intro h
    have d := exactlyRow.mp h
    have v := peelOne e (.app (d.trans (leftLaw _ _ _ _)) .refl)
    have aux (n : Nat) :
        Beta (q ·ₗ loop c q s (it s n X)) (q ·ₗ loop c q s X) ∧
        Beta (loop c q s (it s n X) ·ₗ I) (loop c q s (it s (n+1) X) ·ₗ I) := by
      induction n with
      | zero => exact ⟨.refl,v⟩
      | succ n ih =>
        have j := stateRead (fun b => e (ih.1.symm.trans b)) ih.2
        exact ⟨j.1.symm.trans ih.1,j.2⟩
    have r : Avoids c q s X := fun n b => e ((aux n).1.symm.trans b)
    obtain ⟨n,k⟩ := recoverAlong r v
    exact ⟨fun n => (aux n).1,n,by rw [Nat.add_comm n 1,itAdd]; exact k⟩
  rintro ⟨l,n,t⟩
  have move (i : Nat) : Beta (loop c q s (it s i X))
      (switch c (q ·ₗ loop c q s X) ·ₗ loop c q s (it s (i+1) X)) :=
    (leftLaw _ _ _ _).trans (.app (alias _ (l i)) .refl)
  have ex : Beta (loop c q s X) (loop c q s (s ·ₗ X)) := by
    have eq (m : Nat) (w : Beta (it s m X) (it s (m+1) X)) :
        ∀ i, Beta (loop c q s (it s i X)) (loop c q s (it s (i+1) X)) := by
      intro i
      have lag (j : Nat) : Beta (loop c q s (it s (i+j) X)) (loop c q s (it s ((i+j)+1) X)) →
          Beta (loop c q s (it s i X)) (loop c q s (it s (i+1) X)) := by
        induction j with
        | zero => exact id
        | succ j ih =>
          intro u
          exact ih ((move _).trans ((Beta.app .refl u).trans (move _).symm))
      apply lag m
      rw [Nat.add_comm i m,Nat.add_right_comm m i 1,itAdd s m i,itAdd s (m+1) i]
      exact loopCongr _ _ _ (itCongr .refl _ w)
    exact eq n t 0
  exact exactlyRow.mpr ((Beta.app .refl ex).trans (leftLaw _ _ _ _).symm)

theorem stationary (c : Stages.Data) (q : Closed) (v : Beta (s ·ₗ X) X) :
    Fixed (diagonal c q) (loop c q s X) :=
  exactlyRow.mpr ((Beta.app .refl (loopCongr _ _ _ v).symm).trans (leftLaw _ _ _ _).symm)

theorem stationaryTransfer (a : DataOK c D)
    (v : ∀ x : Closed, Fixed s (U ·ₗ x))
    (fin : ¬ Infinite (diagonal c q)) (x y : Closed) (n : ¬ Beta (U ·ₗ x) (U ·ₗ y)) :
    ∀ t : Closed, Beta (loop c q s (U ·ₗ t)) D := by
  let L := DeedBox.Missed.post (supplier c q s) U
  have k (t : Closed) : Beta (L ·ₗ t) (loop c q s (U ·ₗ t)) :=
    (DeedBox.Missed.applyPost _ _ _).trans (supplierAt _ _ _ _)
  have fixed (t : Closed) := DeedBox.Missed.transport (k t).symm (stationary c q (v t))
  obtain ⟨z,m⟩ := Flexible.finite fin
  have g (t u : Closed) : Beta (loop c q s (U ·ₗ t)) (loop c q s (U ·ₗ u)) :=
    (k _).symm.trans (((m _ _ (fixed z) (fixed t)).symm.trans (m _ _ (fixed z) (fixed u))).trans (k _))
  intro t
  apply (g t x).trans
  apply (fixedTests a (stationary c q (v x))).1.mp
  apply Classical.byContradiction
  intro b
  have u (i : Nat) (j : Closed) : Beta (it s i (U ·ₗ j)) (U ·ₗ j) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact (Beta.app .refl ih).trans (v j)
  have h : Avoids c q s (U ·ₗ x) :=
    fun i w => b ((Beta.app .refl (loopCongr _ _ _ (u i x))).symm.trans w)
  obtain ⟨i,p⟩ := recoverAlong h (.app (g x y) .refl)
  exact n ((u i x).symm.trans (p.trans (u i y)))

#print axioms exactFixed
#print axioms stationaryTransfer

theorem earlyReset (a : DataOK c D) (q b x : Closed)
    (e : ∀ t : Closed, Beta (q ·ₗ t) core) :
    Beta (loop c q (const b) x) D := by
  have f := stationary c q (s := const b) (X := b) (constApply b b)
  have w := (fixedTests a f).1.mp (e _)
  have h := (loopCongr c q (const b) (constApply b x)).trans w
  exact (leftLaw _ _ _ _).trans ((Beta.app (alias c (e _)) h).trans a.fixed)

theorem oneOrMore (a : DataOK c D) (q : Closed) :
    (∀ x, Beta (loop c q I x) D) ∨
    (∃ j, Escape c q (fun t => Beta t D) j) := by
  by_cases z : ∀ x, Beta (loop c q I x) D
  · exact .inl z
  exact .inr (overflow a (Classical.not_forall.mp z).choose_spec)

theorem exceptional (a : DataOK c D) (fin : ¬ Infinite (diagonal c q))
    (many : ¬ Unique (diagonal c q)) :
    ∃ U, Fixed (diagonal c q) U ∧ ¬ Beta (q ·ₗ U) core ∧
      (∀ i, Beta (U ·ₗ key i) (D ·ₗ key i)) ∧
      ¬ Beta (U ·ₗ I) (D ·ₗ I) ∧ ∀ x, ¬ Beta (U ·ₗ I) (loop c q I x ·ₗ I) := by
  obtain ⟨_,f,g⟩ := allCollapse a fin
  have u : ¬ ∀ t, Fixed (diagonal c q) t → Beta t D := fun v => many ⟨D,f,v⟩
  obtain ⟨t,v⟩ := Classical.not_forall.mp u
  have b : Fixed (diagonal c q) t := Classical.byContradiction (fun n => v (fun h => (n h).elim))
  have s := fixedTests a b
  have w : ¬ Beta (t ·ₗ I) (D ·ₗ I) := fun h => v (fun _ => s.2.mp h)
  exact ⟨t,b,fun h => v (fun _ => s.1.mp h),oneTuple a ⟨0,b⟩,w,
    fun x k => w (k.trans (.app (g x) .refl))⟩

structure Result (c : Stages.Data) (D : Closed) : Prop where
  dataOK : DataOK c D
  common : ∀ q x, Periodic (diagonal c q) x → ∀ i, Beta (x ·ₗ key i) (D ·ₗ key i)
  default : ∀ q, Fixed (diagonal c q) D ↔ Beta (q ·ₗ D) core
  hidden : ∀ q x, Fixed (diagonal c q) x →
    (Beta (q ·ₗ x) core ↔ Beta x D) ∧ (Beta (x ·ₗ I) (D ·ₗ I) ↔ Beta x D)
  recursion : ∀ q s x : Closed, Beta (loop c q s x)
    (switch c (q ·ₗ loop c q s x) ·ₗ loop c q s (s ·ₗ x))
  reads : ∀ q s x y, Avoids c q s x → Beta (loop c q s x ·ₗ I) (loop c q s y ·ₗ I) →
    ∃ n, Beta (it s n x) (it s n y)
  dynamics : ∀ q s x, ¬ Beta (q ·ₗ loop c q s x) core →
    (Fixed (diagonal c q) (loop c q s x) ↔
      SameLabels c q s x ∧ ∃ n, Beta (it s n x) (it s (n+1) x))
  fixed : ∀ q x, Fixed (diagonal c q) (loop c q I x)
  tested : ∀ q x y, Beta (loop c q I x ·ₗ I) (loop c q I y ·ₗ I) ↔
    Beta x y ∨ (Beta (loop c q I x) D ∧ Beta (loop c q I y) D)
  miss : ∀ q x, ¬ Beta (loop c q I x) D → ∀ (P : Closed → Prop), Histories.Search P →
    DeedBox.Missed.ClosedUnder P → ¬ P (loop c q I x) → ∃ j, Escape c q P j
  moving : ∀ q, ¬ Beta (q ·ₗ D) core → Escape c q (fun t => Beta t D) (supplier c q I)
  split : ∀ q, (∀ x, Beta (loop c q I x) D) ∨ (∃ j, Escape c q (fun t => Beta t D) j)
  finite : ∀ q, ¬ Infinite (diagonal c q) →
    Beta (q ·ₗ D) core ∧ Fixed (diagonal c q) D ∧ ∀ x, Beta (loop c q I x) D
  extra : ∀ q, ¬ Infinite (diagonal c q) → ¬ Unique (diagonal c q) →
    ∃ U, Fixed (diagonal c q) U ∧ ¬ Beta (q ·ₗ U) core ∧
      (∀ i, Beta (U ·ₗ key i) (D ·ₗ key i)) ∧
      ¬ Beta (U ·ₗ I) (D ·ₗ I) ∧ ∀ x, ¬ Beta (U ·ₗ I) (loop c q I x ·ₗ I)
  transfer : ∀ q s U, (∀ x, Fixed s (U ·ₗ x)) → ¬ Infinite (diagonal c q) →
    ∀ x y, ¬ Beta (U ·ₗ x) (U ·ₗ y) → ∀ t, Beta (loop c q s (U ·ₗ t)) D
  tuple : ∀ q, ConstantOnTuple q D →
    (Unique (diagonal c q) ↔ Beta (q ·ₗ D) core) ∧
    (Infinite (diagonal c q) ↔ ¬ Beta (q ·ₗ D) core)

theorem complete (a : DataOK c D) : Result c D := by
  refine ⟨a,fun _ _ => oneTuple a,fun _ => fixedBase a,fun _ _ => fixedTests a,
    leftLaw c,fun _ _ _ _ => recoverAlong,fun _ _ _ => exactFixed,
    allLoops c,exactKernel a,?_,fun _ => noD a,oneOrMore a,fun _ => allCollapse a,
    fun _ => exceptional a,fun _ _ _ => stationaryTransfer a,tupleOutcome a⟩
  intro q x h P
  exact escape (fun n => h ((fixedTests a (allLoops _ _ _)).1.mp n))

theorem diagonalResult : ∃ c D, Result c D := by
  obtain ⟨E,v⟩ := closedProbes
  refine ⟨Loom.raw E,Loom.memory E,complete ?_⟩
  unfold DataOK
  rw [initial]
  exact v

#print axioms earlyReset
#print axioms exceptional
#print axioms complete
#print axioms diagonalResult

end
end FrontierResearch.W27
```
