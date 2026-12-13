import FrontierResearch.DuplicationGroups.Calls

/-! The bare layer equation can fail, but the equation after application
    to F suffices when all surviving occurrences are used in full calls. -/
namespace FrontierResearch.DuplicationGroups.Context
open T Factor BohmSeed Bohm Generator AllPoints Recurrence Probes Width Calls
open FixedDescent.CanonicalSeeds (program step)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {F G : Closed} {f : A → Option Nat} {g : B → Option Nat}
variable {a b : T A} {s t : A → T B} {i : Nat}

theorem readPackOpen (P : Closed) (z : T A) :
    Beta (openPack z ·ₗ closedIn run ·ₗ closedIn (dataTerm (compile P))) (closedIn P ·ₗ z) := by
  unfold openPack
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [sub,cancel]
  change Beta (run ·ₗ z ·ₗ _) _
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub,up]
  apply Beta.trans Beta.root
  simp only [sub,cancel]
  exact .app (weaken ((decode _).trans (compileSound P)) Empty.elim) .refl

theorem unfoldCall (F : Closed) (i : Nat) (x : T A) :
    Beta (call F i (layer (compile program) i x)) (closedIn F ·ₗ call F i x) := by
  let z := Tail.readSeed program i x
  have p : layer (compile program) i x = const (openPack z) := by
    simp only [layer,emit,openPack,z,Tail.readSeed,closedIn,dataTerm,ren,renFold,tagRen]
    rfl
  have d : Beta (closedIn program : T A) (closedIn step) :=
    weaken (constApply step U) Empty.elim
  rw [p]
  apply (Beta.app (.app (.app (constApply (openPack z) (closedIn (tag i))) .refl) .refl)
    (.refl (m := closedIn F))).trans
  apply (Beta.app ((readPackOpen program z).trans (.app d .refl)) .refl).trans
  change Beta (lam (lam (var none ·ₗ (var (some none) ·ₗ var none))) ·ₗ z ·ₗ closedIn F) _
  apply (Beta.app .root .refl).trans
  simp only [sub,up,plug]
  apply Beta.trans .root
  rw [sub,sub,sub,cancel]
  exact .refl

def Safe (F : Closed) (f : A → Option Nat) (a : T A) :=
  ∃ b, Beta a b ∧ Full F f b

theorem ofFull (h : Full F f a) : Safe F f a := ⟨_,.refl,h⟩

theorem back (h : Beta a b) (q : Safe F f b) : Safe F f a := by
  obtain ⟨_,k,w⟩ := q
  exact ⟨_,h.trans k,w⟩

theorem safeApp (h : Safe F f a) (k : Safe F f b) : Safe F f (a ·ₗ b) := by
  obtain ⟨_,d,l⟩ := h
  obtain ⟨_,e,w⟩ := k
  exact ⟨_,.app d e,.app l w⟩

theorem safeRen {u : A → B} (h : Safe F f a) (p : ∀ x, g (u x) = f x) :
    Safe F g (ren u a) := by
  obtain ⟨_,d,w⟩ := h
  exact ⟨_,weaken d u,Calls.rename w p⟩

theorem pull {y : T B} {r : B → A} (h : Safe F f (ren r y))
    (p : ∀ x, g x = f (r x)) : Safe F g y := by
  obtain ⟨_,d,w⟩ := h
  obtain ⟨_,l,k⟩ := churchRosser.mp d
  obtain ⟨_,j,e⟩ := unrename _ l
  exact ⟨_,j.sound,Calls.reflect (keepRed w k) e.symm p⟩

theorem fillFull {u : A → T B} (h : Full F f a)
    (o : ∀ x, f x = none → Safe F g (u x))
    (m : ∀ x i, f x = some i → Safe F g (call F i (u x))) : Safe F g (sub u a) := by
  induction h generalizing B with
  | ordinary d => exact o _ d
  | marked d l =>
    rw [callSub,sub]
    exact back (atArg l.sound.symm _) (m _ _ d)
  | app _ _ ih jh => exact safeApp (ih o m) (jh o m)
  | @lam A f _ _ ih =>
    have v : ∀ x, Copies.lift f x = none → Safe F (Copies.lift g) (up u x) := by
      rintro (_|x) d
      · exact ofFull (.ordinary rfl)
      · exact safeRen (o x d) (fun _ => rfl)
    have k := ih v (by
      rintro (_|x) i d
      · cases d
      rw [up,← callRen]
      exact safeRen (m _ _ d) (fun _ => rfl))
    obtain ⟨_,l,w⟩ := k
    exact ⟨_,.lam l,.lam w⟩

theorem noMarks (F : Closed) (m : T B) : Full F (fun _ => none) m := by
  induction m with
  | var => exact .ordinary rfl
  | app _ _ l q => exact .app l q
  | @lam B _ ih =>
    apply Full.lam
    have d : Copies.lift (fun _ : B => none) = fun _ => none := by
      funext x; cases x <;> rfl
    rw [d]; exact ih

theorem fullClosed (F : Closed) (f : A → Option Nat) (Y : Closed) :
    Full F f (closedIn Y) :=
  Calls.rename (noMarks F Y) (fun x => nomatch x)

theorem applySub (h : Beta a b) (u : A → T B) : Beta (sub u a) (sub u b) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact (subRed u l).sound.trans (subRed u r).sound.symm

theorem agree (h : Full F f a)
    (o : ∀ x, f x = none → Beta (s x) (t x))
    (m : ∀ x i, f x = some i → Beta (call F i (s x)) (call F i (t x))) :
    Beta (sub s a) (sub t a) := by
  induction h generalizing B with
  | ordinary d => exact o _ d
  | marked d l =>
    rw [callSub,callSub,sub,sub]
    exact (atArg l.sound.symm _).trans ((m _ _ d).trans (atArg l.sound _))
  | app _ _ ih jh => exact .app (ih o m) (jh o m)
  | lam _ ih =>
    apply Beta.lam
    apply ih
    · rintro (_|x) d
      · exact .refl
      · exact weaken (o x d) some
    · rintro (_|x) i d
      · cases d
      rw [up,up,← callRen,← callRen]
      exact weaken (m _ _ d) some

end FrontierResearch.DuplicationGroups.Context
