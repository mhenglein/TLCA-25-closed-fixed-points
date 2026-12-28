# A third observation can realize any auxiliary action · Lean input

28 December 2026 · [Reproduction](suppliers-replay.md)

[Argument](suppliers.md). Append this exact fragment to the [base input](../keys28/ClosedKeys.md). The hash is for this fragment. The manifest hashes the complete input. No claim of a general fixed count.

SHA-256 `9074f51562aa7053643615a3a2857592085b54f679613c49af0311628d0f0f6d`

```lean
namespace FrontierResearch.K28.Moves
open T Factor Recurrence Injective Bohm Conclusion
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A C : Type} {F : Bool → Closed} {H D X Y U V B : Closed}

def probe (i : Bool) : Closed := box (key i) K
def outlet : Closed := box I (const I)

def read (X : T A) := lam (ren some X ·ₗ box (var none) K)
def write (X z : T A) : T A :=
  lam (snd (var none) ·ₗ (ren some X ·ₗ fst (var none)) ·ₗ ren some z)
def code (D : Closed) : Closed := lam (write (closedIn D) (var none))
def run (H B : Closed) : Closed :=
  lam (write (closedIn H ·ₗ read (var none)) (closedIn B ·ₗ (var none ·ₗ closedIn outlet)))

theorem subRead (v : A → T C) (x : T A) : sub v (read x) = read (sub v x) := by
  simp only [read,sub,subBox,BohmSeed.shift,K,up]
  rfl

theorem subWrite (v : A → T C) (x z : T A) :
    sub v (write x z) = write (sub v x) (sub v z) := by
  simp only [write,snd,fst,sub,BohmSeed.shift,K,up,const,I,ren]
  rfl

theorem writeCongr {x y z w : Closed} (a : Beta x y) (b : Beta z w) :
    Beta (write x z) (write y w) :=
  .lam (.app (.app .refl (.app (weaken a some) .refl)) (weaken b some))

theorem codeBeta (d z : Closed) : Beta (code d ·ₗ z) (write d z) := by
  refine .trans .root ?_
  simp only [subWrite,closedSub,closedSelf,sub,plug]
  exact .refl

theorem readAt (x t : Closed) : Beta (read x ·ₗ t) (x ·ₗ box t K) := by
  refine .trans .root ?_
  simp only [sub,cancel,subBox,K,up,plug]
  exact .refl

theorem runBeta (h b x : Closed) :
    Beta (run h b ·ₗ x) (write (h ·ₗ read x) (b ·ₗ (x ·ₗ outlet))) := by
  refine .trans .root ?_
  simp only [subWrite,subRead,sub,plug,closedSub,closedSelf]
  exact .refl

theorem writeAt (x z p : Closed) :
    Beta (write x z ·ₗ p) (snd p ·ₗ (x ·ₗ fst p) ·ₗ z) := by
  refine .trans .root ?_
  simp only [snd,fst,sub,cancel,plug,K,up,const,I,ren]
  exact .refl

theorem writeProbe (x z : Closed) (i : Bool) : Beta (write x z ·ₗ probe i) (x ·ₗ key i) := by
  apply (writeAt _ _ _).trans
  apply (Beta.app (Beta.app (sndBox _ _) (Beta.app .refl (fstBox _ _))) .refl).trans
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem writeOut (x z : Closed) : Beta (write x z ·ₗ outlet) z := by
  apply (writeAt _ _ _).trans
  apply (Beta.app (Beta.app (sndBox _ _) .refl) .refl).trans
  exact (Beta.app (constApply _ _) .refl).trans Beta.root

def Supplied (p : Bool → Closed) (v : Bool → Closed) :=
  ∃ X : Closed, ∀ i, Beta (X ·ₗ p i) (v i)

theorem unchanged (v : Bool → Closed) : Supplied key v ↔ Supplied probe v := by
  constructor
  · rintro ⟨x,a⟩
    exact ⟨write x I,fun i => (writeProbe x I i).trans (a i)⟩
  · rintro ⟨x,a⟩
    exact ⟨read x,fun i => (readAt x (key i)).trans (a i)⟩

theorem codeOut (d z : Closed) : Beta (code d ·ₗ z ·ₗ outlet) z :=
  (Beta.app (codeBeta _ _) .refl).trans (writeOut _ _)
theorem codeProbe (d z : Closed) (i : Bool) :
    Beta (code d ·ₗ z ·ₗ probe i) (d ·ₗ key i) :=
  (Beta.app (codeBeta _ _) .refl).trans (writeProbe _ _ _)

theorem inj (d x y : Closed) : Beta (code d ·ₗ x) (code d ·ₗ y) ↔ Beta x y :=
  ⟨fun h => (codeOut d x).symm.trans ((Beta.app h .refl).trans (codeOut d y)),
   fun h => .app .refl h⟩

def Fibre (d x : Closed) := ∀ i, Beta (x ·ₗ probe i) (d ·ₗ key i)

theorem eval (v : Spectrum F H D) (b x : Closed) (i : Bool) :
    Beta (run H b ·ₗ x ·ₗ probe i) (F i ·ₗ (x ·ₗ probe i)) :=
  (Beta.app (runBeta _ _ _) .refl).trans
    ((writeProbe _ _ _).trans ((v.equation _ _).trans (.app .refl (readAt _ _))))

theorem out (h b x : Closed) :
    Beta (run h b ·ₗ x ·ₗ outlet) (b ·ₗ (x ·ₗ outlet)) :=
  (Beta.app (runBeta _ _ _) .refl).trans (writeOut _ _)

theorem advance (v : Spectrum F H D) (b : Closed) (p : Fibre D X) :
    Beta (run H b ·ₗ X) (code D ·ₗ (b ·ₗ (X ·ₗ outlet))) := by
  apply (runBeta _ _ _).trans
  apply Beta.trans _ (codeBeta _ _).symm
  apply writeCongr _ .refl
  exact (v.fibre _).mpr (fun i => (readAt _ _).trans (p i))

theorem conjugate (v : Spectrum F H D) (b x : Closed) :
    Beta (run H b ·ₗ (code D ·ₗ x)) (code D ·ₗ (b ·ₗ x)) :=
  (advance v b (codeProbe D x)).trans (.app .refl (.app .refl (codeOut _ _)))

theorem iterates {h p b : Closed} (e : ∀ x : Closed, Beta (h ·ₗ x ·ₗ p) (b ·ₗ (x ·ₗ p)))
    (n : Nat) (x : Closed) : Beta (it h n x ·ₗ p) (it b n (x ·ₗ p)) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (e _).trans (.app .refl ih)

theorem powers (v : Spectrum F H D) (b : Closed) (n : Nat) (x : Closed) :
    Beta (it (run H b) n (code D ·ₗ x)) (code D ·ₗ it b n x) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Beta.app .refl ih).trans (conjugate v _ _)

theorem inFibre (v : Spectrum F H D) (p : Periodic (run H B) X) : Fibre D X := by
  obtain ⟨n,h⟩ := p
  apply (v.allTuples (fun i => X ·ₗ probe i)).mp
  refine ⟨(unchanged _).mpr ⟨X, fun _ => .refl⟩,fun i => ⟨n,?_⟩⟩
  exact (iterates (fun y => eval v B y i) n.succ X).symm.trans (.app h .refl)

theorem exactOrbit (v : Spectrum F H D) (p : Fibre D X) (b : Closed) (n : Nat) :
    Beta (it (run H b) (n+1) X) (code D ·ₗ it b (n+1) (X ·ₗ outlet)) := by
  rw [Nat.add_comm n 1,itAdd,itAdd]
  exact (itCongr .refl _ (advance v b p)).trans (powers v _ _ _)

theorem exactCount (v : Spectrum F H D) (b : Closed) (n : Nat) (x : Closed) :
    Beta (it (run H b) (n+1) x) x ↔
      Beta x (code D ·ₗ (x ·ₗ outlet)) ∧ Beta (it b (n+1) (x ·ₗ outlet)) (x ·ₗ outlet) := by
  constructor
  · intro h
    have a := (iterates (out H b) (n+1) x).symm.trans (.app h .refl)
    exact ⟨h.symm.trans ((exactOrbit v (inFibre v ⟨n,h⟩) b n).trans (.app .refl a)),a⟩
  · rintro ⟨u,a⟩
    exact (itCongr .refl _ u).trans ((powers v _ _ _).trans ((Beta.app .refl a).trans u.symm))

theorem exactCode (v : Spectrum F H D) (b : Closed) (n : Nat) (z : Closed) :
    Beta (it (run H b) n (code D ·ₗ z)) (code D ·ₗ z) ↔ Beta (it b n z) z :=
  ⟨fun h => (inj _ _ _).mp ((powers v _ _ _).symm.trans h),
    fun h => (powers v _ _ _).trans (.app .refl h)⟩

theorem single (v : Spectrum F H D) (z x : Closed) :
    Beta (run H (const z) ·ₗ x) (code D ·ₗ z) ↔ Fibre D x := by
  constructor
  · intro a i
    apply v.injective i
    have f : Beta (F i ·ₗ (D ·ₗ key i)) (D ·ₗ key i) :=
      (v.equation D i).symm.trans (.app v.fixed .refl)
    exact (eval v _ _ _).symm.trans
      ((Beta.app a .refl).trans ((codeProbe D z i).trans f.symm))
  · intro a
    exact (advance v _ a).trans (.app .refl (constApply _ _))

theorem unique (v : Spectrum F H D) (z x : Closed) :
    Periodic (run H (const z)) x ↔ Beta x (code D ·ₗ z) := by
  constructor
  · intro p
    have s := (single v z x).mpr (inFibre v p)
    have h := (single v z _).mpr (codeProbe D z)
    exact cancelPeriodic p ⟨0,h⟩ (s.trans h.symm)
  · intro a
    exact periodicCongr .refl a.symm ⟨0,(single v z _).mpr (codeProbe D z)⟩

#print axioms exactCount
#print axioms exactCode
#print axioms unique
/-- All auxiliary maps use the same two tests and the same two actions.
    The readback at 'outlet' works for every input and every period. -/
structure Uniform (F : Bool → Closed) (H D : Closed) : Prop where
  localActions : Spectrum F H D
  available : ∀ t, Supplied probe t ↔ Supplied key t
  joint : ∀ t, (Supplied probe t ∧ ∀ i, Periodic (F i) (t i)) ↔ ∀ i, Beta (t i) (D ·ₗ key i)
  suppliers : ∀ z, Fibre D (code D ·ₗ z)
  decode : ∀ z, Beta (code D ·ₗ z ·ₗ outlet) z
  inject : ∀ z w, Beta (code D ·ₗ z) (code D ·ₗ w) ↔ Beta z w
  equations : ∀ b x i, Beta (run H b ·ₗ x ·ₗ probe i) (F i ·ₗ (x ·ₗ probe i))
  move : ∀ b z, Beta (run H b ·ₗ (code D ·ₗ z)) (code D ·ₗ (b ·ₗ z))
  law : ∀ b n z, Beta (it (run H b) n (code D ·ₗ z)) (code D ·ₗ z) ↔ Beta (it b n z) z
  total : ∀ b n x, Beta (it (run H b) (n+1) x) x ↔
      Beta x (code D ·ₗ (x ·ₗ outlet)) ∧ Beta (it b (n+1) (x ·ₗ outlet)) (x ·ₗ outlet)
  reset : ∀ z x, Beta (run H (const z) ·ₗ x) (code D ·ₗ z) ↔ Fibre D x
  one : ∀ z x, Periodic (run H (const z)) x ↔ Beta x (code D ·ₗ z)

theorem oneTupleAllCounts : ∃ F H D, Uniform F H D := by
  obtain ⟨F,H,D,v⟩ := closedProbes
  refine ⟨F,H,D,v,fun t => (unchanged t).symm,?_,codeProbe D,codeOut D,inj D,
    eval v,conjugate v,exactCode v,exactCount v,single v,unique v⟩
  intro t
  rw [← unchanged]
  exact v.allTuples t

#print axioms oneTupleAllCounts
end FrontierResearch.K28.Moves
```
