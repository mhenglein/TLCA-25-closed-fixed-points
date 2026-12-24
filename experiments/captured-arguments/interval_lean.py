"""Word records and a finite sufficient set of views. Emit Lean on stdin."""
print(r"""import FrontierResearch.VisibleRecursion.Dilation
open FrontierResearch FrontierResearch.T
open FrontierResearch.BohmView FrontierResearch.BohmSeed FrontierResearch.Bohm
open FrontierResearch.VisibleRecursion FrontierResearch.VisibleRecursion.Time
open FrontierResearch.VisibleRecursion.Dilation
open FrontierResearch.Injective (it itAdd)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
namespace Interval
abbrev Obs := View Empty
variable {F S D X Y H : Closed} {n k h b r j d : Nat}

-- D y x uses t(x,y).  Both binders have literal beta steps.
def swap (t : T Bool) : Closed :=
  lam (lam (sub (fill (var none) (var (some none))) t))

theorem fireSwap (t : T Bool) (y x : Closed) :
    Red (swap t ·ₗ y ·ₗ x) (sub (fill x y) t) := by
  refine Red.trans (.app Generator.fire .refl) ?_
  simp only [sub,subFill,up,plug]
  refine Red.trans Generator.fire ?_
  rw [subFill,sub,cancel]
  exact .refl

def Two (F S D : Closed) (n : Nat) :=
  ∀ x : Closed, Beta (D ·ₗ S ·ₗ x) (it F n x) ∧ Beta (D ·ₗ x ·ₗ S) (it F n x)

-- The conclusion concerns an arbitrary family of observations on H.
-- The sufficient information is tested on the operator before it sees S.
def Enough (H T S : Closed) (p : Nat) (want : Obs → Prop) :=
  ∀ q : Closed, (∀ v, Within p T v → Reads q v) →
    ∀ o, want o → Reads (H ·ₗ (q ·ₗ S)) o

def Works (F S D : Closed) (h b n : Nat) :=
  ∀ (H : Closed) (p k : Nat) (want : Obs → Prop),
    Enough H (D ·ₗ S) S p want → p + b ≤ h * k →
    ∀ (x : Closed) (o : Obs), want o → Reads (H ·ₗ it F (k+n) x) o

theorem uniform (a : ¬ Infinite F) (h : Nat) :
    ∃ S c b, Fixed F S ∧ ∀ n ≥ c, ∃ D, Two F S D n ∧ Works F S D h b n := by
  obtain ⟨s,hs,⟨c,t⟩,⟨b,slow⟩⟩ := Dilation.arbitrary a h
  refine ⟨s,c,b,hs,?_⟩
  intro n hn
  obtain ⟨u,f⟩ := t n hn
  have two : Two F s (swap u) n := fun x =>
    ⟨(fireSwap u s x).sound.trans (f x).1,(fireSwap u x s).sound.trans (f x).2⟩
  refine ⟨_,two,?_⟩
  intro H p k want enough cost x o ok
  have read := enough (swap u ·ₗ it F k x)
    (fun v get => eventual (slow (swap u) v p k get cost x)) o ok
  rw [itAdd]
  exact Observes.beta read (.app .refl (two _).2)

theorem finiteBudget {T : Closed} (v : List Obs) (a : ∀ x ∈ v, Reads T x) :
    ∃ p, ∀ x ∈ v, Within p T x := by
  induction v with
  | nil => exact ⟨0, by simp⟩
  | cons y l ih =>
    obtain ⟨p,e⟩ := budget (a y (by simp))
    obtain ⟨q,f⟩ := ih (fun x hx => a x (by simp [hx]))
    refine ⟨max p q,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | z
    · exact extend e (Nat.le_max_left ..)
    · exact extend (f x z) (Nat.le_max_right ..)

theorem finiteTransfer (w : Works F S D 1 b n)
    (want : Obs → Prop) (v : List Obs) (a : ∀ x ∈ v, Reads (D ·ₗ S) x)
    (suf : ∀ q : Closed, (∀ x ∈ v, Reads q x) →
      ∀ o, want o → Reads (H ·ₗ (q ·ₗ S)) o) :
    ∃ k₀, ∀ k ≥ k₀, ∀ (x : Closed) (o : Obs), want o → Reads (H ·ₗ it F (k+n) x) o := by
  obtain ⟨p,e⟩ := finiteBudget v a
  exact ⟨p+b,fun k hk => w H p k want
    (fun q r => suf q (fun x hx => r x (e x hx))) (by omega)⟩

#print axioms fireSwap
#print axioms uniform
#print axioms finiteTransfer
end Interval
open FrontierResearch.Factor
open FrontierResearch.Bohm
set_option autoImplicit false
namespace WordGate
variable {A : Type}
def sndK : T A := lam (lam (var none))
def thunk (x : T A) := lam (var none ·ₗ ren some x)
def dropped (x : T A) := lam (ren some x)
def stepK (a m : T A) := sndK ·ₗ a ·ₗ m

theorem returnK (a m : T A) : Red (stepK a m) m := by
  refine Red.trans (.app Generator.fire .refl) ?_
  exact Generator.fire

theorem feed (x y : T A) : Red (thunk x ·ₗ y) (y ·ₗ x) := by
  refine Red.trans Generator.fire ?_
  simp only [sub, plug, cancel]; exact .refl

theorem ignore (x y : T A) : Red (dropped x ·ₗ y) x := by
  refine Red.trans Generator.fire ?_
  rw [cancel]; exact .refl

def gate (a s n : T A) :=
  stepK a (thunk (dropped (stepK a n))) ·ₗ thunk s

theorem dispatch (a s n : T A) : Red (gate a s n) n := by
  refine Red.trans (.app (returnK _ _) .refl) ?_
  exact (feed _ _).trans ((feed _ _).trans ((ignore _ _).trans (returnK _ _)))

def nest (m : T A) : List (T A) → T A
  | [] => m
  | v :: l => stepK v (nest m l)

theorem liftGate (a s m : T A) (l : List (T A)) :
    Red (gate a s (nest m l)) m := by
  refine (dispatch ..).trans ?_
  induction l with
  | nil => exact .refl
  | cons _ _ ih => exact (returnK ..).trans ih

theorem clear (a s : T (Option (Option A))) (l : List (T (Option (Option A)))) :
    Red (lam (lam (gate a s (nest (var none : T (Option (Option A))) l))))
      sndK :=
  .lam (.lam (liftGate ..))

variable {u v x y z : T A}
theorem rigidOper (a : Rigid (u ·ₗ v)) (b : Rigid x) : Rigid (u ·ₗ v ·ₗ x) := by
  intro _ k
  cases k with
  | app p q => rw [a p,b q]

theorem recordRed (a : Rigid (u ·ₗ v)) (d : Red (u ·ₗ v ·ₗ x) z) :
    ∃ y, z = u ·ₗ v ·ₗ y ∧ Red x y := by
  generalize e : u ·ₗ v ·ₗ x = m at d
  induction d generalizing x with
  | refl => exact ⟨_,e.symm,.refl⟩
  | step p _ ih =>
    rw [←e] at p
    cases p with
    | app j k =>
      obtain ⟨_,f,g⟩ := ih (by rw [a j])
      exact ⟨_,f,.step k g⟩

theorem recordCancel (a : Rigid (u ·ₗ v)) (h : Beta (u ·ₗ v ·ₗ x) (u ·ₗ v ·ₗ y)) :
    Beta x y := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  obtain ⟨_,e,r⟩ := recordRed a p
  obtain ⟨_,f,s⟩ := recordRed a q
  cases (T.app.inj (e.symm.trans f)).2
  exact r.sound.trans s.sound.symm

variable {a b : Closed}

theorem tagCancel (e : Beta (omegaTerm ·ₗ omegaTerm ·ₗ a)
    (omegaTerm ·ₗ omegaTerm ·ₗ b)) : Beta a b :=
  recordCancel (rigidOper omegaRigid omegaRigid) e

theorem recover (x : T A) : Red (thunk x ·ₗ lam (var none)) x :=
  (feed ..).trans Generator.fire

theorem readQ (e : Beta (thunk x) (thunk y)) : Beta x y :=
  (recover x).sound.symm.trans ((Beta.app e .refl).trans (recover y).sound)

def letter : Bool → T (Option (Option A))
  | true => var none
  | false => var (some none)

def prefixW (j : Bool) (a : Closed) :=
  lam (lam (letter j ·ₗ ren some (ren some a)))

def spell : List Bool → Closed
  | [] => lam (var none)
  | j :: v => prefixW j (spell v)

theorem normalW (w : List Bool) : normal (spell w) = true := by
  induction w with
  | nil => rfl
  | cons j _ ih =>
    cases j <;> simp only [spell,prefixW,letter,normal,normalRen,ih] <;> rfl

theorem pref {j k : Bool} (h : prefixW j a = prefixW k b) : j = k ∧ a = b := by
  have e := T.app.inj (T.lam.inj (T.lam.inj h))
  have f := congrArg (sub (plug (sndK : T (Option Empty)))) e.2
  rw [cancel,cancel] at f
  have g := congrArg (sub (plug a)) f
  rw [cancel,cancel] at g
  refine ⟨?_,g⟩
  cases j <;> cases k <;> first | rfl | cases e.1

theorem visible {l r : List Bool} (e : Beta (spell l) (spell r)) : l = r := by
  have d := rigidBeta (normalRigid (normalW _)) (normalRigid (normalW _)) e
  clear e
  induction l generalizing r with
  | nil => cases r with
    | nil => rfl
    | cons => cases d
  | cons _ _ ih => cases r with
    | nil => cases d
    | cons =>
      obtain ⟨rfl,h⟩ := pref d
      rw [ih h]

theorem hidden {l r : List Bool} (e : Beta (thunk (omegaTerm ·ₗ spell l))
    (thunk (omegaTerm ·ₗ spell r))) : l = r :=
  visible (recordCancel omegaRigid (readQ e))

#print axioms dispatch
#print axioms clear
#print axioms tagCancel
#print axioms visible
#print axioms hidden


open FrontierResearch.Directed.Budget
theorem transfer {i d : Nat} {t m n r : T A}
    (q : Rigid t) (a : Rounds i m t) (h : Red m r) (b : Rounds d n r) :
    Rounds (d+i) n t := by
  obtain ⟨_,c,e⟩ := rectangle a h
  cases q.eq e
  exact FrontierResearch.Directed.Budget.append b c

theorem carried {i d : Nat} {m n r : Closed} {l : List Bool}
    (a : Rounds i m (omegaTerm ·ₗ spell l)) (h : Red m r) (b : Rounds d n r) :
    Rounds (d+i) n (omegaTerm ·ₗ spell l) :=
  transfer (rigidOper omegaRigid (normalRigid (normalW _))) a h b

-- The statements use the *individual* records, without opening any binding.
theorem allDifferent {W : Type} (code : W → List Bool)
    (h : ∀ x y, code x = code y → x = y)
    (recQ recP : W → Closed) (a : ∀ j, Red (recQ j) (thunk (omegaTerm ·ₗ spell (code j))))
    (b : ∀ j, Red (recP j) (omegaTerm ·ₗ spell (code j))) :
    ∀ x y, (Beta (recQ x) (recQ y) ∨ Beta (recP x) (recP y)) → x = y := by
  intro x y u
  apply h
  rcases u with u|u
  · exact hidden ((a x).sound.symm.trans (u.trans (a y).sound))
  · exact visible (recordCancel omegaRigid
      ((b x).sound.symm.trans (u.trans (b y).sound)))
#print axioms carried
#print axioms allDifferent

end WordGate
""")
