# DoubleProbe.lean

Historical Lean input for related/parent-passive. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Generator
import FrontierResearch.Probes
/- Do just two CLOSED tests imply the open command law?
   For an arbitrary proposed normal target, or more generally a target
   rigid at the probes, the answer is yes. Lifting proof adapted
   from FrontierResearch.Relevant.Filling and FrontierResearch.Probes. -/
namespace FrontierResearch.DoubleProbe
open T Factor BohmSeed Probes Bohm
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A B D : Type} {m n : T A} {s t : A → T B} {i : Bool}

def probe (i : Bool) : T A := if i then loopZero ·ₗ loopZero else loopZero
theorem probeRen (i : Bool) (f : A → B) : ren f (probe i) = probe i := by
  cases i <;> rfl
theorem probeRigid (i : Bool) : Rigid (probe i : T A) := by
  have h : Rigid (loopZero : T A) :=
    inertRigid (s:=fun _ : Unit => loopZero) (fun _ => .inr rfl) ()
  cases i with
  | false => intro _ q; exact h q
  | true =>
    intro _ q
    change Par (loopZero ·ₗ loopZero) _ at q
    cases q with
    | app a b => rw [h a,h b]; rfl

def Filling (i : Bool) (s : A → T B) := ∀ x, (∃ y, s x = var y) ∨ s x = probe i

theorem Filling.lift (a : Filling i s) : Filling i (up s) := by
  rintro (_ | x)
  · exact .inl ⟨_,rfl⟩
  rcases a x with ⟨y,p⟩ | p
  · exact .inl ⟨some y,by rw [up,p]; rfl⟩
  · exact .inr (by rw [up,p,probeRen])

theorem Filling.rigid (a : Filling i s) (x : A) : Rigid (s x) := by
  rcases a x with ⟨y,p⟩ | p
  · rw [p]; exact rigidSpine _ 0
  · rw [p]; exact probeRigid _

theorem Filling.head (a : Filling i s) {b : T (Option B)} (e : sub s m = lam b) :
    ∃ p, m = lam p := by
  cases m with
  | lam p => exact ⟨_,rfl⟩
  | app => cases e
  | var x =>
    rw [sub] at e
    rcases a x with ⟨_,p⟩ | p
    · rw [p] at e; cases e
    · rw [p] at e; cases i <;> cases e

/-- A contraction cannot straddle the boundary of an inserted marker. -/
theorem Filling.step (a : Filling i s) {z : T B} (p : Par (sub s m) z) :
    ∃ n, Par m n ∧ sub s n = z := by
  induction m generalizing B with
  | var x => exact ⟨_,.refl _,(a.rigid x p).symm⟩
  | lam _ ih =>
    cases p with
    | lam l =>
      obtain ⟨_,h,d⟩ := ih a.lift l
      exact ⟨_,.lam h,congrArg lam d⟩
  | app l r ih jh =>
    rw [sub] at p
    generalize eq : sub s l = u at p
    cases p with
    | app f g =>
      rw [← eq] at f
      obtain ⟨_,b,k⟩ := ih a f
      obtain ⟨_,c,d⟩ := jh a g
      exact ⟨_,.app b c,by rw [sub,k,d]⟩
    | root f g =>
      obtain ⟨_,rfl⟩ := a.head eq
      have y := Par.lam f
      rw [← eq] at y
      obtain ⟨_,b,k⟩ := ih a y
      obtain ⟨_,c,d⟩ := jh a g
      cases b with
      | lam b =>
        exact ⟨_,.root b c,by rw [contractSub,d,lam.inj k]⟩

theorem Filling.pull (a : Filling i s) {z : T B} (p : Red (sub s m) z) :
    ∃ n, Red m n ∧ sub s n = z := by
  generalize e : sub s m = y at p
  induction p generalizing m with
  | refl => exact ⟨_,.refl,e⟩
  | step p _ ih =>
    rw [← e] at p
    obtain ⟨_,b,k⟩ := a.step p
    obtain ⟨_,c,d⟩ := ih k
    exact ⟨_,.step b c,d⟩

structure Two (s t : A → T B) : Prop where
  shape : ∀ a, ((∃ x, s a = var x) ∧ t a = s a) ∨ (s a = probe false ∧ t a = probe true)
  inj : ∀ x y, s x = s y → x = y

theorem Two.lift (a : Two s t) : Two (up s) (up t) := by
  constructor
  · rintro (_|x)
    · exact .inl ⟨⟨_,rfl⟩,rfl⟩
    rcases a.shape x with ⟨⟨y,e⟩,f⟩|⟨e,f⟩
    · left; rw [up,up,f,e]; exact ⟨⟨_,rfl⟩,rfl⟩
    · right; rw [up,up,e,f,probeRen,probeRen]; exact ⟨rfl,rfl⟩
  · rintro (_|x) (_|y) e
    · rfl
    · rw [up,up] at e; cases h : s y <;> rw [h] at e <;> cases e
    · rw [up,up] at e; cases h : s x <;> rw [h] at e <;> cases e
    · exact congrArg some (a.inj x y (Generator.renInj some (fun _ _ => Option.some.inj) e))

theorem Two.agree (a : Two s t) (x : A) (q : normal (s x) = true) : t x = s x := by
  rcases a.shape x with b|b
  · exact b.2
  · rw [b.1] at q; cases q

theorem Two.var (a : Two s t) (x : A)
    (p : s x = sub s n) (q : t x = sub t n) : T.var x = n := by
  cases n with
  | var y => exact congrArg T.var (a.inj x y p)
  | lam =>
    rcases a.shape x with ⟨⟨_,e⟩,_⟩|⟨e,_⟩ <;> rw [e] at p <;> cases p
  | app l r =>
    rcases a.shape x with ⟨⟨_,e⟩,_⟩|⟨e,f⟩
    · rw [e] at p; cases p
    rw [e] at p
    rw [f] at q
    have d : sub s l = tag 1 := (T.app.inj p.symm).1
    have w : sub t l = loopZero := (T.app.inj q.symm).1
    have h := normalUnchanged (s:=s) (t:=t) (m:=l) (by rw [d]; rfl) a.agree
    rw [d,w] at h; cases h

theorem joint (a : Two s t) (p : sub s m = sub s n)
    (q : sub t m = sub t n) : m = n := by
  induction m generalizing B with
  | var x => exact a.var x p q
  | app l r ih jh =>
    cases n with
    | var x => exact (a.var x p.symm q.symm).symm
    | app u v =>
      obtain ⟨e,f⟩ := T.app.inj p
      obtain ⟨w,z⟩ := T.app.inj q
      rw [ih a e w,jh a f z]
    | lam => cases p
  | lam l ih =>
    cases n with
    | var x => exact (a.var x p.symm q.symm).symm
    | app => cases p
    | lam => exact congrArg T.lam (ih a.lift (T.lam.inj p) (T.lam.inj q))

abbrev sample (i : Bool) (x : T Unit) : Closed := sub (fun _ => probe i) x
variable {x y : T Unit}

theorem one (b : Beta (sample i x) (sample i y))
    (h : Rigid (sample i y)) : ∃ w, Red x w ∧ sample i w = sample i y := by
  obtain ⟨_,u,v⟩ := churchRosser.mp b
  rw [h.eq v] at u
  have a : Filling i (fun _ : Unit => (probe i : Closed)) := fun _ => .inr rfl
  exact a.pull u

theorem two (b : ∀ i, Beta (sample i x) (sample i y))
    (h : ∀ i, Rigid (sample i y)) : Red x y := by
  obtain ⟨l,a,p⟩ := one (b false) (h false)
  obtain ⟨r,c,q⟩ := one (b true) (h true)
  obtain ⟨u,v,w⟩ := a.confluent c
  have left : Red (sample false l) (sample false u) := subRed _ v
  have right : Red (sample true r) (sample true u) := subRed _ w
  rw [p] at left
  rw [q] at right
  have e : Two (fun _ : Unit => (probe false : Closed)) (fun _ => probe true) :=
    ⟨fun _ => .inr ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
  have g : u = y := joint e (Rigid.eq (h false) left) (Rigid.eq (h true) right)
  exact g ▸ a.trans v

theorem filled (a : Rigid y) (i : Bool) : Rigid (sample i y) := by
  have h : Filling i (fun _ : Unit => (probe i : Closed)) := fun _ => .inr rfl
  intro t p
  obtain ⟨_,k,q⟩ := h.step p
  cases a k
  exact q.symm

theorem exactOpen (a : Rigid y)
    (u : Beta (sub (fun _ => omegaTerm) x) (sub (fun _ => omegaTerm) y))
    (v : Beta (sub (fun _ => omegaTerm ·ₗ omegaTerm) x)
              (sub (fun _ => omegaTerm ·ₗ omegaTerm) y)) : Red x y := by
  apply two _ (filled a)
  rintro (_|_)
  · exact u
  · exact v

#print axioms exactOpen
end FrontierResearch.DoubleProbe


```
