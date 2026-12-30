# Fare.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Peaks.lean. §32. Can a long, unrestricted blue head
   finish force another firing of the designated red literal?
   Charge exactly a contraction of the entire literal call.
   At this point arbitrary outside neutral names may already be
   closed. All substitutions under binders remain in the syntax. -/
namespace Geometry.Fare
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Recurrence FrontierResearch.Factor
open Geometry.Split Geometry.Tags Geometry.Budget Geometry.Peaks
set_option autoImplicit false
local infixl:70 " ◇ " => T.app
variable {A B C : Type} {x y z u v : T A} {Q a b X Y Z U V W : Closed}
    {m k n : Nat} {s t : One}

inductive Toll (U : Closed) : {A : Type} → T A → T A → Nat → Prop where
  | root {A : Type} {c : T (Option A)} {x : T A} {n : Nat} :
      (lam c ◇ x = code U → 0 < n) →
      Toll U (lam c ◇ x) (sub (plug x) c) n
  | left {A : Type} {x y z : T A} {n : Nat} :
      Toll U x y n → Toll U (x ◇ z) (y ◇ z) n
  | right {A : Type} {x y z : T A} {n : Nat} :
      Toll U x y n → Toll U (z ◇ x) (z ◇ y) n
  | lam {A : Type} {x y : T (Option A)} {n : Nat} :
      Toll U x y n → Toll U (T.lam x) (T.lam y) n

inductive Paid (U : Closed) : Nat → T A → T A → Prop where
  | stop {x : T A} {n : Nat} : Paid U n x x
  | more {x y z : T A} {m k n : Nat} :
      Toll U x y m → Paid U k y z → m+k ≤ n → Paid U n x z

theorem Toll.par (p : Toll U x y n) : Par x y := by
  induction p with
  | root => exact Head.root.par
  | left _ h => exact .app h (.refl _)
  | right _ h => exact .app (.refl _) h
  | lam _ h => exact .lam h

theorem Paid.red (p : Paid U n x y) : Red x y := by
  induction p with
  | stop => exact .refl
  | more a _ _ h => exact .step a.par h

theorem Paid.bound (p : Paid U n x y) (l : n ≤ k) : Paid U k x y := by
  cases p with
  | stop => exact .stop
  | more a b d => exact .more a b (Nat.le_trans d l)

theorem Paid.join (p : Paid U n x y) (q : Paid U m y z) : Paid U (n+m) x z := by
  induction p with
  | stop => exact q.bound (by omega)
  | more a _ l ih => exact .more a (ih q) (by omega)

theorem Paid.free (p : Paid U n x y) (q : Paid U 0 y z) : Paid U n x z :=
  Nat.add_zero n ▸ p.join q

theorem Paid.left (p : Paid U n x y) (w : T A) : Paid U n (x ◇ w) (y ◇ w) := by
  induction p with
  | stop => exact .stop
  | more a _ l ih => exact .more (.left a) ih l

theorem Paid.right (p : Paid U n x y) (w : T A) : Paid U n (w ◇ x) (w ◇ y) := by
  induction p with
  | stop => exact .stop
  | more a _ l ih => exact .more (.right a) ih l

theorem Paid.abs {x y : T (Option A)} (p : Paid U n x y) :
    Paid U n (lam x) (lam y) := by
  induction p with
  | stop => exact .stop
  | more a _ l ih => exact .more (.lam a) ih l

theorem parFee (U : Closed) (r : Par x y) : ∃ n, Paid U n x y := by
  induction r with
  | var => exact ⟨0,.stop⟩
  | lam _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,q.abs⟩
  | app _ _ ih jh =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := jh
    exact ⟨_,(p.left _).join (q.right _)⟩
  | root _ _ ih jh =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := jh
    have pay {A : Type} {x : T (Option A)} {y : T A} :
        Paid U 1 (lam x ◇ y) (sub (plug y) x) :=
      .more (.root (n := 1) (fun _ => Nat.zero_lt_one)) (k := 0) .stop (by omega)
    exact ⟨_,((p.abs.left _).join (q.right _)).join pay⟩

theorem redFee (U : Closed) (r : Red x y) : ∃ n, Paid U n x y := by
  induction r with
  | refl => exact ⟨0,.stop⟩
  | step a _ ih =>
    obtain ⟨_,p⟩ := parFee U a
    obtain ⟨_,q⟩ := ih
    exact ⟨_,p.join q⟩

structure Target (U : Closed) : Prop where
  zero : ¬Can U
  halves : ∀ l r, U = l ◇ r → normal l = true ∧ normal r = true

theorem real (nq : normal Q = true) (nt : normal a = true)
    (z : ¬Can (call Q a : Closed)) : Target (call Q a) := by
  refine ⟨z,?_⟩
  intro l r e
  cases e
  exact ⟨halfNormal nq nt,halfNormal nq nt⟩

theorem freeHead (u : Target U) (v : ¬Can V)
    (h : Head s t) (p : Put (Slot V) s X) (c : Can (fill s ident)) :
    ∃ Y, Toll U X Y 0 ∧ Put (Slot V) t Y := by
  induction h generalizing X with
  | root =>
    cases p with
    | app l r =>
      have d : clean (Slot V) some var := slotClean (by rwa [subId])
      have n : ∀ x y, U = x ◇ y → normal (sub var x) = true ∧ normal (sub var y) = true := by
        intro x y e
        rw [subId,subId]
        exact u.halves _ _ e
      cases l with
      | lam a =>
        refine ⟨_,.root ?_,a.beta r⟩
        intro e
        rw [codeSelf] at e
        have g := n _ _ e.symm
        have il := cleanRigid (Put.lam a) d g.1
        have ir := cleanRigid r d g.2
        unfold fill at c
        rw [il,ir,sub,cancel,cancel,e] at c
        exact (u.zero c).elim
  | left _ ih =>
    cases p with
    | app l r =>
      obtain ⟨_,a,b⟩ := ih l (canLeft c)
      exact ⟨_,.left a,.app b r⟩

theorem freePath (u : Target U) (v : ¬Can V)
    (h : Path s t) (p : Put (Slot V) s X) (c : Can (fill s ident)) :
    ∃ Y, Paid U 0 X Y ∧ Put (Slot V) t Y := by
  induction h generalizing X with
  | refl => exact ⟨_,.stop,p⟩
  | step a _ ih =>
    obtain ⟨_,j,k⟩ := freeHead u v a p c
    obtain ⟨_,l,q⟩ := ih k (canEq (sb (Red.step a.par .refl).sound (plug ident)) c)
    exact ⟨_,.more j l (by omega),q⟩

theorem finish (u : Target U) (v : ¬Can V)
    (h : Red s name) (p : Put (Slot V) s X) :
    ∃ Y, Paid U 0 X Y ∧ Red V Y := by
  have c : Can (fill s ident) := ⟨_,sr h _⟩
  obtain ⟨_,q,d⟩ := factor h
  cases d
  obtain ⟨_,l,r⟩ := freePath u v q p c
  cases r with
  | var k => exact ⟨_,l,k⟩

def Allow (U : Closed) (n : Nat) : Option Empty → Closed → Prop :=
  fun _ x => Paid U n U x

theorem returnBoth (u : Target U) (v : ¬Can V)
    (h : Red s name) (g : Red t name)
    (p : Put (Allow U n) s X) (q : Put (Slot V) t X) :
    ∃ Y, Paid U n U Y ∧ Red V Y := by
  obtain ⟨_,r,j⟩ := Put.play h p
  cases j with
  | var f =>
    obtain ⟨_,d,k⟩ := projectSlot q v r
    obtain ⟨_,b,e⟩ := d.confluent g
    cases Rigid.eq (normalRigid (m := name) rfl) e
    obtain ⟨_,z,w⟩ := finish u v b k
    exact ⟨_,Paid.free f z,w⟩

theorem Toll.pull {w : T B} (f : A → B) (p : Toll U (ren f x) w n) :
    ∃ y, Toll U x y n ∧ w = ren f y := by
  generalize e : ren f x = z at p
  induction p generalizing A with
  | root q =>
    cases x with
    | var | lam => cases e
    | app a b =>
      cases a with
      | var | app => cases e
      | lam c =>
        simp only [ren] at e
        cases e
        refine ⟨_,.root ?_,(contractRen _ _ _).symm⟩
        intro h
        have g := congrArg (ren f) h
        rw [codeRen] at g
        exact q g
  | left _ ih =>
    cases x with
    | var | lam => cases e
    | app a b =>
      simp only [ren] at e
      cases e
      obtain ⟨_,r,rfl⟩ := ih f (x := a) rfl
      exact ⟨_,.left r,rfl⟩
  | right _ ih =>
    cases x with
    | var | lam => cases e
    | app a b =>
      simp only [ren] at e
      cases e
      obtain ⟨_,r,rfl⟩ := ih f (x := b) rfl
      exact ⟨_,.right r,rfl⟩
  | lam _ ih =>
    cases x with
    | var | app => cases e
    | lam a =>
      simp only [ren] at e
      cases e
      obtain ⟨_,r,rfl⟩ := ih (Option.map f) (x := a) rfl
      exact ⟨_,.lam r,rfl⟩

variable {R S : A → T B → Prop} {p q : T B}

structure Plus (U : Closed) (n : Nat) (R S : A → T B → Prop) : Prop where
  keep : ∀ i w, R i w → S i w
  step : ∀ i w t, R i w → Toll U w t n → S i t

theorem Plus.up (p : Plus U n R S) : Plus U n (Up R) (Up S) := by
  constructor
  · intro i w e
    cases e with
    | here => exact .here
    | old h => exact .old (p.keep _ _ h)
  · intro i w t e f
    cases e with
    | here => cases f
    | old h =>
      obtain ⟨_,k,rfl⟩ := f.pull some
      exact .old (p.step _ _ _ h k)

theorem putGrow (d : Put R x p) (e : Plus U n R S) : Put S x p := by
  induction d with
  | var h => exact .var (e.keep _ _ h)
  | lam _ ih => exact .lam (ih e.up)
  | app _ _ ih jh => exact .app (ih e) (jh e)

theorem playOne (d : Put R x p) (k : Toll U p q n) (w : Wall R) (g : Plus U n R S) :
    ∃ t, Par x t ∧ Put S t q := by
  induction d with
  | var a => exact ⟨_,.var _,.var (g.step _ _ _ a k)⟩
  | lam _ ih =>
    cases k with
    | lam a =>
      obtain ⟨_,v,l⟩ := ih a w.more g.up
      exact ⟨_,.lam v,.lam l⟩
  | app a b ih jh =>
    cases k with
    | left f =>
      obtain ⟨_,v,l⟩ := ih f w g
      exact ⟨_,.app v (.refl _),.app l (putGrow b g)⟩
    | right f =>
      obtain ⟨_,v,l⟩ := jh f w g
      exact ⟨_,.app (.refl _) v,.app (putGrow a g) l⟩
    | root _ =>
      obtain ⟨_,rfl,i⟩ := a.abs w
      exact ⟨_,.root (.refl _) (.refl _),(putGrow i g.up).beta (putGrow b g)⟩

theorem allowAdd : Plus U n (Allow U m) (Allow U (m+n)) where
  keep _ _ q := Paid.bound q (by omega)
  step _ _ _ q h := Paid.join q (.more h (k := 0) .stop (by omega))

theorem liftTarget (d : Put (Allow U m) s X) (k : Paid U n X Y) (u : Target U) :
    ∃ t, Red s t ∧ Put (Allow U (m+n)) t Y := by
  induction k generalizing s m with
  | stop => exact ⟨_,.refl,putGrow d allowAdd⟩
  | more a _ h ih =>
    have w : Wall (Allow U m) := fun _ _ f => u.zero ⟨_,Paid.red f⟩
    obtain ⟨_,i,j⟩ := playOne d a w allowAdd
    obtain ⟨_,v,l⟩ := ih j
    have widen {i j : Nat} (hi : i ≤ j) (r : One) (w : Closed)
        (p : Put (Allow U i) r w) : Put (Allow U j) r w := by
      have g := putGrow p (allowAdd (n := j - i))
      rwa [show i+(j-i)=j by omega] at g
    exact ⟨_,.step i v,widen (by omega) _ _ l⟩

#print axioms returnBoth
#print axioms liftTarget

/-- Closing a newly opened ordinary binder with I does not require
    performing any newly made redex. -/
theorem closeOne {x : T (Option A)} {y : T (Option B)}
    (r : Put (Up R) x y) :
    Put R (sub (plug Tags.I) x) (sub (plug Tags.I) y) := by
  apply r.subst
  intro i w e
  cases e with
  | here => exact .lam (.var .here)
  | old k => rw [cancel]; exact .var k

inductive Seek : One → One → Prop where
  | done {s t : One} : Red s name → Red t name → Seek s t
  | step {s s' t t' : One} : Head s s' → Head t t' → Seek s' t' → Seek s t
  | left {s s' t t' : One} : Seek s t → Seek (s ◇ s') (t ◇ t')
  | right {s s' t t' : One} : Seek s' t' → Seek (s ◇ s') (t ◇ t')
  | body {f g : Two} : Seek (sub (plug Tags.I) f) (sub (plug Tags.I) g) →
      Seek (lam f) (lam g)

theorem inspect (u : Target U) (v : ¬Can V) (path : Seek s t)
    (p : Put (Allow U n) s X) (q : Put (Slot V) t X) :
    ∃ Y, Paid U n U Y ∧ Red V Y := by
  induction path generalizing X with
  | done a b => exact returnBoth u v a b p q
  | step a b _ ih =>
    obtain ⟨_,j,k⟩ := Put.head a p
    obtain ⟨_,l,r⟩ := Put.head b q
    cases j.det l
    exact ih k r
  | left _ ih =>
    cases p with
    | app f _ =>
      cases q with
      | app g _ => exact ih f g
  | right _ ih =>
    cases p with
    | app _ f =>
      cases q with
      | app _ g => exact ih f g
  | body _ ih =>
    cases p with
    | lam f =>
      cases q with
      | lam g => exact ih (closeOne f) (closeOne g)

theorem Toll.neNormal (d : Toll U x y n) (h : normal x = true) : False := by
  induction d with
  | root => simp only [normal,absHead] at h; contradiction
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  | lam _ ih => exact ih h

theorem paidOpen (d : Data Q a b)
    (p : Paid (call Q a) n (call Q a) X) (r : Red (call Q b) X) :
    0 < n ∧ Paid (call Q a) (n-1) (pending Q a ◇ call Q a) X := by
  cases p with
  | stop => exact (noPeak d r .refl).elim
  | more f g l =>
    cases f with
    | root j =>
      have k := j (codeSelf _).symm
      have z := Head.det .root (openU Q (code a : Closed) (code a))
      rw [z] at g
      exact ⟨by omega,g.bound (by omega)⟩
    | left h => exact (h.neNormal (halfNormal d.nq d.na)).elim
    | right h => exact (h.neNormal (halfNormal d.nq d.na)).elim

theorem prep (d : Data Q a b)
    (p : Paid (call Q a) n (call Q a) X) (r : Red (call Q b) X) :
    0 < n ∧ ∃ s t,
      Red (op (pending Q a)) s ∧ Red (op (pending Q b)) t ∧
      Put (Allow (call Q a) (n-1)) s X ∧ Put (Slot (call Q b)) t X := by
  obtain ⟨pos,g⟩ := paidOpen d p r
  obtain ⟨_,j⟩ := redFee (call Q b) r
  have b₀ := (paidOpen d.swap j p.red).2.red
  have init : Put (Allow (call Q a) 0) (op (pending Q a)) (pending Q a ◇ call Q a) := by
    have q := exactPut (op (pending Q a)) (plug (call Q a))
        (R := Allow (call Q a) 0) (by rintro (_|i); exact Paid.stop; cases i)
    rwa [op,sub,cancel,sub,plug] at q
  obtain ⟨_,c,h⟩ := liftTarget init g (real d.nq d.na d.za)
  rw [Nat.zero_add] at h
  obtain ⟨_,l,u⟩ := projectSlot (slotStart _ _) d.zb b₀
  exact ⟨pos,_,_,c,l,h,u⟩

/-- Sufficient, with existential choice of the corrected presentation.
    The correction need only preserve the price upper bound. -/
def Align (Q a b : Closed) := ∀ n (X : Closed), Paid (call Q a) n (call Q a) X →
    Red (call Q b) X → ∃ (Y : Closed) (s t : One),
      Paid (call Q a) n (call Q a) Y ∧ Red (call Q b) Y ∧
      Put (Allow (call Q a) (n-1)) s Y ∧ Put (Slot (call Q b)) t Y ∧ Seek s t

theorem separate (d : Data Q a b) (test : Align Q a b) :
    ¬Beta (call Q a : Closed) (call Q b) := by
  intro h
  have absent : ∀ i (X : Closed), Paid (call Q a) i (call Q a) X → Red (call Q b) X → False := by
    intro i
    induction i with
    | zero =>
      intro X p g
      exact (Nat.not_lt_zero _ (paidOpen d p g).1)
    | succ i ih =>
      intro X p g
      obtain ⟨_,_,_,_,_,j,k,l⟩ := test _ _ p g
      obtain ⟨_,c,v⟩ := inspect (real d.nq d.na d.za) d.zb l j k
      exact ih _ c v
  obtain ⟨_,p,g⟩ := churchRosser.mp h
  obtain ⟨_,j⟩ := redFee (call Q a) p
  exact absent _ _ j g

#print axioms inspect
#print axioms prep
#print axioms separate
end Geometry.Fare

```
