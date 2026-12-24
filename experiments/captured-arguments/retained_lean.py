"""Lean stdin checks of arity reflection, saved operands and one-hit transfer."""
print(r"""import FrontierResearch.FiniteSections.Live
import FrontierResearch.Order
import FrontierResearch.OpenLabels.Fill
open FrontierResearch FrontierResearch.T FrontierResearch.Bohm FrontierResearch.Recurrence
open FrontierResearch.OpenLabels.Fill
set_option autoImplicit false
namespace Retained
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n r : T A} {c : A → Nat} {d : B → Nat} {i j : Nat}

def next (c : A → Nat) : Option A → Nat
  | none => 0
  | some x => c x

-- i arguments are already waiting on the outside.
def Sat {A : Type} (c : A → Nat) (i : Nat) : T A → Prop
  | var x => c x ≤ i
  | app p q => Sat c (i+1) p ∧ Sat c 0 q
  | lam b => Sat (next c) 0 b

theorem more (h : Sat c i m) (e : i ≤ j) : Sat c j m := by
  induction m generalizing i j with
  | var => exact Nat.le_trans h e
  | app _ _ ih => exact ⟨ih h.1 (Nat.succ_le_succ e),h.2⟩
  | lam => exact h

theorem rename (h : Sat c i m) {f : A → B} (e : ∀ x, d (f x) = c x) :
    Sat d i (ren f m) := by
  induction m generalizing B i with
  | var => rw [ren,Sat,e]; exact h
  | app _ _ ih jh => exact ⟨ih h.1 e,jh h.2 e⟩
  | lam _ ih =>
    rw [ren,Sat]
    apply ih h
    rintro (_|x)
    · rfl
    · exact e x

theorem subst (h : Sat c i m) {s : A → T B} (e : ∀ x, Sat d (c x) (s x)) :
    Sat d i (sub s m) := by
  induction m generalizing B i with
  | var x => exact more (e x) h
  | app _ _ ih jh => exact ⟨ih h.1 e,jh h.2 e⟩
  | lam _ ih =>
    rw [sub,Sat]
    apply ih h
    rintro (_|x)
    · exact Nat.le_refl _
    · exact rename (e x) (fun _ => rfl)

theorem step (h : Sat c i m) (p : Par m n) : Sat c i n := by
  induction p generalizing i with
  | var => exact h
  | app _ _ l k => exact ⟨l h.1,k h.2⟩
  | lam _ ih => exact ih (i:=0) (c:=next c) h
  | root _ _ l k =>
    apply more (i:=0) _ (Nat.zero_le _)
    apply subst (l (c:=next c) (i:=0) h.1)
    rintro (_|x)
    · exact k h.2
    · exact Nat.le_refl _

theorem keep (h : Sat c i m) (p : Red m n) : Sat c i n := by
  induction p with
  | refl => exact h
  | step t _ ih => exact ih (step h t)

def Admits (c : A → Nat) (m : T A) := ∃ q, Red m q ∧ Sat c 0 q

theorem cofinal (h : Admits c m) (p : Beta m n) : Admits c n := by
  obtain ⟨q,a,b⟩ := h
  obtain ⟨v,d,e⟩ := churchRosser.mp p
  obtain ⟨_,l,u⟩ := a.confluent d
  exact ⟨_,e.trans u,keep b l⟩

theorem harmless (m : T A) (e : ∀ x, c x = 0) : Sat c i m := by
  induction m generalizing i with
  | var => rw [Sat,e]; exact Nat.zero_le _
  | app _ _ l k => exact ⟨l e,k e⟩
  | lam _ ih =>
    rw [Sat]
    apply ih
    rintro (_|x)
    · rfl
    · exact e x

theorem closed (v : Closed) : Sat c i (closedIn v) :=
  rename (harmless (c:=Empty.elim) v (fun x => nomatch x)) (fun x => nomatch x)

-- A zero can be uncovered in a retained pattern. Its position is immaterial.
theorem cut {s : A → Option Closed} (h : Fills s m n)
    (e : ∀ x Z, s x = some Z → c x = 0) : Sat c i m ↔ Sat c i n := by
  induction h generalizing i with
  | v => rfl
  | atZero z =>
    constructor
    · exact fun _ => closed _
    · intro _
      rw [Sat,e _ _ z]; exact Nat.zero_le _
  | ap _ _ l k => exact and_congr (l e) (k e)
  | abs _ ih =>
    rw [Sat,Sat]
    apply ih
    rintro (_|x) Z a
    · rfl
    · exact e x Z a

theorem project {s : A → Option Closed} (h : Fills s m n)
    (e : ∀ x Z, s x = some Z → c x = 0) : Admits c m ↔ Admits c n := by
  constructor
  · rintro ⟨_,a,b⟩
    obtain ⟨_,u,v⟩ := push h a
    exact ⟨_,u,(cut v e).mp b⟩
  · rintro ⟨_,a,b⟩
    obtain ⟨_,u,v⟩ := pull h a
    exact ⟨_,u,(cut v e).mpr b⟩

def pad {A : Type} (i : Nat) (m : T A) : T A :=
  match i with
  | 0 => m
  | j+1 => lam (pad j (ren some m ·ₗ var none))

theorem padRen (i : Nat) (m : T A) (f : A → B) :
    ren f (pad i m) = pad i (ren f m) := by
  induction i generalizing A B with
  | zero => rfl
  | succ _ ih => rw [pad,ren,ih,pad,ren,renRen,renRen,ren]; rfl

theorem padSub (i : Nat) (m : T A) (s : A → T B) :
    sub s (pad i m) = pad i (sub s m) := by
  induction i generalizing A B with
  | zero => rfl
  | succ _ ih => rw [pad,sub,ih,pad,sub,subRen,renSub,sub]; rfl

def enlarge (c : A → Nat) (x : A) := pad (c x) (var x)

theorem enlarged (h : Sat c i m) : Sat c j (pad i m) := by
  induction i generalizing A j with
  | zero => exact more h (Nat.zero_le j)
  | succ _ ih =>
    rw [pad,Sat]
    apply ih
    exact ⟨rename h (fun _ => rfl),Nat.le_refl _⟩

theorem enough (m : T A) : Sat c 0 (sub (enlarge c) m) :=
  subst (harmless (c:=fun _ => 0) m (fun _ => rfl))
    (fun x => enlarged (m:=var x) (i:=c x) (Nat.le_refl _))

def Under (i : Nat) (u v : T A) : Prop :=
  match i with
  | 0 => Red u v
  | j+1 => ∀ a, Under j (u ·ₗ a) (v ·ₗ a)

theorem before (p : Red m n) (h : Under i n r) : Under i m r := by
  induction i generalizing m n r with
  | zero => exact p.trans h
  | succ _ ih => exact fun a => ih (p.app .refl) (h a)

theorem remove (e : j ≤ i) (m : T A) : Under i (pad j m) m := by
  induction i generalizing j m with
  | zero =>
    have := Nat.eq_zero_of_le_zero e
    subst j
    exact Red.refl
  | succ i ih =>
    intro a
    cases j with
    | zero => exact ih (j:=0) (Nat.zero_le _) _
    | succ j =>
      apply before _ (ih (Nat.le_of_succ_le_succ e) (m ·ₗ a))
      rw [pad]
      refine .step (.root (.refl _) (.refl _)) ?_
      rw [padSub,sub,cancel,sub,plug]
      exact .refl

theorem exactSupply (h : Sat c i m) : Under i (sub (enlarge c) m) m := by
  induction m generalizing i with
  | var x => exact remove (i:=i) (j:=c x) h (var x)
  | app _ _ ih jh =>
    rw [sub]
    exact before (.app .refl (jh (i:=0) h.2)) (ih (i:=i+1) h.1 _)
  | @lam A b ih =>
    have e : up (enlarge c) = enlarge (next c) := by
      funext x
      cases x with
      | none => rfl
      | some _ => rw [up,enlarge,padRen]; rfl
    rw [sub,e]
    apply before (Red.lam (ih (i:=0) (c:=next c) h))
    exact remove (j:=0) (Nat.zero_le _) _

-- Equality here is pure beta conversion after an actual insertion.
theorem exactTest (m : T A) (c : A → Nat) :
    Admits c m ↔ Beta m (sub (enlarge c) m) := by
  constructor
  · rintro ⟨q,p,h⟩
    have t : Red (sub (enlarge c) q) q := exactSupply h
    exact p.sound.trans (t.sound.symm.trans (Probes.subRed _ p).sound.symm)
  · intro h
    exact cofinal ⟨_,.refl,enough m⟩ h.symm

theorem freshHit {s : A → Option Closed} (h : Fills s m n)
    (e : ∀ x Z, s x = some Z → c x = 0) :
    Beta m (sub (enlarge c) m) ↔ Beta n (sub (enlarge c) n) := by
  rw [←exactTest,←exactTest]
  exact project h e

-- Shadow calls replace an arbitrary closed Y by a formal head carrying
-- the saturated field. The head w is free to mention ambient names.
def shell (k : Nat) (w : T A) := lam (ren some w ·ₗ pad k (var none))
theorem shellSub (k : Nat) (w : T A) (s : A → T B) :
    sub s (shell k w) = shell k (sub s w) := by
  rw [shell,sub,sub,subRen,padSub,sub,shell,renSub]; rfl
theorem shellRen (k : Nat) (w : T A) (f : A → B) :
    ren f (shell k w) = shell k (ren f w) := by
  rw [shell,ren,ren,renRen,padRen,ren,shell,renRen]; rfl


def Took (Y : Closed) (u v : T A) :=
  ∃ b, Red (closedIn Y) (lam b) ∧ Red (sub (plug u) b) v

theorem Took.reduce {Y : Closed} (h : Took Y m n) (a : Red n r) :
    Took Y m r := by
  obtain ⟨b,u,v⟩ := h
  exact ⟨b,u,v.trans a⟩

theorem Took.renamed {Y : Closed} (h : Took Y m n) (f : A → B) :
    Took Y (ren f m) (ren f n) := by
  obtain ⟨b,u,v⟩ := h
  have d := u.map (f:=ren f) (fun h => h.rename _)
  have e := v.map (f:=ren f) (fun h => h.rename _)
  rw [renClosed,ren] at d
  rw [contractRen] at e
  exact ⟨_,d,e⟩

theorem Took.applySub {Y : Closed} (h : Took Y m n) (t : A → T B) :
    Took Y (sub t m) (sub t n) := by
  obtain ⟨b,u,v⟩ := h
  have d := Probes.subRed t u
  have e := Probes.subRed t v
  rw [closedSub,sub] at d
  rw [contractSub] at e
  exact ⟨_,d,e⟩

inductive Link (Y : Closed) (k : Nat) : {A : Type} → T A → T A → T A → Prop where
  | v {A : Type} {w : T A} (x : A) : Link Y k w (var x) (var x)
  | ap {A : Type} {w a b u v : T A} :
      Link Y k w a u → Link Y k w b v → Link Y k w (a ·ₗ b) (u ·ₗ v)
  | abs {A : Type} {w : T A} {a u : T (Option A)} :
      Link Y k (ren some w) a u → Link Y k w (lam a) (lam u)
  | bare {A : Type} {w u : T A} :
      Red (closedIn Y) u → Link Y k w (shell k w) u
  | saved {A : Type} {w a u v : T A} :
      Link Y k w a u → Took Y u v → Link Y k w (w ·ₗ pad k a) v

variable {Y : Closed} {k : Nat} {w : T A} {p : T B}

theorem Link.rename (h : Link Y k w m n) (f : A → B) :
    Link Y k (ren f w) (ren f m) (ren f n) := by
  induction h generalizing B with
  | v => exact .v _
  | ap _ _ l u => exact .ap (l _) (u _)
  | abs _ ih =>
    apply Link.abs
    have e := ih (Option.map f)
    rw [renRen] at e
    rw [renRen]
    exact e
  | bare a =>
    rw [shellRen]
    have e := a.map (f:=ren f) (fun h => h.rename _)
    rw [renClosed] at e
    exact .bare e
  | saved _ a ih =>
    rw [ren,padRen]
    exact .saved (ih _) (a.renamed f)

theorem Link.substitute (h : Link Y k w m n) {s t : A → T B}
    (a : sub s w = p) (u : ∀ x, Link Y k p (s x) (t x)) :
    Link Y k p (sub s m) (sub t n) := by
  induction h generalizing B with
  | v => exact u _
  | ap _ _ l r => exact .ap (l a u) (r a u)
  | abs _ ih =>
    apply Link.abs
    apply ih
    · rw [←a,subRen,renSub]; rfl
    · rintro (_|x)
      · exact .v _
      · exact (u x).rename _
  | bare z =>
    rw [shellSub,a]
    have e := Probes.subRed t z
    rw [closedSub] at e
    exact .bare e
  | saved _ z ih =>
    rw [sub,padSub,a]
    exact .saved (ih a u) (z.applySub t)

theorem Link.padBoth (h : Link Y k w m n) (i : Nat) :
    Link Y k w (pad i m) (pad i n) := by
  induction i generalizing A with
  | zero => exact h
  | succ _ ih => exact .abs (ih (.ap (h.rename some) (.v _)))

def NoBinder (Y : Closed) := ∀ {A : Type} (x : T A) b, ¬Took Y x (lam b)

theorem Link.follow (z : NoBinder Y) (h : Link Y k w m n) (a : Par n r) :
    ∃ q, Red m q ∧ Link Y k w q r := by
  induction a with
  | var => exact ⟨_,.refl,h⟩
  | lam a ih =>
    cases h with
    | abs x =>
      obtain ⟨_,l,g⟩ := ih x
      exact ⟨_,l.lam,.abs g⟩
    | bare x => exact ⟨_,.refl,.bare (x.trans (.step (.lam a) .refl))⟩
    | saved y x => exact (z _ _ x).elim
  | app a b ih jh =>
    cases h with
    | ap x y =>
      obtain ⟨_,l,g⟩ := ih x
      obtain ⟨_,u,d⟩ := jh y
      exact ⟨_,l.app u,.ap g d⟩
    | bare x => exact ⟨_,.refl,.bare (x.trans (.step (.app a b) .refl))⟩
    | saved y x => exact ⟨_,.refl,.saved y (x.reduce (.step (.app a b) .refl))⟩
  | root a b ih jh =>
    cases h with
    | bare x => exact ⟨_,.refl,.bare (x.trans (.step (.root a b) .refl))⟩
    | saved y x => exact ⟨_,.refl,.saved y (x.reduce (.step (.root a b) .refl))⟩
    | ap x y =>
      obtain ⟨d,l,g⟩ := jh y
      cases x with
      | abs v =>
        obtain ⟨e,u,o⟩ := ih v
        refine ⟨_,(u.lam.app l).trans (.step (.root (.refl _) (.refl _)) .refl),
          o.substitute (cancel _ d) ?_⟩
        rintro (_|j)
        · exact g
        · exact .v _
      | bare v =>
        refine ⟨_,?_,.saved g ⟨_,v,.step (a.contract (.refl _)) .refl⟩⟩
        apply Red.trans (Red.app .refl l)
        unfold shell
        refine .step (.root (.refl _) (.refl _)) ?_
        rw [sub,cancel,padSub,sub,plug]; exact .refl
      | saved y x => exact (z _ _ x).elim

theorem Link.path (z : NoBinder Y) (h : Link Y k w m n) (a : Red n r) :
    ∃ q, Red m q ∧ Link Y k w q r := by
  induction a generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step b _ ih =>
    obtain ⟨_,u,v⟩ := h.follow z b
    obtain ⟨_,f,g⟩ := ih v
    exact ⟨_,u.trans f,g⟩

-- This single semantic premise is enough. A proper right operand
-- containing the indicated reduct witnesses it, also below binders.
def Carries (Y : Closed) (k : Nat) :=
  ∀ {A : Type} {u v : T A}, Took Y u v →
    ∃ a, Red (pad k u) a ∧ nodes a < nodes v ∧
      ∀ (c : A → Nat) i, Sat c i v → Sat c 0 a

theorem smaller (z : NoBinder Y) (g : Carries Y k) (h : Link Y k w m n)
    (cap : nodes n < j) :
    ∃ q, Red m q ∧ ∀ c i, Sat c 0 w → Sat c i n → Sat c i q := by
  induction j generalizing A with
  | zero => exact (Nat.not_lt_zero _ cap).elim
  | succ j ih =>
    cases h with
    | v => exact ⟨_,.refl,fun _ _ _ a => a⟩
    | @ap _ _ _ _ u v a b =>
      rw [nodes] at cap
      obtain ⟨_,l,d⟩ := ih a (by omega)
      obtain ⟨_,r,e⟩ := ih b (by omega)
      exact ⟨_,l.app r,fun c i b t => ⟨d c (i+1) b t.1,e c 0 b t.2⟩⟩
    | abs a =>
      rw [nodes] at cap
      obtain ⟨_,l,d⟩ := ih a (by omega)
      exact ⟨_,l.lam,fun c _ b t => d (next c) 0 (rename b (fun _ => rfl)) t⟩
    | bare =>
      refine ⟨_,.refl,?_⟩
      intro c i b _
      rw [shell,Sat,Sat]
      exact ⟨rename (more b (Nat.zero_le _)) (fun _ => rfl),
        enlarged (i:=k) (m:=var none) (Nat.zero_le _)⟩
    | saved s t =>
      obtain ⟨a,l,f,b⟩ := g t
      obtain ⟨_,d,v⟩ := (s.padBoth k).path z l
      obtain ⟨_,r,e⟩ := ih v (by omega)
      exact ⟨_,Red.app .refl (d.trans r),
        fun c i h u => ⟨more h (Nat.zero_le _),e c 0 h (b c i u)⟩⟩

theorem transfer (z : NoBinder Y) (g : Carries Y k) (h : Link Y k w m n)
    (b : Sat c 0 w) (a : Admits c n) : Admits c m := by
  obtain ⟨v,l,t⟩ := a
  obtain ⟨_,r,d⟩ := h.path z l
  obtain ⟨q,u,e⟩ := smaller z g d (Nat.lt_succ_self _)
  exact ⟨q,r.trans u,e c 0 b t⟩

theorem context (u : T A) {s t : A → T B} (a : ∀ x, Link Y k p (s x) (t x)) :
    Link Y k p (sub s u) (sub t u) := by
  induction u generalizing B with
  | var x => exact a x
  | app _ _ ih jh => exact .ap (ih a) (jh a)
  | lam _ ih =>
    apply Link.abs
    apply ih
    rintro (_|x)
    · exact .v _
    · exact (a x).rename _

theorem oneHit (z : NoBinder Y) (g : Carries Y k) (a : Sat c 0 w)
    (u : T (Option A))
    (h : Beta (sub (plug (closedIn Y)) u)
      (sub (enlarge c) (sub (plug (closedIn Y)) u))) :
    Beta (sub (plug (shell k w)) u) (sub (enlarge c) (sub (plug (shell k w)) u)) := by
  rw [← exactTest] at h ⊢
  refine transfer z g (context u ?_) a h
  rintro (_|x)
  · exact .bare .refl
  · exact .v _

open Factor
theorem unlam {b : T (Option A)} (p : Red (lam b) n) :
    ∃ d, n = lam d ∧ Red b d := by
  generalize e : lam b = t at p
  induction p generalizing b with
  | refl => exact ⟨_,e.symm,.refl⟩
  | step a _ ih =>
    cases e
    cases a with
    | lam a =>
      obtain ⟨d,u,r⟩ := ih rfl
      exact ⟨d,u,.step a r⟩

def rigidRow (k : Nat) (D : Closed) : Closed :=
  lam (closedIn omegaTerm ·ₗ pad k (var none) ·ₗ (closedIn D ·ₗ var none))

theorem rigidBody (k : Nat) (D : Closed) :
    (closedIn (rigidRow k D) : T A) =
    lam (closedIn omegaTerm ·ₗ pad k (var none) ·ₗ (closedIn D ·ₗ var none)) := by
  unfold rigidRow
  rw [closedIn,ren,ren,ren,renClosed,padRen,ren,ren,renClosed,ren]
  rfl

theorem out (t : Took (rigidRow k Y) m n) :
    Red (closedIn omegaTerm ·ₗ pad k m ·ₗ (closedIn Y ·ₗ m)) n := by
  obtain ⟨b,l,a⟩ := t
  rw [rigidBody k Y] at l
  obtain ⟨_,h,d⟩ := unlam l
  cases h
  have e := Probes.subRed (plug m) d
  simp only [sub,closedSub,padSub,plug] at e
  exact e.trans a

theorem right (a : Red (Probes.loopZero ·ₗ m ·ₗ n) r) :
    ∃ u v, r = Probes.loopZero ·ₗ u ·ₗ v ∧ Red m u := by
  generalize e : Probes.loopZero ·ₗ m ·ₗ n = b at a
  induction a generalizing m n with
  | refl => exact ⟨_,_,e.symm,.refl⟩
  | step s _ ih =>
    cases e
    cases s with
    | app l r =>
      cases l with
      | app p d =>
        have w : Rigid (Probes.loopZero : T A) :=
          Probes.inertRigid (s:=fun _ : Unit => Probes.loopZero) (fun _ => .inr rfl) ()
        cases w p
        obtain ⟨u,v,rfl,a⟩ := ih rfl
        exact ⟨_,_,rfl,.step d a⟩

theorem concrete (k : Nat) (Y : Closed) :
    NoBinder (rigidRow k Y) ∧ Carries (rigidRow k Y) k := by
  constructor
  · intro A x b h
    obtain ⟨_,_,e,_⟩ := right (out h)
    cases e
  · intro A u v h
    obtain ⟨a,b,rfl,l⟩ := right (out h)
    refine ⟨a,l,?_,fun _ _ t => t.1.2⟩
    rw [nodes,nodes]
    omega

theorem actualHit (k : Nat) (Y : Closed) (a : Sat c 0 w) (u : T (Option A))
    (h : Beta (sub (plug (closedIn (rigidRow k Y))) u)
      (sub (enlarge c) (sub (plug (closedIn (rigidRow k Y))) u))) :
    Beta (sub (plug (shell k w)) u) (sub (enlarge c) (sub (plug (shell k w)) u)) :=
  oneHit (concrete k Y).1 (concrete k Y).2 a u h

#print axioms more
#print axioms rename
#print axioms subst
#print axioms step
#print axioms keep
#print axioms cofinal
#print axioms harmless
#print axioms closed
#print axioms cut
#print axioms project
#print axioms padRen
#print axioms padSub
#print axioms enlarged
#print axioms enough
#print axioms before
#print axioms remove
#print axioms exactSupply
#print axioms exactTest
#print axioms freshHit
#print axioms shellSub
#print axioms shellRen
#print axioms Took.reduce
#print axioms Took.renamed
#print axioms Took.applySub
#print axioms Link.rename
#print axioms Link.substitute
#print axioms Link.padBoth
#print axioms Link.follow
#print axioms Link.path
#print axioms smaller
#print axioms transfer
#print axioms context
#print axioms oneHit
#print axioms unlam
#print axioms rigidBody
#print axioms out
#print axioms right
#print axioms concrete
#print axioms actualHit
end Retained""")
