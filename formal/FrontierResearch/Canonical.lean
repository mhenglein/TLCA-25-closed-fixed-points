import FrontierResearch.Choices
import FrontierResearch.Links

/-! All fixed point combinators can choose one class even when infinitely
    many other closed fixed classes exist. Throughout, equality of terms
    in a computation means literal equality of syntax. -/
namespace FrontierResearch.Canonical
open T WeakHead Recurrence Choices
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A} {C X Y Z R : Closed}

section Specialization

theorem headSub (h : WeakHead.Head m n) (s : A → T B) :
    WeakHead.Head (sub s m) (sub s n) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ ih => exact .left ih

theorem pathSub (h : Path m n) (s : A → T B) : Path (sub s m) (sub s n) := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact .step (headSub a _) ih

theorem through {b d : T (Option A)} (h : Path m (lam b)) (r : Red m (lam d)) :
    Red (lam b) (lam d) := by
  generalize e : lam b = t at h
  induction h with
  | refl => exact e.symm ▸ r
  | step a _ ih =>
    rcases Shorten.expose a r with bad | good
    · cases bad; cases a
    exact ih good e

/-- A weak head prefix is allowed. For the enumerator it reconstructs C. -/
def Generic (C X : Closed) : Prop :=
  ∃ p : Stages.Body, Beta p (fresh ·ₗ p) ∧ Path X (sub (plug C) p)

theorem called (h : Fpc Y) (r : Path X (Y ·ₗ C)) : Generic C X := by
  refine ⟨call Y,h,?_⟩
  simpa only [call,sub,cancel,fresh,plug] using r

theorem Generic.fixed (u : Generic C Z) : Fixed C Z := by
  obtain ⟨p,b,t⟩ := u
  have red {x y : Stages.Body} (j : Red x y) :
      Red (sub (plug C) x) (sub (plug C) y) :=
    j.map (fun k => k.subst fun _ => .refl _)
  obtain ⟨_,s,v⟩ := churchRosser.mp b
  exact (Beta.app .refl t.red.sound).trans
    (((red v).sound.trans (red s).sound.symm).trans t.red.sound.symm)

theorem peel {p : Stages.Body} (h : Beta p (fresh ·ₗ p)) :
    ∃ q, Path p (fresh ·ₗ q) ∧ Beta q (fresh ·ₗ q) := by
  obtain ⟨_,a,b⟩ := churchRosser.mp h
  obtain ⟨_,u,v⟩ := factor b
  cases u with
  | step k => cases k with | left t => cases t
  | refl =>
    cases v with
    | app f r =>
      cases f
      obtain ⟨_,w,d⟩ := factor a
      cases d with
      | app e t =>
        cases e
        have eq := r.sound.trans t.sound.symm
        exact ⟨_, w, eq.symm.trans (h.trans (.app .refl eq))⟩

theorem next (h : Generic C X) : ∃ Z, Generic C Z ∧ Path X (C ·ₗ Z) := by
  obtain ⟨_,b,k⟩ := h
  obtain ⟨q,w,t⟩ := peel b
  exact ⟨_, ⟨q,t,.refl⟩,k.trans (pathSub w (plug C))⟩

theorem noBinder {b : Stages.Body} (h : Generic C (lam b)) : False := by
  obtain ⟨_,_,w⟩ := next h
  cases w with | step t => cases t

end Specialization

section Construction
open Stages

/-- The literal classifier body with an open enumeration parameter. -/
def matrix (e s d t x : T A) : T (Option A) :=
  let a := var none
  let f := auxA a (w e) (w s)
  let g := fixG f (auxB a (w e) (w s) (w d))
  fixF f g ·ₗ w t ·ₗ (a ·ₗ w x) ·ₗ (g ·ₗ w t)

theorem subF (σ : A → T B) (a g : T A) :
    sub σ (fixF a g) = fixF (sub σ a) (sub σ g) := by
  simp only [fixF,Stages.Y,Stages.D,sub,w,BohmSeed.shift,up]
  rfl

theorem subG (σ : A → T B) (a b : T A) :
    sub σ (fixG a b) = fixG (sub σ a) (sub σ b) := by
  simp only [fixG,subF,Stages.Y,Stages.D,sub,w,BohmSeed.shift,up]
  rfl

theorem subMatrix (σ : A → T B) (e s d t x : T A) :
    sub (up σ) (matrix e s d t x) =
      matrix (sub σ e) (sub σ s) (sub σ d) (sub σ t) (sub σ x) := by
  simp only [matrix,sub,subF,subG,auxA,auxB,a3Sub,b2Sub,w,BohmSeed.shift,up]
  rfl

def box (x : T A) := lam (var none ·ₗ w x)

theorem subBox (σ : A → T B) (x : T A) : sub σ (box x) = box (sub σ x) := by
  simp only [box,sub,w,BohmSeed.shift,up]

def form (e s d t : T A) :=
  lam (box (lam (matrix (w e) (w s) (w d) (w t) (var none))))

theorem subForm (σ : A → T B) (e s d t : T A) :
    sub σ (form e s d t) = form (sub σ e) (sub σ s) (sub σ d) (sub σ t) := by
  simp only [form,sub,subBox,subMatrix,w,BohmSeed.shift,up]

def outer (c : Stages.Data) := form c.e c.s c.d c.t
def inner (c : Stages.Data) := Shorten.out (body c)

theorem expose (c : Stages.Data) (X : Closed) :
    WeakHead.Head (outer c ·ₗ X) (box (inner c X)) := by
  unfold outer form inner
  apply fire
  rw [outBody]
  simp only [subBox,sub,subMatrix,w,cancel,plug]
  rfl

/-- The closed program Θ V runs the chooser on the index, then supplies
    the function whose enumeration is Θ V itself. -/
def program (p s d t : Closed) : Closed :=
  lam (lam (w (w p) ·ₗ var none ·ₗ w (form (var none) (w s) (w d) (w t))))

def tie (p s d t : Closed) : Stages.Data :=
  ⟨Stages.Y ·ₗ program p s d t, s, d, t⟩

theorem run (p s d t x : Closed) :
    Path ((tie p s d t).e ·ₗ x) (p ·ₗ x ·ₗ outer (tie p s d t)) := by
  refine (left (fixedUnroll (program p s d t)) x).trans ?_
  unfold program
  apply Path.step (.left .root)
  simp only [sub,w,BohmSeed.shift,up,plug,subForm,cancel]
  apply Path.step .root
  simp only [sub,plug,cancel]
  exact .refl

def dual (c : Stages.Data) : Shorten.Template :=
  matrix (w c.e) (w c.s) (w c.d) (w c.t) (box (var none))

theorem dualOut (c : Stages.Data) (X : Closed) :
    Shorten.out (dual c) X = inner c (box X) := by
  rw [inner, outBody]
  simp only [Shorten.out,dual,sub,subMatrix,w,cancel,subBox,plug]
  rfl

end Construction

section Agreement
open Stages

def data (m : Menu) : Stages.Data :=
  tie m.pick m.step (const (Data.lit Data.D.z)) (Data.lit Data.D.z)

theorem numeral (m : Menu) (k : Nat) :
    Beta (index (data m) k) (Data.lit (EnumData.word k)) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app (Beta.refl (m := m.step)) ih).trans (m.advance _)

theorem leftChoice (m : Menu) (k : Nat) :
    Generic (outer (data m)) (entry (data m) k) :=
  called (transfer (Beta.app .refl (numeral m k).symm) (m.all _)) (run _ _ _ _ _)

theorem rightChoice (m : Menu) (k : Nat) :
    Generic (outer (data m)) (twice (data m) k) :=
  called (transfer (Beta.app .refl (constApply _ _).symm) (m.all _)) (run _ _ _ _ _)

theorem same (m : Menu) (h : Fpc Y) :
    Beta (Y ·ₗ outer (data m)) (entry (data m) 0) := by
  obtain ⟨k,a⟩ := m.covers Y h
  let c := data m
  have l : Beta (entry c k) (Y ·ₗ outer c) :=
    (run _ _ _ _ _).red.sound.trans (.app ((Beta.app .refl (numeral m k)).trans a) .refl)
  have r : Beta (twice c k) (entry c 0) := .app .refl (constApply _ _)
  have g : Beta (inner c (entry c k)) (inner c (twice c k)) :=
    Beta.root.symm.trans ((Links.realize c k).trans .root)
  have paired : Beta (entry c k) (twice c k) := by
    have w : Beta (outer c ·ₗ entry c k) (outer c ·ₗ twice c k) :=
      (expose c _).par.sound.trans ((Beta.lam (Beta.app .refl
        (Factor.weaken g some))).trans (expose c _).par.sound.symm)
    exact (leftChoice m k).fixed.symm.trans (w.trans (rightChoice m k).fixed)
  exact l.symm.trans (paired.trans r)

end Agreement

section Escape
open Stages

variable {c : Stages.Data} {i j : Nat} {m : Menu}

def escape (c : Stages.Data) (i : Nat) := box (Shorten.state (dual c) i)

theorem escapeFixed (c : Stages.Data) (i : Nat) : Fixed (outer c) (escape c i) := by
  let b := dual c
  have t : Beta (inner c (escape c i)) (Shorten.state b i) := by
    unfold escape
    rw [← dualOut]
    exact Beta.root.symm.trans (Shorten.fixed b i)
  exact (expose c _).par.sound.trans (.lam (.app .refl (Factor.weaken t some)))

theorem boxJoin (l : Red (box X) R) (r : Red (box Y) R) : Shorten.Smaller X Y R := by
  obtain ⟨a,k,rfl⟩ := Shorten.readBox (X := X) l
  obtain ⟨b,t,e⟩ := Shorten.readBox (X := Y) r
  have g := congrArg (sub (plug ident)) (app.inj (lam.inj e)).2
  rw [cancel,cancel] at g
  cases g
  exact ⟨_,k,t,by simp only [nodes,nodesRen]; omega⟩

/-- A competing input is either a different tagged solution or a generic call.
    Both list endpoints are of the second kind. -/
inductive Other (c : Stages.Data) (i : Nat) : Closed → Prop where
  | tag {j : Nat} : i ≠ j → Other c i (escape c j)
  | gen {X : Closed} : Generic (outer c) X → Other c i X

theorem apart (h : Other c i X) : X ≠ escape c i := by
  intro e
  cases h with
  | tag ne =>
    have a := congrArg (sub (plug ident)) (app.inj (lam.inj e)).2
    change sub (plug ident) (ren some _) = sub (plug ident) (ren some _) at a
    rw [cancel,cancel] at a
    exact ne (witnessDistinct _ _ (by rw [(app.inj a.symm).2]; exact .refl))
  | gen u => rw [e] at u; exact noBinder u

theorem smaller (h : Other c i X) (l : Red (escape c i) R) (r : Red X R) :
    ∃ Z P, Other c i Z ∧ Red (inner c (escape c i)) P ∧ Red (inner c Z) P ∧
      nodes P < nodes R := by
  cases h with
  | tag ne =>
    obtain ⟨P,u,v,t⟩ := boxJoin l r
    obtain ⟨a,b⟩ := Shorten.both ne u v
    rw [dualOut] at a b
    exact ⟨_,P,.tag ne,a,b,t⟩
  | gen g =>
    obtain ⟨Z,k,w⟩ := next g
    obtain ⟨_,rfl,_⟩ := Shorten.binder l
    have q := through (w.trans (.step (expose c Z) .refl)) r
    obtain ⟨P,u,v,t⟩ := boxJoin l q
    rcases Shorten.casesState u with ⟨_,e⟩ | a
    · obtain ⟨_,f,_⟩ := Shorten.binder v
      cases e.symm.trans f
    · rw [dualOut] at a
      exact ⟨Z,P,.gen k,a,v,t⟩

/-- Once a path moves away from its start, the first change must be
    a smaller join. A list link cannot touch the start. -/
theorem classify (h : Other (data m) i Z)
    (v : Links.Vertex (data m) (escape (data m) i) Z X) :
    X = escape (data m) i ∨ Other (data m) i X := by
  cases v with
  | start => exact .inl rfl
  | stop => exact .inr h
  | first k => exact .inr (.gen (leftChoice m k))
  | second k => exact .inr (.gen (rightChoice m k))

theorem cross {b : Nat} (h : Other (data m) i Z)
    (p : Links.Chain (data m) (escape (data m) i) Z b X Y)
    (ih : ∀ {W P}, Other (data m) i W → Red (escape (data m) i) P →
      Red W P → nodes P < b → False) :
    X = escape (data m) i ↔ Y = escape (data m) i := by
  induction p with
  | refl => rfl
  | link k =>
    exact iff_of_false (apart (.gen (leftChoice m k))) (apart (.gen (rightChoice m k)))
  | join a d l r t =>
    rcases classify h a with e | u <;> rcases classify h d with f | v
    · exact iff_of_true e f
    · rw [e] at l; exact (ih v l r t).elim
    · rw [f] at r; exact (ih u r l t).elim
    · exact iff_of_false (apart u) (apart v)
  | symm _ u => exact u.symm
  | trans _ _ u v => exact u.trans v

theorem disjoint {X R : Closed} (h : Other (data m) i X) (l : Red (escape (data m) i) R)
    (r : Red X R) : False := by
  obtain ⟨Z,P,u,v,w,t⟩ := smaller h l r
  apply apart u
  apply (cross u (Links.extract v w) ?_).mp rfl
  intro W Q d a e lt
  exact disjoint d a e
termination_by nodes R
decreasing_by exact Nat.lt_trans lt t

theorem unequal (h : Other (data m) i X) : ¬ Beta (escape (data m) i) X := by
  intro eq
  obtain ⟨_,l,r⟩ := churchRosser.mp eq
  exact disjoint h l r

theorem distinct (m : Menu) (i j : Nat) :
    Beta (escape (data m) i) (escape (data m) j) → i = j := by
  intro h
  by_cases eq : i = j
  · exact eq
  · exact (unequal (.tag eq) h).elim

theorem outside (m : Menu) (i : Nat) (h : Fpc Y) :
    ¬ Beta (escape (data m) i) (Y ·ₗ outer (data m)) :=
  unequal (.gen (called h .refl))

end Escape

/-- Every closed fixed point combinator gives one and the same closed
    fixed class for C. Countably many other classes exist for this C. -/
theorem collapse :
    ∃ (C Y₀ : Closed) (u : Nat → Closed), Fpc Y₀ ∧ Fixed C (Y₀ ·ₗ C) ∧
      (∀ Y, Fpc Y → Beta (Y ·ₗ C) (Y₀ ·ₗ C)) ∧
      (∀ i, Fixed C (u i)) ∧ (∀ i j, Beta (u i) (u j) → i = j) ∧
      (∀ i Y, Fpc Y → ¬ Beta (u i) (Y ·ₗ C)) := by
  obtain ⟨m⟩ := enumerate
  exact ⟨outer (data m), Stages.Y, escape (data m), turing,
    (called turing .refl).fixed, fun _ h => (same m h).trans (same m turing).symm,
    escapeFixed _, distinct m, fun i _ h => outside m i h⟩

theorem controls :
    ∃ C X Y : Closed, Fixed C X ∧ Fixed C Y ∧ ¬ Beta X Y ∧
      ¬ Beta X (Stages.Y ·ₗ C) ∧ Fixed C (Stages.Y ·ₗ C) := by
  obtain ⟨m⟩ := enumerate
  exact ⟨outer (data m), escape (data m) 0, escape (data m) 1,
    escapeFixed _ _, escapeFixed _ _, fun h => Nat.zero_ne_one (distinct m 0 1 h),
    outside m 0 turing, (called turing .refl).fixed⟩

end FrontierResearch.Canonical
