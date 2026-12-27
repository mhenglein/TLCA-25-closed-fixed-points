# Diagonal.lean

Historical Lean input for coordinator/diagonal-two. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.BohmSeed
import FrontierResearch.Shorten

/- Do the two tests with distinct injection and input tags force an open
   equation, without an eta rule? Does that give the actual infinite count?
   Only assumption on each payload function is injection of its tagged
   operation on closed classes. This concerns a test for a special class
   of programs. It does not derive such probes for arbitrary operators. -/
namespace TwoTests
open FrontierResearch FrontierResearch.T FrontierResearch.BohmSeed
set_option autoImplicit false
local infixl:67 " @@ " => T.app
variable {A B C : Type} {m n p q : T A} {a b r s i j : Nat}

def d : T A := lam (var none @@ var none)
def o : T A := d @@ d
def Z (r : Nat) : T A := o @@ tag r
def test (a : Nat) (L : T A) := lam (Z a @@ (ren some L @@ var none))
def eta (f : T A) := lam (ren some f @@ var none)
def it (f : T A) : Nat → T A → T A
  | 0, m => m
  | j+1, m => f @@ it f j m
def InJ (g : Closed) := ∀ u v : Closed, Beta (g @@ u) (g @@ v) → Beta u v
def lifts (x : Closed) : T A := ren (fun k => nomatch k) x

theorem rD : Rigid (d : T A) := by
  apply rigidLam
  intro t h
  cases h with
  | app e g => cases e; cases g; rfl

theorem rO : Rigid (o : T A) := by
  intro t h
  cases h with
  | app e g => rw [rD e,rD g];rfl
  | root e g =>
    cases e with
    | app k l => cases k; cases l; rw [rD g]; rfl

theorem rT (k : Nat) : Rigid (tag k : T A) := rigidLam (rigidSpine _ _)
theorem rZ (k : Nat) : Rigid (Z k : T A) := by
  intro t h
  cases h with
  | app e g => rw [rO e,rT _ g];rfl

theorem renZ (k : Nat) (f : A → B) : ren f (Z k) = Z k := by
  simp only [Z,ren,tagRen];rfl
theorem subZ (k : Nat) (f : A → T B) : sub f (Z k) = Z k := by
  simp only [Z,sub,tagSub];rfl
theorem zInj (h : (Z i : T A) = Z j) : i=j := tagInj _ _ (app.inj h).2
theorem tagClosed (k : Nat) (v : T A) :
    Beta (test k m @@ v) (Z k @@ (m @@ v)) := by
  apply Beta.trans Beta.root
  simp only [sub,subZ,cancel,plug]
  exact .refl

theorem pushRed (h : Red m n) (σ : A → T B) : Red (sub σ m) (sub σ n) :=
  h.map (fun h => h.subst (fun _ => Par.refl _))

theorem pushBeta (h : Beta m n) (σ : A → T B) : Beta (sub σ m) (sub σ n) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  exact (pushRed u σ).sound.trans (pushRed v σ).sound.symm

theorem zShape {u : T A} (h : Red (Z i @@ m) u) :
    ∃ k, u = Z i @@ k ∧ Red m k := by
  generalize e : Z i @@ m = st at h
  induction h generalizing m with
  | refl => exact ⟨_,e.symm,.refl⟩
  | step z _ ih =>
    subst e
    cases z with
    | app l g =>
      cases rZ _ l
      obtain ⟨_,a,b⟩ := ih rfl
      exact ⟨_,a,.step g b⟩

theorem peelZ (h : Beta (Z i @@ m) (Z j @@ n)) : i=j ∧ Beta m n := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  obtain ⟨_,e,d⟩ := zShape u
  obtain ⟨_,b,f⟩ := zShape v
  obtain ⟨a,rfl⟩ := app.inj (e.symm.trans b)
  exact ⟨zInj a,d.sound.trans f.sound.symm⟩

/-- Left is the actual term. Right is open syntax. At a supplied
    operator only the tagged head is needed. Its payload is opaque. -/
inductive View (a r : Nat) : {A : Type} → A → A → T A → T A → Prop where
  | sym {A : Type} {x y : A} (z : A) : View a r x y (var z) (var z)
  | ap {A : Type} {x y : A} {m n p q : T A} :
      View a r x y m p → View a r x y n q → View a r x y (m @@ n) (p @@ q)
  | abs {A : Type} {x y : A} {m p : T (Option A)} :
      View a r (some x) (some y) m p → View a r x y (lam m) (lam p)
  | obs {A : Type} {x y : A} : View a r x y (Z r) (var y)
  | arg {A : Type} {x y : A} {u : T (Option A)} :
      View a r x y (lam (Z a @@ u)) (var x)
  | hit {A : Type} {x y : A} {u k : T A} :
      View a r x y (Z a @@ u) (var x @@ k)

variable {x y : A}
theorem View.same (x y : A) (m : T A) : View a r x y m m := by
  induction m with
  | var z => exact .sym _
  | app _ _ l g => exact .ap (l x y) (g x y)
  | lam _ k => exact .abs (k _ _)

theorem View.send (h : View a r x y m p) (e : A → B) :
    View a r (e x) (e y) (ren e m) (ren e p) := by
  induction h generalizing B with
  | sym => exact .sym _
  | ap _ _ l g => exact .ap (l _) (g _)
  | abs _ ih => exact .abs (ih (Option.map e))
  | obs => rw [renZ]; exact .obs
  | arg => simp only [ren,renZ]; exact .arg
  | hit => simp only [ren,renZ]; exact .hit

theorem View.put (h : View a r x y m p) {e f : A → T B} {u v : B}
    (l : f x = var u) (g : f y = var v) (c : ∀ i, View a r u v (e i) (f i)) :
    View a r u v (sub e m) (sub f p) := by
  induction h generalizing B with
  | sym z => exact c z
  | ap _ _ j k => exact .ap (j l g c) (k l g c)
  | abs _ ih =>
    refine View.abs (ih ?_ ?_ ?_)
    · rw [up,l]; rfl
    · rw [up,g]; rfl
    · rintro (_|i)
      · exact .sym _
      · exact (c i).send some
  | obs => rw [subZ,sub,g]; exact .obs
  | arg => simp only [sub,subZ,l]; exact .arg
  | hit => simp only [sub,subZ,l]; exact .hit

theorem View.pass (h : View a r x y m p) (e : Par m n) :
    ∃ q, View a r x y n q ∧ Par p q := by
  induction e with
  | var z =>
    cases h
    exact ⟨_,.sym _,.var _⟩
  | app e g j k =>
    cases h with
    | ap l t =>
      obtain ⟨_,a,b⟩ := j l
      obtain ⟨_,c,d⟩ := k t
      exact ⟨_,.ap a c,.app b d⟩
    | obs =>
      rw [rO e,rT _ g]
      exact ⟨_,.obs,.refl _⟩
    | hit =>
      rw [rZ _ e]
      exact ⟨_,.hit,.refl _⟩
  | lam e j =>
    cases h with
    | abs t =>
      obtain ⟨_,a,b⟩ := j t
      exact ⟨_,.abs a,.lam b⟩
    | arg =>
      cases e with
      | app c _ => rw [rZ _ c];exact ⟨_,.arg,.refl _⟩
  | root e _ j k =>
    cases h with
    | ap l t =>
      cases l with
      | abs c =>
        obtain ⟨p,h1,h2⟩ := j c
        obtain ⟨q,h3,h4⟩ := k t
        refine ⟨_,?_,.root h2 h4⟩
        refine View.put h1 rfl rfl ?_
        rintro (_|i)
        · exact h3
        · exact .sym _
      | arg =>
        cases e with
        | app c _ =>
          simp only [rZ _ c,sub,subZ]
          exact ⟨_,.hit,.refl _⟩

theorem View.follow (h : View a r x y m p) (e : Red m n) :
    ∃ q, View a r x y n q ∧ Red p q := by
  induction e generalizing p with
  | refl => exact ⟨_,h,.refl⟩
  | step v _ ih =>
    obtain ⟨_,a,b⟩ := h.pass v
    obtain ⟨_,c,d⟩ := ih a
    exact ⟨_,c,.step b d⟩

theorem View.spi {z : A} (h : View a r x y (spine z i) p) : p = spine z i := by
  induction i generalizing p with
  | zero => cases h; rfl
  | succ i ih =>
    rw [spine] at h
    cases h with
    | ap l u => cases l;rw [ih u];rfl

theorem View.tg (h : View a r x y (tag i) p) : p=tag i := by
  unfold tag at *
  cases i with
  | zero => cases h with | abs k => cases k;rfl
  | succ i => cases h with
    | abs k => rw [k.spi]

theorem View.double (h : View a r x y d p) : p=d := by
  cases h with
  | abs k =>
    cases k with
    | ap l t => cases l;cases t;rfl

theorem View.omega (h : View a r x y o p) : p=o := by
  cases h with
  | ap l t => rw [l.double,t.double]; rfl

theorem View.probe (h : View a r x y (Z i) p) :
    p=Z i ∨ (i=r ∧ p=var y) := by
  unfold Z at h
  generalize eq : (tag i : T A) = t at h
  cases h with
  | ap l u =>
    subst t
    left;rw [l.omega,u.tg];rfl
  | obs => exact .inr ⟨tagInj _ _ eq,rfl⟩

theorem View.head (h : View a r x y (Z i @@ m) p) :
    ∃ k, p=Z i @@ k ∨ i=r ∧ p=var y @@ k ∨ i=a ∧ p=var x @@ k := by
  generalize eq : (Z i : T A) = t at h
  cases h with
  | obs => cases eq
  | ap l _ =>
    subst t
    rcases l.probe with rfl | ⟨rfl,rfl⟩
    · exact ⟨_,.inl rfl⟩
    · exact ⟨_,.inr (.inl ⟨rfl,rfl⟩)⟩
  | hit => exact ⟨_,.inr (.inr ⟨zInj eq,rfl⟩)⟩

theorem HeadView {u : T A} (h : View a r x y u p) (e : Beta u (Z i @@ m)) :
    ∃ k, Red p (Z i @@ k) ∨ i=r ∧ Red p (var y @@ k) ∨ i=a ∧ Red p (var x @@ k) := by
  obtain ⟨_,s,t⟩ := churchRosser.mp e
  obtain ⟨_,rfl,_⟩ := zShape t
  obtain ⟨_,c,d⟩ := h.follow s
  obtain ⟨k,e⟩ := c.head
  refine ⟨k,?_⟩
  rcases e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl d
  · exact .inr (.inl ⟨rfl,d⟩)
  · exact .inr (.inr ⟨rfl,d⟩)

abbrev U := Option (Option Empty)
abbrev F : U := none
abbrev Y : U := some none
def close (a r : Nat) (l : Closed) : U → Closed
  | none => test a l
  | some none => Z r
  | some (some k) => nomatch k
def appAt (a r : Nat) (l : Closed) := sub (close a r l)
variable {l w : Closed} {u : T U}
theorem see (u : T U) (l : Closed) :
    View a r F Y (lifts (appAt a r l u)) u := by
  unfold lifts appAt
  rw [renSub]
  suffices v : View a r F Y (sub (fun x => ren (fun k : Empty => nomatch k) (close a r l x)) u)
        (sub var u) by rwa [subId] at v
  apply View.put (View.same F Y u) rfl rfl
  rintro (_|(_|k))
  · simp only [close,test,ren,renZ];exact .arg
  · rw [close,renZ];exact .obs
  · cases k

theorem readAt {v : Closed} (h : Beta (appAt a r l u) (Z i @@ v)) :
    ∃ k, Red u (Z i @@ k) ∨ i=r ∧ Red u (var Y @@ k) ∨ i=a ∧ Red u (var F @@ k) := by
  have t := Factor.weaken h (fun k : Empty => (nomatch k : U))
  rw [ren,renZ] at t
  exact HeadView (see u l) t

theorem readProbe {k : Nat} (h : Beta (appAt a r l u) (Z k)) (ne : k ≠ r) :
    Red u (Z k) := by
  have t := Factor.weaken h (fun k : Empty => (nomatch k : U))
  rw [renZ] at t
  obtain ⟨_,e,g⟩ := churchRosser.mp t
  cases Rigid.eq (rZ _) g
  obtain ⟨_,v,d⟩ := (see (a:=a) (r:=r) u l).follow e
  rcases v.probe with rfl | ⟨k,_⟩
  · exact d
  · exact False.elim (ne k)

structure Apart (a r b s : Nat) : Prop where
  ab : a ≠ b
  as' : a ≠ s
  rb : r ≠ b
  rs : r ≠ s
  ar : a ≠ r
  bs : b ≠ s

theorem readBoth {v v' : Closed} (_d : Apart a r b s)
    (e : Beta (appAt a r l u) (Z i @@ v))
    (h : Beta (appAt b s w u) (Z j @@ v')) (different : i ≠ j) :
    (i=r ∧ ∃ k, Red u (var Y @@ k)) ∨ (i=a ∧ ∃ k, Red u (var F @@ k)) := by
  obtain ⟨k,t⟩ := readAt e
  rcases t with g|⟨t,g⟩|⟨t,g⟩
  · have c := (pushRed g (close b s w)).sound.symm.trans h
    rw [sub,subZ] at c
    exact False.elim (different (peelZ c).1)
  · exact .inl ⟨t,k,g⟩
  · exact .inr ⟨t,k,g⟩

theorem readOp (d : Apart a r b s) (il : InJ (test a l)) (iw : InJ (test b w))
    {v v' : Closed}
    (e : Beta (appAt a r l u) (test a l @@ v))
    (h : Beta (appAt b s w u) (test b w @@ v')) :
    ∃ k, Red u (var F @@ k) ∧ Beta (appAt a r l k) v ∧ Beta (appAt b s w k) v' := by
  rcases readBoth d (e.trans (tagClosed _ _)) (h.trans (tagClosed _ _)) d.ab with
    ⟨t,_⟩|⟨_,k,f⟩
  · exact False.elim (d.ar t)
  exact ⟨k,f,il _ _ ((pushRed f _).sound.symm.trans e),
    iw _ _ ((pushRed f _).sound.symm.trans h)⟩

theorem readStep (d : Apart a r b s)
    {v v' : Closed}
    (e : Beta (appAt a r l u) (Z r @@ v))
    (h : Beta (appAt b s w u) (Z s @@ v')) :
    ∃ k, Red u (var Y @@ k) ∧ Beta (appAt a r l k) v ∧ Beta (appAt b s w k) v' := by
  rcases readBoth d e h d.rs with ⟨_,k,f⟩|⟨t,_⟩
  · have g1 : Beta (Z r @@ appAt a r l k) (Z r @@ v) :=
      (pushRed f (close a r l)).sound.symm.trans e
    have g2 : Beta (Z s @@ appAt b s w k) (Z s @@ v') :=
      (pushRed f (close b s w)).sound.symm.trans h
    exact ⟨k,f,(peelZ g1).2,(peelZ g2).2⟩
  · exact False.elim (d.ar t.symm)

theorem powers (d : Apart a r b s) (il : InJ (test a l)) (iw : InJ (test b w))
    (e : Beta (appAt a r l u) (it (test a l) i (Z r @@ test a l)))
    (h : Beta (appAt b s w u) (it (test b w) j (Z s @@ test b w))) :
    i=j ∧ ∃ k, Red u (it (var F) i (var Y @@ k)) ∧
                   Beta (appAt a r l k) (test a l) ∧ Beta (appAt b s w k) (test b w) := by
  induction i generalizing j u with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,readStep d e h⟩
    | succ j =>
      rcases readBoth d e (h.trans (tagClosed _ _)) d.rb with ⟨_,k,f⟩|⟨t,_⟩
      · have g : Beta (Z s @@ appAt b s w k) (Z b @@ _) :=
          (pushRed f (close b s w)).sound.symm.trans (h.trans (tagClosed _ _))
        exact False.elim (d.bs (peelZ g).1.symm)
      · exact False.elim (d.ar t.symm)
  | succ i ih =>
    cases j with
    | zero =>
      rcases readBoth d (e.trans (tagClosed _ _)) h d.as' with ⟨t,_⟩|⟨_,k,f⟩
      · exact False.elim (d.ar t)
      · have g : Beta (test b w @@ appAt b s w k) (Z s @@ _) :=
          (pushRed f (close b s w)).sound.symm.trans h
        exact False.elim (d.bs (peelZ ((tagClosed _ _).symm.trans g)).1)
    | succ j =>
      rw [it] at e h
      obtain ⟨_,f,g1,g2⟩ := readOp d il iw e h
      obtain ⟨rfl,k,t,z1,z2⟩ := ih g1 g2
      exact ⟨rfl,k,f.trans (.app .refl t),z1,z2⟩
theorem exposed (e : Red (m @@ n) p) (rig : Rigid n) :
    (∃ h, Red m h ∧ p=h @@ n) ∨ ∃ b, Red m (lam b) ∧ Red (sub (plug n) b) p := by
  generalize eq : m @@ n = z at e
  induction e generalizing m with
  | refl => exact .inl ⟨_,.refl,eq.symm⟩
  | step t v ih =>
    subst eq
    cases t with
    | app k c =>
      cases rig c
      rcases ih rfl with ⟨_,g,h⟩|⟨_,g,h⟩
      · exact .inl ⟨_,.step k g,h⟩
      · exact .inr ⟨_,.step k g,h⟩
    | root k c =>
      cases rig c
      exact .inr ⟨_,.step (.lam k) .refl,v⟩

theorem rigidV (x : A) : Rigid (var x) := by
  intro _ e; cases e; rfl

theorem readPort (d : Apart a r b s) (il : InJ (test a l)) (iw : InJ (test b w))
    (e : Beta (appAt a r l u) (test a l)) (h : Beta (appAt b s w u) (test b w))
    (k : Nat) (ne : k ≠ r) : Red (u @@ Z k) (var F @@ Z k) := by
  have x : Beta (appAt a r l (u @@ Z k)) (test a l @@ Z k) := by
    unfold appAt
    rw [sub,subZ]
    exact .app e .refl
  have y : Beta (appAt b s w (u @@ Z k)) (test b w @@ Z k) := by
    unfold appAt
    rw [sub,subZ]
    exact .app h .refl
  obtain ⟨_,g,j,_⟩ := readOp d il iw x y
  exact g.trans (.app .refl (readProbe j ne))

theorem openPort (t : T (Option U)) (k : Nat)
    (eq : Red (sub (plug (Z k)) t) (var F @@ Z k)) :
    Red t (var (some F) @@ Z k) ∨ Red t (var (some F) @@ var none) := by
  have h : View 0 k none none (ren some (sub (plug (Z k)) t)) t := by
    rw [renSub]
    suffices v : View 0 k none none
        (sub (fun x => ren some (plug (Z k) x)) t) (sub var t) by rwa [subId] at v
    apply View.put (View.same none none t) rfl rfl
    rintro (_|j)
    · rw [plug,renZ];exact .obs
    · exact .sym _
  have g : Red (ren some (sub (plug (Z k)) t)) (ren some (var F @@ Z k)) :=
    eq.map (fun h => h.rename _)
  rw [ren,ren,renZ] at g
  obtain ⟨_,v,d⟩ := h.follow g
  cases v with
  | ap v t =>
    cases v
    rcases t.probe with rfl | ⟨_,rfl⟩
    · exact .inl d
    · exact .inr d

theorem reflectPort (d : Apart a r b s) (il : InJ (test a l)) (iw : InJ (test b w))
    (e : Beta (appAt a r l u) (test a l)) (h : Beta (appAt b s w u) (test b w)) :
    Red u (var F) ∨ Red u (eta (var F)) := by
  have r1 := readPort d il iw e h (r+1) (by omega)
  rcases exposed r1 (rZ _) with ⟨_,z,t⟩|⟨m,z,t⟩
  · cases t;exact .inl z
  rcases openPort m (r+1) t with c|c
  · have r2 := readPort d il iw e h (r+2) (by omega)
    have g : Red (u @@ Z (r+2)) (var F @@ Z (r+1)) := by
      apply Red.trans (.app (z.trans c.lam) .refl)
      refine Red.step (.root (.refl _) (.refl _)) ?_
      rw [sub,subZ]
      exact .refl
    have rr (k : Nat) : Rigid (var F @@ Z k) := by
      intro _ z
      cases z with
      | app c d => cases c;rw [rZ _ d]
    have w := zInj (app.inj (rigidBeta (rr _) (rr _) (g.sound.symm.trans r2.sound))).2
    omega
  · exact .inr (z.trans c.lam)

theorem portIter {v n : T A} (h : Red m n) (k : Nat) :
    Red (it v k m) (it v k n) := by
  induction k with
  | zero => exact h
  | succ _ g => exact .app .refl g

def calls (g : Closed) := (lifts g : T U) @@ var Y @@ var F

theorem cLift {g : Closed} (f : A → T Empty) : sub f (lifts g) = g := by
  rw [lifts,subRen]
  have e : (fun x : Empty => f (nomatch x)) = var := by funext x;cases x
  rw [e,subId]

theorem openLaw {g : Closed} (d : Apart a r b s)
    (il : InJ (test a l)) (iw : InJ (test b w))
    (e : Beta (g @@ Z r @@ test a l) (it (test a l) i (Z r @@ test a l)))
    (h : Beta (g @@ Z s @@ test b w) (it (test b w) j (Z s @@ test b w))) :
    i=j ∧ (Red (calls g) (it (var F) i (var Y @@ var F)) ∨
           Red (calls g) (it (var F) i (var Y @@ eta (var F)))) := by
  have ea : Beta (appAt a r l (calls g)) (it (test a l) i (Z r @@ test a l)) := by
    unfold appAt calls
    simp only [sub,cLift,close]
    exact e
  have hb : Beta (appAt b s w (calls g)) (it (test b w) j (Z s @@ test b w)) := by
    unfold appAt calls
    simp only [sub,cLift,close]
    exact h
  obtain ⟨z,_,p,r0,r1⟩ := powers d il iw ea hb
  refine ⟨z,?_⟩
  rcases reflectPort d il iw r0 r1 with u|u
  · exact .inl (p.trans (portIter (.app .refl u) i))
  · exact .inr (p.trans (portIter (.app .refl u) i))
def inv (m : T A) := ren some m @@ var none

theorem unapply {t : T (Option A)} (e : Red (inv m) t) :
    Red m (lam t) ∨ ∃ u, Red m u ∧ t=ren some u @@ var none := by
  rcases exposed e (rigidV _) with ⟨_,v,w⟩|⟨_,v,w⟩
  · obtain ⟨_,p,rfl⟩ := Recurrence.unrename m v
    exact .inr ⟨_,p,w⟩
  · obtain ⟨r,p,q⟩ := Recurrence.unrename m v
    cases r with
    | app => cases q
    | var => cases q
    | lam b =>
      cases q
      have u : (fun x : Option A => plug (var none) (Option.map some x)) = var := by
        funext x;cases x <;>rfl
      rw [subRen,u,subId] at w
      exact .inl (p.trans w.lam)

def body (i : Nat) (k : T U) := it (var F) i (var Y @@ k)
def program (i : Nat) (k : T U) := lam (lam (body i k))

theorem closeLaw {g : Closed} {k : T U} (h : Red (calls g) (body i k)) :
    Red g (program i k) ∨ (i = 0 ∧ Red g ident) := by
  have v : Red (inv (inv g)) (body i k) := by
    have e : inv (inv g) = calls g := by
      unfold inv calls lifts
      rw [ren,renRen]
      have r : (fun x : Empty => (some (some x) : U)) = (fun x => nomatch x) :=
        by funext x;cases x
      rw [r];rfl
    rwa [e]
  rcases unapply v with d|⟨z,d,a⟩
  · rcases unapply d with p | ⟨_,_,p⟩
    · exact .inl p
    · cases p
  · cases i with
    | zero =>
      have q : var (some none) = ren some z := (app.inj a).1
      have s : z=var none := by cases z <;> cases q;rfl
      subst z
      rcases unapply d with p | ⟨_,_,p⟩
      · exact .inr ⟨rfl,p⟩
      · cases p
    | succ i =>
      have q : it (var F) i (var Y @@ k) = var none := (app.inj a).2
      cases i <;> cases q

def Form (g : Closed) (i : Nat) :=
  Red g (program i (var F)) ∨ Red g (program i (eta (var F))) ∨ (i=0 ∧ Red g ident)

theorem forced {g : Closed} (d : Apart a r b s)
    (il : InJ (test a l)) (iw : InJ (test b w))
    (e : Beta (g @@ Z r @@ test a l) (it (test a l) i (Z r @@ test a l)))
    (h : Beta (g @@ Z s @@ test b w) (it (test b w) j (Z s @@ test b w))) :
    i=j ∧ Form g i := by
  obtain ⟨q,h0|h1⟩ := openLaw d il iw e h
  · rcases closeLaw h0 with c|c
    · exact ⟨q,.inl c⟩
    · exact ⟨q,.inr (.inr c)⟩
  · exact ⟨q,.inr (closeLaw h1)⟩

theorem putInv (f x : T A) :
    sub (plug x) (inv f) = f @@ x := by rw [inv,sub,cancel];rfl

theorem etaGood {t : T (Option A)} : Beta (eta (lam t)) (lam t) := by
  apply Beta.lam
  apply Beta.trans Beta.root
  have u : (fun x : Option A => plug (var none) (Option.map some x)) = var := by
    funext x;cases x <;>rfl
  rw [subRen,u,subId]
  exact .refl

theorem subIt (σ : A → T B) (k : Nat) :
    sub σ (it m k n) = it (sub σ m) k (sub σ n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [it,sub,ih];rfl

theorem congrIt (m : T A) (k : Nat) (e : Beta p q) :
    Beta (it m k p) (it m k q) := by
  induction k with
  | zero => exact e
  | succ k ih => exact .app .refl ih

theorem run (i : Nat) (k : T U) (x v : Closed) :
    Beta (program i k @@ x @@ v)
      (it v i (x @@ sub (plug v) (sub (up (plug x)) k))) := by
  refine Beta.trans (.app .root .refl) (Beta.trans .root ?_)
  simp only [body,subIt,sub,up,F,Y,plug,cancel]
  exact .refl

theorem converse {g : Closed} (h : Form g i) (x : Closed) (v : T (Option Empty)) :
    Beta (g @@ x @@ lam v) (it (lam v) i (x @@ lam v)) := by
  rcases h with c|c|⟨rfl,c⟩
  · exact (Beta.app (.app c.sound .refl) .refl).trans (run _ _ _ _)
  · apply (Beta.app (.app c.sound .refl) .refl).trans
    apply (run _ _ _ _).trans
    apply congrIt
    apply Beta.app .refl
    exact etaGood
  · exact .app (c.sound.app .refl |>.trans .root) .refl

abbrev Body := T (Option Empty)
def f : Body := var none
def call (w : Body) : Body :=
  lam (lam (ren some (ren some w) @@ (var (some none) @@ var (some none) @@ var none)))
def S (i : Body) := call f @@ call f @@ i
def X (i : Closed) : Closed := lam (S (ren some i))

def next : Body := lam (ren some f @@ (ren some (call f) @@ ren some (call f) @@ var none))

theorem first (i : Body) : WeakHead.Head (S i) (next @@ i) := by
  apply WeakHead.Head.left
  exact .root

theorem second (i : Body) : WeakHead.Head (next @@ i) (f @@ S i) := by
  exact .root

theorem earlier (i : Body) : Beta (S i) (f @@ S i) :=
  Red.sound (.step (first i).par (.step (second i).par .refl))

theorem unfoldK (i : Nat) (n : Body) : Beta (it f i (S n)) (S n) := by
  induction i with
  | zero => exact .refl
  | succ i e => exact (Beta.app .refl e).trans (earlier _).symm

theorem tagR {i : Body} (z : Body) (e : Red (S i) z) :
    (∃ h k, z=h @@ k ∧ h≠f ∧ Red i k) ∨ ∃ h, z=f @@ h ∧ Red (S i) h := by
  rcases Shorten.expose (first i) e with k|k
  · cases k with
    | app k t =>
      cases k
      left
      exact ⟨_,_,rfl,(by intro d;cases d),t⟩
  rcases Shorten.expose (second i) k with t|t
  · cases t with
    | app z p =>
      cases z
      left
      exact ⟨_,_,rfl,(by intro d;cases d),p⟩
  obtain ⟨_,path,bt⟩ := WeakHead.factor t
  cases path with
  | step a => cases a with | left b => cases b
  | refl =>
    cases bt with
    | app a b =>
      cases a
      exact .inr ⟨_,rfl,b⟩

theorem lastTag {i j : Body} (z : Body) (e : Red (S i) z) (h : Red (S j) z) :
    Beta i j := by
  rcases tagR _ e with ⟨_,_,u,v,g⟩ | ⟨_,u,v⟩ <;>
    rcases tagR _ h with ⟨_,_,t,w,d⟩ | ⟨_,t,w⟩
  · cases (app.inj (u.symm.trans t)).2
    exact g.sound.trans d.sound.symm
  · exact False.elim (v (app.inj (u.symm.trans t)).1)
  · exact False.elim (w (app.inj (t.symm.trans u)).1)
  · cases (app.inj (u.symm.trans t)).2
    exact lastTag _ v w
termination_by sizeOf z
decreasing_by subst z; simp; omega

theorem distinctX (i j : Closed) (h : Beta (X i) (X j)) : Beta i j := by
  obtain ⟨_,s,t⟩ := churchRosser.mp h
  obtain ⟨_,a,b⟩ := Shorten.binder s
  obtain ⟨_,d,g⟩ := Shorten.binder t
  cases lam.inj (a.symm.trans d)
  have e := pushBeta (lastTag _ b g) (plug ident)
  rw [cancel,cancel] at e
  exact e

theorem appX (v : Body) (n : Closed) :
    Beta (ren some (X n) @@ v) (call v @@ call v @@ ren some n) := by
  refine Beta.trans Beta.root ?_
  have h : sub (plug v) (ren (Option.map some) (ren some n)) = ren some n := by
    have d := cancel (ren some n) v
    rw [renRen] at d ⊢
    exact d
  simp only [S,ren,sub,h,call,f,up,plug,Option.map]
  exact .refl

theorem etaCall : Beta (call (eta f)) (call f) := by
  apply Beta.lam
  apply Beta.lam
  exact Beta.root

theorem allFixed {g : Closed} (h : Form g i) (n : Closed) : Fixed g (X n) := by
  rcases h with c|c|⟨rfl,c⟩
  · apply (Beta.app c.sound .refl).trans
    apply Beta.trans Beta.root
    apply Beta.lam
    simp only [body,subIt,sub,F,Y,up,plug]
    exact (congrIt f _ (appX f n)).trans (unfoldK _ _)
  · apply (Beta.app c.sound .refl).trans
    apply Beta.trans Beta.root
    apply Beta.lam
    have e : Beta (ren some (X n) @@ eta f) (S (ren some n)) :=
      (appX (eta f) n).trans (.app (.app etaCall etaCall) .refl)
    simp only [body,subIt,sub,F,Y,up,plug,eta,ren]
    exact (congrIt f _ e).trans (unfoldK _ _)
  · exact (Beta.app c.sound .refl).trans .root

theorem formInfinite {g : Closed} (h : Form g i) : Infinite g :=
  ⟨fun n => X (witness n),fun _ => allFixed h _,
    fun i j e => witnessDistinct i j (distinctX _ _ e)⟩

theorem diagonal {g : Closed} (d : Apart a r b s)
    (il : InJ (test a l)) (iw : InJ (test b w))
    (e : Beta (g @@ Z r @@ test a l) (it (test a l) i (Z r @@ test a l)))
    (h : Beta (g @@ Z s @@ test b w) (it (test b w) j (Z s @@ test b w))) :
    i=j ∧ Form g i ∧ Infinite g := by
  obtain ⟨t,c⟩ := forced d il iw e h
  exact ⟨t,c,formInfinite c⟩

#print axioms openLaw
#print axioms forced
#print axioms converse
#print axioms distinctX
#print axioms allFixed
#print axioms diagonal
theorem injTest (a : Nat) (l : Closed) : InJ (test a l) ↔ InJ l := by
  constructor
  · intro inj x y e
    exact inj _ _ ((tagClosed _ _).trans ((Beta.app .refl e).trans (tagClosed _ _).symm))
  · intro inj x y e
    exact inj _ _ (peelZ ((tagClosed _ _).symm.trans (e.trans (tagClosed _ _)))).2

theorem injId : InJ ident := by
  intro u v d
  have a (k : Closed) : Beta (ident @@ k) k := .root
  exact (a _).symm.trans (d.trans (a _))

def Accept (g : Closed) (r a : Nat) (l : Closed) (i : Nat) :=
  Beta (g @@ Z r @@ test a l) (it (test a l) i (Z r @@ test a l))

theorem exactTest {g : Closed} (d : Apart a r b s)
    (il : InJ l) (iw : InJ w) :
    (Accept g r a l i ∧ Accept g s b w j) ↔
    i = j ∧ (Beta g (program i (var F)) ∨ Beta g (program i (eta (var F)))
       ∨ (i = 0 ∧ Beta g ident)) := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨t,c | c | ⟨z,c⟩⟩ := forced d ((injTest _ _).mpr il) ((injTest _ _).mpr iw) e h
    · exact ⟨t,.inl c.sound⟩
    · exact ⟨t,.inr (.inl c.sound)⟩
    · exact ⟨t,.inr (.inr ⟨z,c.sound⟩)⟩
  · rintro ⟨rfl,c⟩
    have act (r a : Nat) (x : Closed) : Accept g r a x i := by
      have use {g' : Closed} (e : Beta g g') (f : Form g' i) : Accept g r a x i :=
        (Beta.app (e.app .refl) .refl).trans (converse f _ _)
      rcases c with c|c|⟨z,c⟩
      · exact use c (.inl .refl)
      · exact use c (.inr (.inl .refl))
      · exact use c (.inr (.inr ⟨z,.refl⟩))
    exact ⟨act _ _ _,act _ _ _⟩

theorem exampleTest {g : Closed}
    (h : Accept g 0 1 ident i) (e : Accept g 3 2 ident j) :
    i=j ∧ Form g i ∧ Infinite g :=
  diagonal (a:=1) (r:=0) (b:=2) (s:=3) ⟨by decide,by decide,by decide,
    by decide,by decide,by decide⟩ ((injTest _ _).mpr injId) ((injTest _ _).mpr injId) h e

theorem oneProbe (r a i : Nat) (l : Closed) :
    ∃ g : Closed, Unique g ∧ Accept g r a l i := by
  let c := it (test a l) i (Z r @@ test a l)
  exact ⟨const (const c),singleton _,(Beta.app (constApply (const c) (Z r)) .refl).trans
    (constApply c (test a l))⟩

#print axioms exactTest
#print axioms exampleTest
#print axioms oneProbe
/-- A single closed operation, independent of all the tests and exponents. -/
def embed : Closed :=
  lam (lam (ren (Option.map some) (call f) @@ ren (Option.map some) (call f) @@ var (some none)))

theorem compute (n : Closed) : Beta (embed @@ n) (X n) := by
  refine Beta.trans Beta.root ?_
  have e : sub (up (plug n)) (ren (Option.map some) (call f)) = call f := by
    rfl
  simp only [sub,e,plug,up]
  exact .refl

theorem singleMap : InJ embed ∧
    ∀ (g : Closed) (n : Nat), Form g n → ∀ t : Closed, Fixed g (embed @@ t) := by
  constructor
  · intro x y h
    exact distinctX _ _ ((compute _).symm.trans (h.trans (compute _)))
  · intro g n e t
    exact (Beta.app .refl (compute t)).trans ((allFixed e _).trans (compute _).symm)
#print axioms singleMap

end TwoTests

```
