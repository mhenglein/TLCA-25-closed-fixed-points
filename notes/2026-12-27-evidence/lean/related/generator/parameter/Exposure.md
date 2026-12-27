# Exposure.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

/-! Private continuation after Cycles, Cuts and Address.
    If A(p)=B(p), how many beta classes C(B(z)) can there be
    as C ranges over closed programs with C(A(z)) = z openly?
    Test the whole set, with p any zero, or a one-binder
    nonerasing term whose first supply is a zero, including a list. -/
namespace FrontierResearch.Exposure
open T WeakHead Recurrence Cuts Bohm
open Address (cr)
open Stages (w)
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {P : Closed}
variable {m n o v w₁ u i t X : T A} {c : Env A} {x y : A}
variable {r : A → Nat}

def Awake (P : Closed) := Live (closedIn P : T Unit)

theorem subRed (h : Red m n) (σ : A → T B) : Red (sub σ m) (sub σ n) :=
  h.map (fun d => d.subst (fun _ => .refl _))

theorem wake (h : Live (closedIn P : T A)) : Awake P := by
  obtain ⟨_,u⟩ := h
  have g := subRed u (fun _ => var ())
  rw [closedSub,sub] at g
  exact ⟨_,g⟩

theorem awake (h : Awake P) : Live (closedIn P : T A) := by
  obtain ⟨_,u⟩ := h
  have g := subRed u (fun _ => Cycles.I (A := A))
  rw [closedSub,sub] at g
  exact ⟨_,g⟩

structure Holds (P : Closed) : Prop where
  stop : ∀ {A : Type} (V : T A), Zero (closedIn P ·ₗ V)
  keep : ∀ {A : Type} {V Z : T A} {r : A → Nat}, Red (closedIn P ·ₗ V) Z →
    mass r Z = 0 → ∃ z, Red V z ∧ nodes z < nodes Z ∧ mass r z = 0

theorem zeroHolds (h : ¬Awake P) : Holds P := by
  have z {B : Type} : Zero (closedIn P : T B) := fun g => h (wake g)
  constructor
  · intro _ _; exact Address.zeroApp z
  · intro _ _ _ _ d u
    obtain ⟨_,_,rfl,_,l⟩ := expose z d
    rw [mass] at u
    exact ⟨_,l,by rw [nodes]; omega,by omega⟩

theorem atEnd {Z t : T A} (d : Ends c i none t) (u : Red t Z)
    (e : mass r Z = 0) : ∃ v, Red (G c) v ∧ nodes v < nodes Z ∧ mass r v = 0 := by
  cases suffix d u with
  | bare h => cases h
  | program _ _ l _ =>
    rw [mass] at e
    exact ⟨_,l,by rw [nodes]; omega,by omega⟩
  | cons _ g l =>
    rw [mass] at e
    obtain ⟨_,b,p,q⟩ := atEnd g l (Nat.eq_zero_of_add_eq_zero_left e)
    exact ⟨_,b,by rw [nodes]; omega,q⟩
termination_by nodes Z
decreasing_by subst_vars; rw [nodes]; omega

theorem holdHead {A : Type} {c : Env A} {Z : T A} {r : A → Nat}
    (u : Red (G c) Z) (e : mass r Z = 0) :
    ∃ v, Red c.a v ∧ nodes v < nodes Z ∧ mass r v = 0 := by
  rcases cutHead u with ⟨_,_,rfl,g⟩ | ⟨_,rfl,g⟩
  · rw [mass] at e; exact ⟨_,g,by rw [nodes]; omega,by omega⟩
  obtain ⟨_,_,rfl,_,l⟩ := expose (noStage _ _ _ _) g
  rw [mass,mass] at e
  obtain ⟨_,b,o,k⟩ := atEnd (.start rfl) l (Nat.eq_zero_of_add_eq_zero_left e)
  obtain ⟨_,p,q,z⟩ := holdHead b k
  change Red (ren some c.a) _ at p
  obtain ⟨_,h,rfl⟩ := Recurrence.unrename _ p
  change mass (push r) (w _) = 0 at z
  rw [weightW] at z
  rw [nodesRen] at q
  exact ⟨_,h,by rw [nodes,nodes]; omega,z⟩
termination_by nodes Z
decreasing_by subst_vars; simp only [nodes]; omega

theorem holdStage {Z : T A} (u : Red (item c i X) Z) (e : mass r Z = 0) :
    ∃ v, Red c.a v ∧ nodes v < nodes Z ∧ mass r v = 0 := by
  obtain ⟨_,b⟩ := Directed.Budget.count u
  obtain ⟨_,_,_,_,a,rfl,_,l⟩ := stageCases b
  rw [mass] at e
  obtain ⟨_,p,q,z⟩ := atEnd (moved (.start rfl) a) (Directed.Budget.erase l)
    (Nat.eq_zero_of_add_eq_zero_left e)
  obtain ⟨_,w,g,v⟩ := holdHead p z
  exact ⟨_,w,by rw [nodes]; omega,v⟩

def Literal (P : Closed) : Prop :=
  ∀ {A : Type} (v : T A), ∃ (b : T (Option A)) (c : Env A) (i X : T A),
    closedIn P = lam b ∧ sub (plug v) b = item c i X ∧ c.a = v

theorem literalHolds (h : Literal P) : Holds P := by
  constructor
  · intro _ v
    obtain ⟨_,_,_,_,e,f,_⟩ := h v
    rw [e]
    exact zeroBeta (noStage _ _ _ _) (Stages.fire f).par.sound.symm
  · intro _ v _ _ d u
    obtain ⟨_,_,_,_,e,f,g⟩ := h v
    rw [e] at d
    obtain ⟨_,p,l⟩ := factor d
    cases p with
    | refl =>
      cases l with
      | app _ a =>
        rw [mass] at u
        exact ⟨_,a,by rw [nodes]; omega,by omega⟩
    | step t b =>
      rw [t.det (Stages.fire f)] at b
      rw [← g]
      exact holdStage (b.red.trans l.red) u

#print axioms zeroHolds
#print axioms literalHolds


inductive Ink (P : Closed) : {A : Type} → A → T A → T A → Prop where
  | port {A : Type} {x : A} {m : T A} :
      Red (closedIn P) m → Ink P x (var x) m
  | supply {A : Type} {x : A} {a b v : T A} :
      Awake P → Ink P x a b → Red (closedIn P ·ₗ b) v → Ink P x (var x ·ₗ a) v
  | name {A : Type} {x y : A} :
      y ≠ x → Ink P x (var y) (var y)
  | app {A : Type} {x : A} {m n o v : T A} :
      Ink P x m n → Ink P x o v → Ink P x (m ·ₗ o) (n ·ₗ v)
  | lam {A : Type} {x : A} {m n : T (Option A)} :
      Ink P (some x) m n → Ink P x (lam m) (lam n)

theorem Ink.rename (h : Ink P x m n) (f : A → B) (k : ∀ a, a ≠ x → f a ≠ f x) :
    Ink P (f x) (ren f m) (ren f n) := by
  induction h generalizing B with
  | port b =>
    apply Ink.port
    simpa only [cr] using (b.map (fun d => d.rename f))
  | supply a b c ih =>
    refine .supply a (ih f k) ?_
    simpa only [ren,cr] using (c.map (fun d => d.rename f))
  | name a => exact .name (k _ a)
  | app _ _ ih jh => exact .app (ih f k) (jh f k)
  | lam _ ih =>
    apply Ink.lam
    apply ih (Option.map f)
    intro a t e
    cases a with
    | none => cases e
    | some a => exact k a (fun b => t (congrArg some b)) (Option.some.inj e)

theorem Ink.change (h : Ink P x m n) {σ τ : A → T B} {z : B}
    (l : σ x = var z)
    (u : ∀ a, a ≠ x → Ink P z (σ a) (τ a)) :
    Ink P z (sub σ m) (sub τ n) := by
  induction h generalizing B with
  | port b =>
    rw [sub,l]
    apply Ink.port
    simpa only [closedSub] using subRed b τ
  | supply a b c ih =>
    rw [sub,sub,l]
    refine .supply a (ih l u) ?_
    simpa only [sub,closedSub] using subRed c τ
  | name a => exact u _ a
  | app _ _ ih jh => exact .app (ih l u) (jh l u)
  | lam _ ih =>
    apply Ink.lam
    apply ih
    · exact congrArg (ren some) l
    · intro a t
      cases a with
      | none => exact .name (by simp)
      | some a =>
        exact (u a (fun b => t (congrArg some b))).rename some
          (fun _ q e => q (Option.some.inj e))

theorem Ink.subPlug {a b : T (Option A)} (h : Ink P (some x) a b)
    (g : Ink P x m n) : Ink P x (sub (plug m) a) (sub (plug n) b) := by
  apply h.change (σ:=plug m) (τ:=plug n) (z:=x) rfl
  intro i f
  cases i with
  | none => exact g
  | some => exact .name (fun k => f (congrArg some k))

theorem Ink.pullStep (s : Holds P) (h : Ink P x m n) (e : Par n v) :
    ∃ a, Par m a ∧ Ink P x a v := by
  induction e with
  | var =>
    exact ⟨_,.refl _,h⟩
  | lam g ih =>
    cases h with
    | port v => exact ⟨_,.refl _,.port (v.trans (.step (.lam g) .refl))⟩
    | supply _ _ w => exact (s.stop _ ⟨_,w⟩).elim
    | lam a =>
      obtain ⟨_,l,t⟩ := ih a
      exact ⟨_,.lam l,.lam t⟩
  | app u v ih jh =>
    cases h with
    | port w => exact ⟨_,.refl _,.port (w.trans (.step (.app u v) .refl))⟩
    | supply d y w => exact ⟨_,.refl _,.supply d y (w.trans (.step (.app u v) .refl))⟩
    | app a b =>
      obtain ⟨_,l,t⟩ := ih a
      obtain ⟨_,r,f⟩ := jh b
      exact ⟨_,.app l r,.app t f⟩
  | root u v ih jh =>
    cases h with
    | port w => exact ⟨_,.refl _,.port (w.trans (.step (.root u v) .refl))⟩
    | supply d y w => exact ⟨_,.refl _,.supply d y (w.trans (.step (.root u v) .refl))⟩
    | app a b =>
      cases a with
      | port w =>
        exact ⟨_,.refl _,.supply (wake ⟨_,w⟩) b ((Red.app w .refl).trans
          (.step (.root u v) .refl))⟩
      | supply _ _ w => exact (s.stop _ ⟨_,w⟩).elim
      | lam a =>
        obtain ⟨_,l,t⟩ := ih a
        obtain ⟨_,r,f⟩ := jh b
        exact ⟨_,.root l r,t.subPlug f⟩

theorem Ink.pull (s : Holds P) (h : Ink P x m n) (e : Red n v) :
    ∃ a, Red m a ∧ Ink P x a v := by
  induction e generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,j,k⟩ := h.pullStep s a
    obtain ⟨_,w,f⟩ := ih k
    exact ⟨_,.step j w,f⟩

theorem Ink.started {σ : A → T A} (m : T A)
    (l : σ x = closedIn P) (u : ∀ a, a ≠ x → σ a = var a) : Ink P x m (sub σ m) := by
  induction m with
  | var y =>
    rw [sub]
    by_cases h : y = x
    · rw [h,l]; exact .port .refl
    · rw [u y h]; exact .name h
  | app _ _ ih jh => exact .app (ih l u) (jh l u)
  | lam _ ih =>
    apply Ink.lam
    apply ih
    · exact (congrArg (ren some) l).trans (cr P some)
    · intro i e
      cases i with
      | none => rfl
      | some i =>
        exact congrArg (ren some) (u i (fun q => e (congrArg some q)))

theorem Ink.read {σ : A → T B} (h : Ink P x m n) (e : σ x = closedIn P) :
    Beta (sub σ m) (sub σ n) := by
  induction h generalizing B with
  | port l =>
    rw [sub,e]
    simpa only [closedSub] using (subRed l σ).sound
  | supply _ _ u ih =>
    rw [sub,sub,e]
    refine (Beta.app .refl (ih e)).trans ?_
    simpa only [sub,closedSub] using (subRed u σ).sound
  | name => exact .refl
  | app _ _ ih jh => exact .app (ih e) (jh e)
  | lam _ ih =>
    exact .lam (ih ((congrArg (ren some) e).trans (cr _ _)))


theorem massClosed (z : Closed) (r : A → Nat) : mass r (closedIn z) = 0 := by
  have h : sub (fun _ : Unit => Cycles.I (A:=A)) (closedIn z) = closedIn z := closedSub _ _
  rw [← h,subMass]
  exact zeroMass _

theorem Ink.indep {A B : Type} {x : A} {m n : T A} {r : A → Nat}
    (s : Holds P) (h : Ink P x m n) (k : mass r n = 0)
    {σ τ : A → T B} (e : σ x = τ x) (w : ∀ a, r a = 0 → σ a = τ a) :
    Beta (sub σ m) (sub τ m) := by
  cases h with
  | port => rw [sub,sub,e]; exact .refl
  | supply _ u g =>
    obtain ⟨_,l,t,b⟩ := s.keep g k
    obtain ⟨_,d,i⟩ := u.pull s l
    have q := (subRed d σ).sound.trans ((Ink.indep s i b e w).trans (subRed d τ).sound.symm)
    rw [sub,sub,sub,sub,e]
    exact .app .refl q
  | name =>
    rw [sub,sub,w _ k]; exact .refl
  | app a b =>
    rw [mass] at k
    exact .app (Ink.indep s a (Nat.eq_zero_of_add_eq_zero_right k) e w)
      (Ink.indep s b (Nat.eq_zero_of_add_eq_zero_left k) e w)
  | lam a =>
    apply Beta.lam
    apply Ink.indep s a (r:=push r) k (congrArg (ren some) e)
    intro i d
    cases i with
    | none => rfl
    | some i => exact congrArg (ren some) (w i d)
termination_by nodes n
decreasing_by all_goals subst_vars; try simp only [nodes]
              all_goals omega

def At (x : A) (a : T Unit) := sub (fun _ => var x) a
theorem Ink.seal (s : Holds P) (h : Ink P x m n) (l : Red (closedIn P) n) :
    ∃ a : T Unit, Beta m (At x a) := by
  refine ⟨sub (fun _ => var ()) m,?_⟩
  have g : mass (fun _ => 1) n = 0 := redMass l (massClosed _ _)
  have f := h.indep s g (σ:=var) (τ:=fun _ => var x) rfl (fun _ v => by cases v)
  rw [subId] at f
  rw [At,subSub]
  exact f

#print axioms Ink.indep
#print axioms Ink.seal


def Key (P : Closed) (x : A) (m : T A) :=
  ∀ σ : A → T Unit, σ x = closedIn P → Beta (sub σ m) (closedIn P)

def Wall (P : Closed) (x : A) (m : T A) :=
  Awake P ∧ ∀ σ : A → T Unit, σ x = closedIn P → Zero (sub σ m)

theorem Ink.key (h : Ink P x m n) (l : Red (closedIn P) n) : Key P x m := by
  intro σ e
  have g := subRed l σ
  rw [closedSub] at g
  exact (h.read e).trans g.sound.symm

theorem Ink.wall (s : Holds P) (h : Ink P x m n) (u : Awake P)
    (l : Red (closedIn P ·ₗ v) n) : Wall P x m := by
  refine ⟨u,?_⟩
  intro σ e
  have g := subRed l σ
  rw [sub,closedSub] at g
  exact zeroBeta (s.stop _) (g.sound.trans (h.read e).symm)

theorem Key.app (s : Holds P) (h : Key P x m) (l : Live m) :
    Wall P x (m ·ₗ n) := by
  constructor
  · obtain ⟨_,u⟩ := l
    have g := subRed u (fun _ => (closedIn P : T Unit))
    exact liveBeta ⟨_,g⟩ (h _ rfl)
  · intro σ e
    exact zeroBeta (s.stop _) (.app (h σ e).symm .refl)

theorem Wall.noLam {b : T (Option A)} (h : Wall P x (lam b)) : False :=
  h.2 (fun _ => closedIn P) rfl ⟨_,.refl⟩
theorem Wall.noPort (h : Wall P x (var x)) : False :=
  h.2 (fun _ => closedIn P) rfl h.1

theorem Wall.fwd (h : Wall P x m) (l : Par m n) : Wall P x n :=
  ⟨h.1,fun σ e => zeroBeta (h.2 σ e) (l.subst (fun a => Par.refl (σ a))).sound⟩
theorem Key.fwd (h : Key P x m) (l : Par m n) : Key P x n :=
  fun σ e => (l.subst (fun a => Par.refl (σ a))).sound.symm.trans (h σ e)

variable {D E : List (T Unit)}

inductive Band (P : Closed) (D : List (T Unit)) : {A : Type} → A → T A → T A → Prop where
  | tag {A : Type} {x : A} {m n : T A} {a : T Unit} :
      Key P x m → a ∈ D → Beta n (At x a) → Band P D x m n
  | block {A : Type} {x : A} {m n : T A} : Wall P x m → Band P D x m n
  | name {A : Type} {x y : A} :
      y ≠ x → Band P D x (var y) (var y)
  | app {A : Type} {x : A} {m n o v : T A} :
      Band P D x m n → Band P D x o v → Band P D x (m ·ₗ o) (n ·ₗ v)
  | lam {A : Type} {x : A} {m n : T (Option A)} :
      Band P D (some x) m n → Band P D x (lam m) (lam n)

theorem Band.more (h : Band P D x m n) (k : ∀ a ∈ D, a ∈ E) : Band P E x m n := by
  induction h with
  | tag b u f => exact .tag b (k _ u) f
  | block b => exact .block b
  | name b => exact .name b
  | app _ _ ih jh => exact .app ih jh
  | lam _ ih => exact .lam ih

theorem unionBand (f : ∃ D, Band P D x m n) (g : ∃ E, Band P E x o v) :
    ∃ B, Band P B x (m ·ₗ o) (n ·ₗ v) := by
  obtain ⟨D,l⟩ := f
  obtain ⟨E,k⟩ := g
  exact ⟨D ++ E,.app (l.more (fun _ u => List.mem_append.mpr (.inl u)))
    (k.more (fun _ u => List.mem_append.mpr (.inr u)))⟩

theorem byPort (h : Ink P x m n) (l : Red (closedIn P) n) :
    ∃ D, Band P D x m (var x) :=
  ⟨[var ()],.tag (h.key l) List.mem_cons_self .refl⟩

theorem pair (s : Holds P) (h : Ink P x m n) (g : Ink P x o n) :
    ∃ D, Band P D x m o := by
  induction h with
  | port l =>
    obtain ⟨u,b⟩ := g.seal s l
    exact ⟨[u],.tag (fun _ q => by rw [sub,q]; exact .refl) List.mem_cons_self b⟩
  | supply a u b =>
    exact ⟨[],.block ((Ink.supply a u b).wall s a b)⟩
  | name b =>
    cases g with
    | port l => exact byPort (.name b) l
    | supply a _ l => exact ⟨[],.block ((Ink.name b).wall s a l)⟩
    | name => exact ⟨[],.name b⟩
  | app a b ih jh =>
    cases g with
    | port l => exact byPort (.app a b) l
    | supply u _ l => exact ⟨[],.block ((Ink.app a b).wall s u l)⟩
    | app t q => exact unionBand (ih t) (jh q)
  | lam a ih =>
    cases g with
    | port l => exact byPort (.lam a) l
    | supply u _ l => exact ⟨[],.block ((Ink.lam a).wall s u l)⟩
    | lam v =>
      obtain ⟨_,k⟩ := ih v
      exact ⟨_,.lam k⟩


theorem Key.inst (h : Key P x m) {σ : A → T B} {y : B} (b : σ x = var y) :
    Key P y (sub σ m) := by
  intro τ e
  rw [subSub]
  apply h
  simp only [b,sub,e]

theorem Wall.inst (h : Wall P x m) {σ : A → T B} {y : B} (b : σ x = var y) :
    Wall P y (sub σ m) := by
  refine ⟨h.1,?_⟩
  intro τ e
  rw [subSub]
  apply h.2
  simp only [b,sub,e]

theorem betaAt {a : T Unit} {σ : A → T B} {y : B} (h : Beta n (At x a))
    (b : σ x = var y) : Beta (sub σ n) (At y a) := by
  have g := Cycles.subBeta σ h
  simp only [At,subSub,sub,b] at g
  exact g

theorem Band.rename (h : Band P D x m n) (r : A → B) (k : ∀ a, a ≠ x → r a ≠ r x) :
    Band P D (r x) (ren r m) (ren r n) := by
  induction h generalizing B with
  | tag b u f =>
    rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
    exact .tag (b.inst rfl) u (betaAt f rfl)
  | block b =>
    rw [BohmSeed.renAsSub]
    exact .block (b.inst rfl)
  | name a => exact .name (k _ a)
  | app _ _ ih jh => exact .app (ih r k) (jh r k)
  | lam _ ih =>
    apply Band.lam
    apply ih (Option.map r)
    intro a t e
    cases a with
    | none => cases e
    | some a => exact k a (fun b => t (congrArg some b)) (Option.some.inj e)

theorem Band.change (h : Band P D x m n) {σ τ : A → T B} {z : B}
    (l : σ x = var z) (r : τ x = var z)
    (u : ∀ a, a ≠ x → Band P D z (σ a) (τ a)) :
    Band P D z (sub σ m) (sub τ n) := by
  induction h generalizing B with
  | tag b v g => exact .tag (b.inst l) v (betaAt g r)
  | block b => exact .block (b.inst l)
  | name a => exact u _ a
  | app _ _ ih jh => exact .app (ih l r u) (jh l r u)
  | lam _ ih =>
    apply Band.lam
    apply ih
    · exact congrArg (ren some) l
    · exact congrArg (ren some) r
    · intro a t
      cases a with
      | none => exact .name (by simp)
      | some a =>
        exact (u a (fun b => t (congrArg some b))).rename some
          (fun _ q e => q (Option.some.inj e))

theorem Band.subPlug {a b : T (Option A)} (h : Band P D (some x) a b)
    (g : Band P D x m n) : Band P D x (sub (plug m) a) (sub (plug n) b) := by
  apply h.change (σ:=plug m) (τ:=plug n) (z:=x) rfl rfl
  intro i f
  cases i with
  | none => exact g
  | some => exact .name (fun k => f (congrArg some k))


theorem Band.steps (s : Holds P) (h : Band P D x m n) (e : Par m v) :
    ∃ a, Par n a ∧ Band P D x v a := by
  induction e with
  | var => exact ⟨_,.refl _,h⟩
  | lam g ih =>
    cases h with
    | tag b u f => exact ⟨_,.refl _,.tag (b.fwd (.lam g)) u f⟩
    | block b => exact b.noLam.elim
    | lam a =>
      obtain ⟨_,l,t⟩ := ih a
      exact ⟨_,.lam l,.lam t⟩
  | app a b ih jh =>
    cases h with
    | tag g u f => exact ⟨_,.refl _,.tag (g.fwd (.app a b)) u f⟩
    | block k => exact ⟨_,.refl _,.block (k.fwd (.app a b))⟩
    | app l r =>
      obtain ⟨_,y,t⟩ := ih l
      obtain ⟨_,e,q⟩ := jh r
      exact ⟨_,.app y e,.app t q⟩
  | root a b ih jh =>
    cases h with
    | tag g u f => exact ⟨_,.refl _,.tag (g.fwd (.root a b)) u f⟩
    | block k => exact ⟨_,.refl _,.block (k.fwd (.root a b))⟩
    | app l r =>
      cases l with
      | tag g u f => exact ⟨_,.refl _,.block ((g.app s ⟨_,.refl⟩).fwd (.root a b))⟩
      | block k => exact k.noLam.elim
      | lam u =>
        obtain ⟨_,y,t⟩ := ih u
        obtain ⟨_,e,q⟩ := jh r
        exact ⟨_,.root y e,t.subPlug q⟩

theorem Band.project (s : Holds P) (h : Band P D x m n) (e : Red m v) :
    ∃ a, Red n a ∧ Band P D x v a := by
  induction e generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,j,k⟩ := h.steps s a
    obtain ⟨_,w,f⟩ := ih k
    exact ⟨_,.step j w,f⟩

theorem Band.finish (s : Holds P) (h : Band P D x m n) (e : Beta m (var x)) :
    ∃ u ∈ D, Beta n (At x u) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  have g : Rigid (var x) := by intro _ f; cases f; rfl
  rw [g.eq r] at l
  obtain ⟨_,y,t⟩ := h.project s l
  cases t with
  | tag _ j g => exact ⟨_,j,y.sound.trans g⟩
  | block k => exact k.noPort.elim
  | name b => exact (b rfl).elim

theorem Band.constant (x : A) (v : Closed) : Band P D x (closedIn v) (closedIn v) := by
  suffices g : ∀ {A B : Type} (x : A) (u : T B) (f : B → A), (∀ a, f a ≠ x) →
      Band P D x (ren f u) (ren f u) from g _ v _ (fun b => nomatch b)
  intro A B x u
  induction u generalizing A with
  | var a => intro f s; exact .name (s a)
  | app _ _ ih jh => intro f s; exact .app (ih x f s) (jh x f s)
  | lam _ ih =>
    intro f s
    apply Band.lam
    apply ih
    intro i
    cases i with
    | none => exact by simp
    | some a => exact fun g => s a (Option.some.inj g)

abbrev One := T Unit
def pad (P : Closed) (M : One) := sub (fun _ => (closedIn P : One)) M
def run (C : Closed) (a : One) := closedIn C ·ₗ a
theorem finite (s : Holds P) {M N : One} (e : Beta (pad P M) (pad P N)) :
    ∃ D : List One, ∀ C : Closed, Beta (run C M) (var ()) →
      ∃ u ∈ D, Beta (run C N) u := by
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  have g (t : One) : Ink P () t (pad P t) :=
    Ink.started t rfl (fun u h => by cases u; exact (h rfl).elim)
  obtain ⟨_,u,f⟩ := (g M).pull s a
  obtain ⟨_,w,j⟩ := (g N).pull s b
  obtain ⟨D,l⟩ := pair s f j
  refine ⟨D,?_⟩
  intro C h
  obtain ⟨m,k,v⟩ := ((Band.constant () C).app l).finish s
    ((Beta.app .refl u.sound.symm).trans h)
  have aug : At () m = m := subId m
  rw [aug] at v
  exact ⟨_,k,(Beta.app .refl w.sound).trans v⟩

#print axioms Band.finish
#print axioms finite


```
