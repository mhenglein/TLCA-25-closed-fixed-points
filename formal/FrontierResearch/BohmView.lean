import FrontierResearch.Factor

/-! A finite observation can stop anywhere, can enter a lambda, and
    can inspect arguments once their head variable is visible. -/
namespace FrontierResearch.BohmView
open T
variable {A B C : Type} {m n p q : T A} {x y : A}

inductive Head (x : A) : T A → Prop where
  | var : Head x (var x)
  | app {t u : T A} : Head x t → Head x (app t u)

theorem Head.rename (h : Head x m) (f : A → B) : Head (f x) (ren f m) := by
  induction h with
  | var => exact .var
  | app _ ih => exact .app ih

theorem Head.subst (h : Head x m) (s : A → T B) {z : B} (e : s x = T.var z) :
    Head z (sub s m) := by
  induction h with
  | var => rw [sub,e]; exact .var
  | app _ ih => exact .app ih

theorem Head.par (h : Head x m) (r : Par m n) : Head x n := by
  induction h generalizing n with
  | var => cases r; exact .var
  | app a ih =>
    cases r with
    | app l _ => exact .app (ih l)
    | root => cases a

/-- Projection through an instantiation of x. An x-headed spine may have
    become anything, even an abstraction that consumes more arguments. -/
inductive Mask : {A : Type} → A → T A → T A → Prop where
  | hide {A : Type} {x : A} {m n : T A} : Head x m → Mask x m n
  | var {A : Type} {x y : A} : Mask x (var y) (var y)
  | app {A : Type} {x : A} {l r a b : T A} :
      Mask x l a → Mask x r b → Mask x (app l r) (app a b)
  | lam {A : Type} {x : A} {l r : T (Option A)} :
      Mask (some x) l r → Mask x (lam l) (lam r)

theorem Mask.rename (h : Mask x m n) (f : A → B) : Mask (f x) (ren f m) (ren f n) := by
  induction h generalizing B with
  | hide a => exact .hide (a.rename f)
  | var => exact .var
  | app _ _ l r => exact .app (l f) (r f)
  | lam _ ih => exact .lam (ih (Option.map f))

theorem Mask.subst (h : Mask x m n) {s t : A → T B} {z : B} (e : s x = T.var z)
    (g : ∀ i, Mask z (s i) (t i)) : Mask z (sub s m) (sub t n) := by
  induction h generalizing B with
  | hide a => exact .hide (a.subst s e)
  | var => exact g _
  | app _ _ l r => exact .app (l e g) (r e g)
  | @lam A x _ _ _ ih =>
    apply Mask.lam
    apply ih
    · rw [up,e]; rfl
    · intro i
      cases i with
      | none => exact .var
      | some j => exact (g j).rename some

theorem Mask.id (x : A) (m : T A) : Mask x m m := by
  induction m with
  | var => exact .var
  | app _ _ l r => exact .app (l x) (r x)
  | lam _ ih => exact .lam (ih (some x))

theorem Mask.inst [DecidableEq A] (x : A) (s : A → T A) (m : T A) (e : ∀ i, i ≠ x → s i = T.var i) :
    Mask x m (sub s m) := by
  have a := (Mask.id x m).subst (s := T.var) (t := s) (z := x) rfl (by
    intro i
    by_cases f : i = x
    · subst i; exact .hide .var
    · rw [e i f]; exact .var)
  rw [subId] at a
  exact a

theorem Mask.pull (h : Mask x m n) (r : Par n p) :
    ∃ q, Par m q ∧ Mask x q p := by
  induction r with
  | var => exact ⟨_, .refl _, h⟩
  | lam _ ih =>
    cases h with
    | hide a => exact ⟨_, .refl _, .hide a⟩
    | lam b =>
      obtain ⟨_,u,v⟩ := ih b
      exact ⟨_, .lam u, .lam v⟩
  | app _ _ l r =>
    cases h with
    | hide a => exact ⟨_, .refl _, .hide a⟩
    | app a b =>
      obtain ⟨_,u,v⟩ := l a
      obtain ⟨_,w,z⟩ := r b
      exact ⟨_, .app u w, .app v z⟩
  | root _ _ l r =>
    cases h with
    | hide a => exact ⟨_, .refl _, .hide a⟩
    | app a b =>
      cases a with
      | hide h => exact ⟨_, .refl _, .hide (.app h)⟩
      | lam a =>
        obtain ⟨_,u,v⟩ := l a
        obtain ⟨_,w,z⟩ := r b
        refine ⟨_, .root u w, v.subst rfl ?_⟩
        intro i
        cases i with
        | none => exact z
        | some => exact .var

theorem Mask.pullRed (h : Mask x m n) (r : Red n p) :
    ∃ q, Red m q ∧ Mask x q p := by
  induction r generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.pull a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_, .step u w, z⟩

/-- A view is finite. It may have holes, including under binders.
    We inspect only applications with a visible variable at the head. -/
inductive View : Type → Type 1 where
  | hole {A : Type} : View A
  | sym {A : Type} : A → View A
  | ap {A : Type} : View A → View A → View A
  | abs {A : Type} : View (Option A) → View A

inductive Exposed : View A → Prop where
  | sym (x : A) : Exposed (.sym x)
  | ap {v w : View A} : Exposed v → Exposed (.ap v w)

/-- With no exception, read a view directly from a term. An optional
    exception lets an open head stand for any observation. -/
inductive See : {A B : Type} → Option A → (B → A) → T A → View B → Prop where
  | skip {A B : Type} {c : Option A} {f : B → A} {m : T A} : See c f m .hole
  | sym {A B : Type} {c : Option A} {f : B → A} {x : B} : See c f (var (f x)) (.sym x)
  | ap {A B : Type} {c : Option A} {f : B → A} {m n : T A} {v w : View B} :
      Exposed v → See c f m v → See c f n w → See c f (app m n) (.ap v w)
  | abs {A B : Type} {c : Option A} {f : B → A} {b : T (Option A)} {v : View (Option B)} :
      See (c.map some) (Option.map f) b v → See c f (lam b) (.abs v)
  | except {A B : Type} {x : A} {f : B → A} {m : T A} {v : View B} :
      Head x m → See (some x) f m v

variable {c : Option A} {f : B → A} {v : View B}

theorem See.headed (h : See c f m v) (e : Exposed v) : ∃ x, Head x m := by
  induction h with
  | skip | abs => cases e
  | sym => exact ⟨_,.var⟩
  | ap a _ _ ih _ =>
    obtain ⟨_,w⟩ := ih a
    exact ⟨_,.app w⟩
  | except a => exact ⟨_,a⟩

theorem See.par (h : See c f m v) (r : Par m n) : See c f n v := by
  induction h with
  | skip => exact .skip
  | sym => cases r; exact .sym
  | abs _ ih => cases r with | lam u => exact .abs (ih u)
  | except a => exact .except (a.par r)
  | ap a l _ ih jh =>
    cases r with
    | app u w => exact .ap a (ih u) (jh w)
    | root =>
      obtain ⟨_,d⟩ := l.headed a
      cases d

theorem See.red (h : See c f m v) (r : Red m n) : See c f n v := by
  induction r with
  | refl => exact h
  | step a _ ih => exact ih (h.par a)

theorem Mask.project (d : Mask x m n) (h : See none f n v) : See (some x) f m v := by
  induction d generalizing B with
  | hide a => exact .except a
  | var => cases h with
    | skip => exact .skip
    | sym => exact .sym
  | app _ _ l r =>
    cases h with
    | skip => exact .skip
    | ap e a b => exact .ap e (l a) (r b)
  | lam _ ih =>
    cases h with
    | skip => exact .skip
    | abs a => exact .abs (ih a)

theorem See.onlyHole (h : See (some x) f m v) (d : Head y m)
    (ne : y ≠ x) (fresh : ∀ j, f j ≠ y) : v = .hole := by
  induction d generalizing v with
  | var =>
    cases h with
    | skip => rfl
    | sym => exact (fresh _ rfl).elim
    | except e => cases e; exact (ne rfl).elim
  | app a ih =>
    cases h with
    | skip => rfl
    | ap e l _ => cases ih l; cases e
    | except e =>
      cases e with
      | app b =>
        have eq : ∀ {q : T _}, Head y q → Head x q → y = x := by
          intro q hy hx
          induction hy with
          | var => cases hx; rfl
          | app _ k => cases hx with | app u => exact k u
        exact (ne (eq a b)).elim

theorem avoidSome {x : A} (e : ∀ j, f j ≠ x) :
    ∀ j, Option.map f j ≠ some x := by
  intro j
  cases j with
  | none => simp
  | some a => exact fun h => e a (Option.some.inj h)

theorem See.combine (h : See (some x) f m v) (k : See (some y) f m v)
    (ne : x ≠ y) (fx : ∀ j, f j ≠ x) (fy : ∀ j, f j ≠ y) : See none f m v := by
  induction v generalizing A with
  | hole => exact .skip
  | sym =>
    cases h with
    | sym => exact .sym
    | except d => cases k.onlyHole d ne fx
  | abs _ ih =>
    cases h with
    | except d => cases k.onlyHole d ne fx
    | abs a =>
      cases k with
      | except d => cases d
      | abs b =>
        exact .abs (ih a b (fun e => ne (Option.some.inj e)) (avoidSome fx) (avoidSome fy))
  | ap _ _ ih jh =>
    cases h with
    | except d => cases k.onlyHole d ne fx
    | ap e a b =>
      cases k with
      | except d => cases (See.ap e a b).onlyHole d (Ne.symm ne) fy
      | ap _ u w => exact .ap e (ih a u ne fx fy) (jh b w ne fx fy)

/-- We may also observe a view after any finite reduction. -/
def Observes (f : B → A) (m : T A) (v : View B) : Prop :=
  ∃ p, Red m p ∧ See none f p v

theorem Observes.beta (h : Observes f m v) (e : Beta m n) : Observes f n v := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  obtain ⟨_,w,z⟩ := r.confluent a
  exact ⟨_, b.trans z, s.red w⟩

theorem See.instantiate {s : A → T C} {g : B → C}
    (h : See none f m v) (e : ∀ i, s (f i) = var (g i)) : See none g (sub s m) v := by
  induction v generalizing A C with
  | hole => exact .skip
  | sym =>
    cases h
    rw [sub,e]; exact .sym
  | ap _ _ ih jh =>
    cases h with | ap a l r => exact .ap a (ih l e) (jh r e)
  | abs _ ih =>
    cases h with
    | abs b =>
      apply See.abs
      apply ih b
      intro j
      cases j with
      | none => rfl
      | some u => change ren some (s (f u)) = _; rw [e]; rfl

theorem Observes.instantiate {s : A → T C} {g : B → C}
    (h : Observes f m v) (e : ∀ i, s (f i) = var (g i)) : Observes g (sub s m) v := by
  obtain ⟨_,r,k⟩ := h
  exact ⟨_,r.map (fun a => a.subst (fun _ => .refl _)), k.instantiate e⟩

/-- If changing either of two distinct free variables suffices to see a
    given view, then the term itself already shows it. -/
theorem twoAxes (hx : Mask x m p) (hy : Mask y m q)
    (a : Observes f p v) (b : Observes f q v)
    (ne : x ≠ y) (fx : ∀ j, f j ≠ x) (fy : ∀ j, f j ≠ y) : Observes f m v := by
  obtain ⟨_,r,u⟩ := a
  obtain ⟨_,s,w⟩ := b
  obtain ⟨_,r',u'⟩ := hx.pullRed r
  obtain ⟨_,s',w'⟩ := hy.pullRed s
  obtain ⟨_,l,k⟩ := r'.confluent s'
  exact ⟨_,r'.trans l, ((u'.project u).red l).combine ((w'.project w).red k) ne fx fy⟩

def Reads (m : T A) (v : View A) : Prop := Observes id m v

def SameViews (m n : T A) : Prop := ∀ v, Reads m v ↔ Reads n v

/-! ## A complete normal form is a finite observation. -/
def full {A : Type} : T A → View A
  | var x => .sym x
  | app l r => .ap (full l) (full r)
  | lam b => .abs (full b)

theorem fullHead (h : Factor.normal m = true) (e : Factor.absHead m = false) :
    Exposed (full m) := by
  induction m with
  | var => exact .sym _
  | lam => contradiction
  | app _ _ ih _ =>
    obtain ⟨eq,hn⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    exact .ap (ih hn (by simpa using eq))

theorem fullSee (h : Factor.normal m = true) : See none id m (full m) := by
  induction m with
  | var => exact .sym
  | @lam A _ ih =>
    apply See.abs
    have e : Option.map (@id A) = id := by funext i; cases i <;> rfl
    rw [e]; exact ih h
  | app _ _ ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨eq,hn⟩ := Bool.and_eq_true_iff.mp l
    exact .ap (fullHead hn (by simpa using eq)) (ih hn) (jh r)

theorem seeFull (h : See none id m (full n)) : m = n := by
  induction n with
  | var => cases h; rfl
  | app _ _ ih jh =>
    cases h with | ap _ a b => rw [ih a, jh b]
  | @lam A _ ih =>
    cases h with
    | abs b =>
      have e : Option.map (@id A) = id := by funext i; cases i <;> rfl
      rw [e] at b
      rw [ih b]

theorem normalDetermines (e : SameViews m n) (h : Factor.normal n = true) : Beta m n := by
  obtain ⟨_,r,s⟩ := (e (full n)).mpr ⟨_,.refl,fullSee h⟩
  rw [seeFull s] at r
  exact r.sound

end FrontierResearch.BohmView
