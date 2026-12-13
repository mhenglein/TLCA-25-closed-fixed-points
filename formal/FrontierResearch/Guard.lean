import FrontierResearch.Relevant
import FrontierResearch.Factor

/-! Infinitely many closed fixed classes if every unused binder in the
    body encloses the input. The distinguished variable is free. -/
namespace FrontierResearch.Guard
open T Relevant Factor
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {p x : A} {m n : T A} {s t : A → T B} {i j : Nat}

/-- An abstraction either uses its own variable or encloses p. -/
def Safe {A : Type} (p : A) : T A → Prop
  | var _ => True
  | app l r => Safe p l ∧ Safe p r
  | lam b => (Uses none b ∨ Uses (some p) b) ∧ Safe (some p) b

theorem Safe.rename (h : Safe p m) (f : A → B) : Safe (f p) (ren f m) := by
  induction m generalizing B with
  | var => trivial
  | app _ _ l r => exact ⟨l h.1 f,r h.2 f⟩
  | lam _ ih =>
    exact ⟨h.1.imp (fun w => w.rename (Option.map f)) (fun w => w.rename (Option.map f)),
      ih h.2 (Option.map f)⟩

theorem Safe.subst {q : B} (h : Safe p m) (u : Uses q (s p))
    (k : ∀ a, Safe q (s a)) : Safe q (sub s m) := by
  induction m generalizing B with
  | var a => exact k a
  | app _ _ l r => exact ⟨l h.1 u k,r h.2 u k⟩
  | lam _ ih =>
    refine ⟨h.1.imp (fun w => w.subst (s := up s) rfl)
      (fun w => w.subst (s := up s) (u.rename some)), ih h.2 (s := up s) (u.rename some) ?_⟩
    rintro (_ | a)
    · trivial
    · exact (k a).rename some

/-- If any free variable disappears, p must still occur in the result. -/
theorem preserve (r : Par m n) (h : Safe p m) :
    Safe p n ∧ ∀ a, Uses a m → Uses a n ∨ Uses p n := by
  induction r with
  | var => exact ⟨h,fun _ u => .inl u⟩
  | app _ _ l r =>
    obtain ⟨u,a⟩ := l h.1
    obtain ⟨v,b⟩ := r h.2
    refine ⟨⟨u,v⟩,?_⟩
    rintro y (w | w)
    · exact (a y w).imp Or.inl Or.inl
    · exact (b y w).imp Or.inr Or.inr
  | lam _ ih =>
    obtain ⟨u,a⟩ := ih h.2
    refine ⟨⟨?_,u⟩,fun y => a (some y)⟩
    rcases h.1 with w | w
    · exact a none w
    · exact .inr ((a _ w).elim id id)
  | @root _ _ _ _ arg _ _ l r =>
    obtain ⟨u,a⟩ := l h.1.2
    obtain ⟨v,b⟩ := r h.2
    refine ⟨u.subst (s := plug arg) rfl ?_,?_⟩
    · rintro (_ | _)
      · exact v
      · trivial
    rintro y (w | w)
    · exact (a (some y) w).imp (fun d => d.subst (s := plug arg) rfl)
        (fun d => d.subst (s := plug arg) rfl)
    · rcases h.1.1 with k | k
      · rcases a none k with v' | z
        · exact (b y w).imp (fun d => v'.subst (s := plug arg) d)
            (fun d => v'.subst (s := plug arg) d)
        · exact .inr (z.subst (s := plug arg) rfl)
      · exact .inr (((a _ k).elim id id).subst (s := plug arg) rfl)

theorem retained (r : Red m n) (h : Safe p m) (w : Uses p m) :
    Safe p n ∧ Uses p n := by
  induction r with
  | refl => exact ⟨h,w⟩
  | step a _ ih =>
    obtain ⟨k,u⟩ := preserve a h
    exact ih k ((u _ w).elim id id)

theorem notNormal (v : s p = mark j) (w : Uses p m) : normal (sub s m) ≠ true := by
  induction m generalizing B with
  | var y =>
    cases (show p = y from w)
    rw [sub,v]
    simp [mark,omega,numeral,normal,absHead]
  | app _ _ l r =>
    intro h
    simp only [sub,normal,Bool.and_eq_true] at h
    exact w.elim (fun d => l v d h.1.2) (fun d => r v d h.2)
  | lam _ ih => exact ih (s := up s) (by rw [up,v,markRen]) w

theorem numeralNormal (i : Nat) : normal (numeral i : T A) = true := by
  change normal (spine (none : Option A) i) = true
  induction i with
  | zero => rfl
  | succ i ih => simp [spine,normal,absHead,ih]

/-- A vacuous binder with normal body cannot come from the open term. -/
theorem noVacuous (a : Filling j s) (v : s p = mark j) (h : Safe p m) :
    sub s m ≠ lam (numeral i) := by
  intro e
  obtain ⟨u,rfl⟩ := a.head e
  rcases h.1 with d | d
  · have w : Uses none (sub (up s) u) := d.subst (s := up s) rfl
    rw [lam.inj e] at w
    exact noOuter _ w
  · apply notNormal (s := up s) (j := j) (p := some p) _ d
    · rw [lam.inj e]; exact numeralNormal _
    · rw [up,v,markRen]

theorem readMark (a : Filling j s) (v : s p = mark j) (h : Safe p m)
    (e : sub s m = mark i) : j = i := by
  cases m with
  | var x =>
    rw [sub] at e
    rcases a x with ⟨_,r⟩ | r <;> rw [r] at e
    · cases e
    · exact spineInj _ _ _ (lam.inj (lam.inj (app.inj e).2))
  | app => exact False.elim (noVacuous a v h.2 (app.inj e).2)
  | lam => cases e

theorem compare (a : Filling i s) (b : Filling j t) (h : Safe p m) (k : Safe p n)
    (u : Uses p m) (v : s p = mark i) (w : t p = mark j)
    (eq : sub s m = sub t n) : i = j := by
  induction m generalizing B with
  | var y =>
    cases (show p = y from u)
    exact (readMark b w k (eq.symm.trans v)).symm
  | lam _ ih =>
    obtain ⟨_,rfl⟩ := b.head eq.symm
    exact ih a.lift b.lift h.2 k.2 u (by rw [up,v,markRen]) (by rw [up,w,markRen]) (lam.inj eq)
  | app _ _ l r =>
    cases n with
    | var y =>
      rw [sub] at eq
      rcases b y with ⟨_,d⟩ | d
      · rw [d] at eq; cases eq
      · exact readMark a v h (eq.trans d)
    | lam => cases eq
    | app =>
      rcases u with u | u
      · exact l a b h.1 k.1 u v w (app.inj eq).1
      · exact r a b h.2 k.2 u v w (app.inj eq).2

theorem separate (h : Safe p m) (u : Uses p m)
    (e : Beta (sub (fun _ => mark i) m : Closed) (sub (fun _ => mark j) m)) : i = j := by
  have a : Filling i (fun _ : A => (mark i : Closed)) := fun _ => .inr rfl
  have b : Filling j (fun _ : A => (mark j : Closed)) := fun _ => .inr rfl
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,f,d⟩ := a.pull l
  obtain ⟨_,g,z⟩ := b.pull r
  obtain ⟨hl,ul⟩ := retained f h u
  exact compare a b hl (retained g h u).1 ul rfl rfl (d.trans z.symm)

abbrev Body := T (Option Empty)
variable {b : Body}

/-- D = λd u. M[d d p/x] with p still free. -/
def call : T (Option (Option (Option Empty))) :=
  var (some none) ·ₗ var (some none) ·ₗ var (some (some none))

def seed (b : Body) : Body := lam (lam (sub (fun _ => call) b))
def family (b : Body) : Body := seed b ·ₗ seed b ·ₗ var none
def atIndex (b : Body) (i : Nat) : Closed := sub (fun _ => mark i) (family b)

theorem safeSeed (h : Safe none b) (w : Uses none b) : Safe none (seed b) := by
  have occ : Uses (some (some none)) (sub (fun _ => call) b) :=
    w.subst (s := fun _ => call) (.inr rfl)
  exact ⟨.inr occ,.inr occ,h.subst (s := fun _ => call) (.inr rfl)
    (fun _ => ⟨⟨True.intro,True.intro⟩,True.intro⟩)⟩

theorem unpack (d r : Closed) :
    sub (plug r) (sub (up (plug d)) (sub (up (up (fun _ => r))) call)) = d ·ₗ d ·ₗ r := by
  have shift : sub (up (plug d)) (ren some (ren some r)) = ren some r := by
    rw [subRen]
    exact (renSub (ren some r) (plug d) some).symm.trans (by rw [cancel])
  change sub (plug r) (ren some d ·ₗ ren some d ·ₗ sub (up (plug d)) (ren some (ren some r))) = _
  rw [shift,sub,sub,cancel,cancel]

theorem fixed (b : Body) (i : Nat) : Fixed (lam b) (atIndex b i) := by
  unfold Fixed
  apply Beta.trans Beta.root
  apply Beta.symm
  unfold atIndex family seed
  simp only [sub,subSub]
  apply Beta.trans (.app Beta.root .refl)
  rw [sub,subSub]
  apply Beta.trans Beta.root
  rw [subSub]
  apply (show ∀ {l r : Closed}, l = r → Beta l r from fun e => e ▸ .refl)
  congr 1
  funext y
  cases y with
  | some v => nomatch v
  | none =>
    exact unpack _ _

theorem infinite (h : Safe none b) (w : Uses none b) : Infinite (lam b) := by
  have d := safeSeed h w
  have g : Safe none (family b) := ⟨⟨d,d⟩,True.intro⟩
  exact ⟨atIndex b,fixed b,fun _ _ e => separate g (.inr rfl) e⟩

end FrontierResearch.Guard
