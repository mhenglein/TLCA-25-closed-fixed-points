/-! Finite untyped terms. Under a binder, none denotes the new variable,
    and some x denotes the old variable x. No external dependencies. -/
namespace FrontierResearch
inductive T : Type → Type 1 where
  | var {A} : A → T A
  | app {A} : T A → T A → T A
  | lam {A} : T (Option A) → T A

open T
variable {A B C : Type}

def ren {A B : Type} (r : A → B) : T A → T B
  | var x => var (r x)
  | app m n => app (ren r m) (ren r n)
  | lam m => lam (ren (Option.map r) m)

def up (s : A → T B) : Option A → T (Option B)
  | none => var none
  | some x => ren some (s x)

def sub {A B : Type} (s : A → T B) : T A → T B
  | var x => s x
  | app m n => app (sub s m) (sub s n)
  | lam m => lam (sub (up s) m)

def plug (n : T A) : Option A → T A
  | none => n
  | some x => var x

theorem renRen (m : T A) (r : A → B) (s : B → C) :
    ren s (ren r m) = ren (fun x => s (r x)) m := by
  induction m generalizing B C with
  | var => rfl
  | app _ _ ih jh => simp only [ren, ih, jh]
  | lam _ ih =>
    simp only [ren, ih]
    congr 2
    funext x
    cases x <;> rfl

theorem subRen (m : T A) (r : A → B) (s : B → T C) :
    sub s (ren r m) = sub (fun x => s (r x)) m := by
  induction m generalizing B C with
  | var => rfl
  | app _ _ ih jh => simp only [ren, sub, ih, jh]
  | lam _ ih =>
    simp only [ren, sub, ih]
    congr 2
    funext x
    cases x <;> rfl

theorem renSub (m : T A) (s : A → T B) (r : B → C) :
    ren r (sub s m) = sub (fun x => ren r (s x)) m := by
  induction m generalizing B C with
  | var => rfl
  | app _ _ ih jh => simp only [ren, sub, ih, jh]
  | lam _ ih =>
    simp only [ren, sub, ih]
    congr 2
    funext x
    cases x with
    | none => rfl
    | some => simp only [up, renRen]; rfl

theorem subSub (m : T A) (s : A → T B) (t : B → T C) :
    sub t (sub s m) = sub (fun x => sub t (s x)) m := by
  induction m generalizing B C with
  | var => rfl
  | app _ _ ih jh => simp only [sub, ih, jh]
  | lam _ ih =>
    simp only [sub, ih]
    congr 2
    funext x
    cases x with
    | none => rfl
    | some => simp only [up, subRen, renSub]

theorem subId (m : T A) : sub var m = m := by
  induction m with
  | var => rfl
  | app _ _ ih jh => simp only [sub, ih, jh]
  | @lam A _ ih =>
    have h : @up A A var = var := by funext x; cases x <;> rfl
    rw [sub, h, ih]

theorem contractRen (m : T (Option A)) (n : T A) (r : A → B) :
    ren r (sub (plug n) m) = sub (plug (ren r n)) (ren (Option.map r) m) := by
  rw [renSub, subRen]
  congr 1
  funext x
  cases x <;> rfl

theorem contractSub (m : T (Option A)) (n : T A) (s : A → T B) :
    sub s (sub (plug n) m) = sub (plug (sub s n)) (sub (up s) m) := by
  rw [subSub, subSub]
  congr 1
  funext x
  cases x with
  | none => rfl
  | some x => exact (subRen (s x) some (plug (sub s n)) |>.trans (subId _)).symm

/-- Pure β-conversion. -/
inductive Beta : {A : Type} → T A → T A → Prop where
  | refl {A : Type} {m : T A} : Beta m m
  | symm {A : Type} {m n : T A} : Beta m n → Beta n m
  | trans {A : Type} {m n p : T A} : Beta m n → Beta n p → Beta m p
  | app {A : Type} {m n p q : T A} : Beta m p → Beta n q → Beta (app m n) (app p q)
  | lam {A : Type} {m n : T (Option A)} : Beta m n → Beta (lam m) (lam n)
  | root {A : Type} {m : T (Option A)} {n : T A} : Beta (app (lam m) n) (sub (plug n) m)

/-- Parallel reduction, including the choice to keep the root. -/
inductive Par : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Par (var x) (var x)
  | app {A : Type} {m n p q : T A} : Par m p → Par n q → Par (app m n) (app p q)
  | lam {A : Type} {m n : T (Option A)} : Par m n → Par (lam m) (lam n)
  | root {A : Type} {m p : T (Option A)} {n q : T A} :
      Par m p → Par n q → Par (app (lam m) n) (sub (plug q) p)

variable {m n p q : T A}

theorem Par.refl (m : T A) : Par m m := by
  induction m with
  | var x => exact .var x
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem Par.rename (h : Par m n) (r : A → B) : Par (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l t => exact .app (l _) (t _)
  | lam _ b => exact .lam (b _)
  | root _ _ l t =>
    rw [contractRen]
    exact .root (l _) (t _)

theorem upPar {s t : A → T B} (h : ∀ x, Par (s x) (t x)) :
    ∀ x, Par (up s x) (up t x)
  | none => .var _
  | some x => (h x).rename some

theorem Par.subst (h : Par m n) {s t : A → T B} (hs : ∀ x, Par (s x) (t x)) :
    Par (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact hs _
  | app _ _ l r => exact .app (l hs) (r hs)
  | lam _ b => exact .lam (b (upPar hs))
  | root _ _ l r =>
    rw [contractSub]
    exact .root (l (upPar hs)) (r hs)

theorem Par.contract {a b : T (Option A)} (h : Par a b) (k : Par m n) :
    Par (sub (plug m) a) (sub (plug n) b) := by
  apply h.subst
  intro x
  cases x with
  | none => exact k
  | some => exact .var _

theorem Par.sound (h : Par m n) : Beta m n := by
  induction h with
  | var => exact .refl
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b
  | root _ _ l r => exact .trans (.app (.lam l) r) .root

theorem Par.diamond (h : Par m n) (k : Par m p) : ∃ q, Par n q ∧ Par p q := by
  induction h with
  | var => cases k; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases k with
    | lam b =>
      obtain ⟨_, l, r⟩ := ih b
      exact ⟨_, .lam l, .lam r⟩
  | app hleft _ il ir =>
    cases k with
    | app a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, .app l r, .app l' r'⟩
    | root a b =>
      cases hleft
      obtain ⟨_, l, l'⟩ := il (.lam a)
      obtain ⟨_, r, r'⟩ := ir b
      cases l' with
      | lam u =>
        cases l with
        | lam v => exact ⟨_, .root v r, u.contract r'⟩
  | root _ _ il ir =>
    cases k with
    | app a b =>
      cases a with
      | lam u =>
        obtain ⟨_, l, l'⟩ := il u
        obtain ⟨_, r, r'⟩ := ir b
        exact ⟨_, l.contract r, .root l' r'⟩
    | root a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, l.contract r, l'.contract r'⟩

inductive Red : T A → T A → Prop where
  | refl {m : T A} : Red m m
  | step {m n p : T A} : Par m n → Red n p → Red m p

theorem Red.trans (h : Red m n) (k : Red n p) : Red m p := by
  induction h with
  | refl => exact k
  | step a _ ih => exact .step a (ih k)

theorem Red.map {f : T A → T B} (g : ∀ {a b}, Par a b → Par (f a) (f b))
    (h : Red m n) : Red (f m) (f n) := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact .step (g a) ih

theorem Red.app (h : Red m n) (k : Red p q) : Red (app m p) (app n q) :=
  (h.map (f := fun x => T.app x p) (fun a => .app a (.refl _))).trans
    (k.map (f := T.app n) (fun a => .app (.refl _) a))

theorem Red.lam {a b : T (Option A)} (h : Red a b) : Red (lam a) (lam b) :=
  h.map (f := T.lam) (fun x => .lam x)

theorem Red.strip (h : Red m n) (k : Par m p) : ∃ q, Par n q ∧ Red p q := by
  induction h generalizing p with
  | refl => exact ⟨_, k, .refl⟩
  | step a _ ih =>
    obtain ⟨_, u, v⟩ := a.diamond k
    obtain ⟨_, c, d⟩ := ih u
    exact ⟨_, c, .step v d⟩

theorem Red.confluent (h : Red m n) (k : Red m p) : ∃ q, Red n q ∧ Red p q := by
  induction h generalizing p with
  | refl => exact ⟨_, k, .refl⟩
  | step a _ ih =>
    obtain ⟨_, u, v⟩ := k.strip a
    obtain ⟨_, c, d⟩ := ih v
    exact ⟨_, c, .step u d⟩

theorem Red.sound (h : Red m n) : Beta m n := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact a.sound.trans ih

theorem churchRosser : Beta m n ↔ ∃ p, Red m p ∧ Red n p := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_, .refl, .refl⟩
    | symm _ ih =>
      obtain ⟨_, a, b⟩ := ih
      exact ⟨_, b, a⟩
    | trans _ _ ih jh =>
      obtain ⟨_, a, b⟩ := ih
      obtain ⟨_, c, d⟩ := jh
      obtain ⟨_, u, v⟩ := b.confluent c
      exact ⟨_, a.trans u, d.trans v⟩
    | app _ _ ih jh =>
      obtain ⟨_, a, b⟩ := ih
      obtain ⟨_, c, d⟩ := jh
      exact ⟨_, a.app c, b.app d⟩
    | lam _ ih =>
      obtain ⟨_, a, b⟩ := ih
      exact ⟨_, a.lam, b.lam⟩
    | root => exact ⟨_, .step (.root (.refl _) (.refl _)) .refl, .refl⟩
  · rintro ⟨_, a, b⟩
    exact a.sound.trans b.sound.symm

abbrev Closed := T Empty
def Fixed (F X : Closed) : Prop := Beta (app F X) X
def Unique (F : Closed) : Prop := ∃ X, Fixed F X ∧ ∀ Y, Fixed F Y → Beta Y X
def Infinite (F : Closed) : Prop :=
  ∃ u : Nat → Closed, (∀ i, Fixed F (u i)) ∧ ∀ i j, Beta (u i) (u j) → i = j
def Dichotomy : Prop := ∀ F : Closed, Unique F ∨ Infinite F

def delta (F : T A) : T A := lam (app (ren some F) (app (var none) (var none)))
def point (F : T A) := app (delta F) (delta F)

theorem cancel (m n : T A) : sub (plug n) (ren some m) = m :=
  (subRen m some (plug n)).trans (subId m)

theorem pointFixed (F : Closed) : Fixed F (point F) := by
  apply Beta.symm
  unfold point
  change Beta (app (lam _) _) _
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact .refl

def const (m : T A) : T A := lam (ren some m)

theorem constApply (m n : T A) : Beta (app (const m) n) m :=
  Beta.trans Beta.root (by rw [cancel]; exact .refl)

theorem singleton (M : Closed) : Unique (const M) :=
  ⟨M, constApply M M, fun Y h => Beta.trans (Beta.symm h) (constApply M Y)⟩

def ident : Closed := lam (var none)
def spine (x : A) : Nat → T A
  | 0 => var x
  | i+1 => app (var x) (spine x i)
def witness (i : Nat) : Closed := lam (spine none i)

def Rigid (m : T A) : Prop := ∀ {n}, Par m n → n = m

theorem rigidLam {a : T (Option A)} (h : Rigid a) : Rigid (lam a) := by
  intro _ k
  cases k with
  | lam b => exact congrArg lam (h b)

theorem rigidSpine (x : A) (i : Nat) : Rigid (spine x i) := by
  induction i with
  | zero => intro _ h; cases h; rfl
  | succ i ih =>
    intro _ h
    cases h with
    | app a b => cases a; exact congrArg (app (var x)) (ih b)

theorem Rigid.eq (r : Rigid m) (h : Red m n) : n = m := by
  induction h with
  | refl => rfl
  | step a _ ih => cases r a; exact ih r

theorem rigidBeta (r : Rigid m) (s : Rigid n) (h : Beta m n) : m = n := by
  obtain ⟨_, a, b⟩ := churchRosser.mp h
  exact (r.eq a).symm.trans (s.eq b)

theorem spineInj (x : A) (i j : Nat) (h : spine x i = spine x j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [spine]
  | succ i ih =>
    cases j with
    | zero => cases h
    | succ j => exact congrArg Nat.succ (ih j (app.inj h).2)

theorem witnessDistinct (i j : Nat) (h : Beta (witness i) (witness j)) : i = j :=
  spineInj _ i j (lam.inj (rigidBeta (rigidLam (rigidSpine _ i))
    (rigidLam (rigidSpine _ j)) h))

theorem identityInfinite : Infinite ident :=
  ⟨witness, fun _ => .root, witnessDistinct⟩

theorem negativeControl : ¬ Fixed (const ident) (witness 1) := by
  intro h
  have e := witnessDistinct 0 1 ((constApply ident _).symm.trans h)
  cases e

theorem noEta : ¬ Beta ident (lam (lam (app (var (some none)) (var none)))) := by
  intro h
  have r : Rigid (app (var (some (none : Option Empty))) (var none)) := by
    intro _ k
    cases k with
    | app l t => cases l; cases t; rfl
  cases rigidBeta (rigidLam (rigidSpine none 0)) (rigidLam (rigidLam r)) h

theorem captureTest (x : A) :
    Beta (app (lam (lam (var (some none)))) (var x)) (lam (var (some x))) := .root

/- Countability. Encode a pair by a power of two times an odd number. -/
def pair : Nat → Nat → Nat
  | 0, b => 2*b+1
  | a+1, b => 2*pair a b

theorem pairInj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero => cases c <;> simp only [pair] at h <;> omega
  | succ a ih =>
    cases c with
    | zero => simp only [pair] at h; omega
    | succ c =>
      simp only [pair] at h
      obtain ⟨rfl, rfl⟩ := ih (c := c) (by omega)
      exact ⟨rfl, rfl⟩

def next (f : A → Nat) : Option A → Nat
  | none => 0
  | some x => f x + 1

def code {A : Type} (f : A → Nat) : T A → Nat
  | var x => 3 * f x
  | lam a => 3 * code (next f) a + 1
  | app a b => 3 * pair (code f a) (code f b) + 2

theorem codeInj (f : A → Nat) (hf : ∀ x y, f x = f y → x = y)
    (m n : T A) (h : code f m = code f n) : m = n := by
  induction m with
  | var x =>
    cases n <;> simp only [code] at h
    · exact congrArg var (hf _ _ (by omega))
    all_goals omega
  | lam a ih =>
    cases n <;> simp only [code] at h
    · omega
    · omega
    · apply congrArg lam
      apply ih (next f) _ _ (by omega)
      intro x y e
      cases x <;> cases y <;> simp only [next] at e
      · rfl
      · omega
      · omega
      · exact congrArg some (hf _ _ (by omega))
  | app a b l r =>
    cases n with
    | app u v =>
      simp only [code] at h
      have eq : pair (code f a) (code f b) = pair (code f u) (code f v) := by omega
      rw [l f hf u (pairInj eq).1, r f hf v (pairInj eq).2]
    | _ => simp only [code] at h; omega

def Classes (F : Closed) := Quotient (α := {X // Fixed F X}) {
  r := fun x y => Beta x.val y.val
  iseqv := ⟨fun _ => .refl, fun h => h.symm, fun h k => h.trans k⟩
}

theorem countable (F : Closed) : ∃ f : Classes F → Nat, ∀ x y, f x = f y → x = y := by
  let rep (x : Classes F) := Classical.choose (Quotient.exists_rep x)
  refine ⟨fun x => code Empty.elim (rep x).val, ?_⟩
  intro x y h
  have eq : rep x = rep y :=
    Subtype.ext (codeInj Empty.elim (fun t => nomatch t) _ _ h)
  exact (Classical.choose_spec (Quotient.exists_rep x)).symm.trans
    ((congrArg (Quotient.mk _) eq).trans (Classical.choose_spec (Quotient.exists_rep y)))

theorem identFixed (X : Closed) : Fixed ident X := Beta.root

def cls (F X : Closed) (h : Fixed F X) : Classes F := Quotient.mk _ ⟨X,h⟩

theorem oneClass (M : Closed) : ∃ x : Classes (const M), ∀ y, y = x := by
  refine ⟨cls _ M (constApply M M), ?_⟩
  intro y
  obtain ⟨⟨Y,h⟩,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (show Beta Y M from (Beta.symm h).trans (constApply M Y))

theorem classInjection (F : Closed) (hi : Infinite F) :
    ∃ f : Nat → Classes F, ∀ i j, f i = f j → i = j := by
  obtain ⟨u, hu, sep⟩ := hi
  refine ⟨fun i => cls F _ (hu i), ?_⟩
  intro i j e
  exact sep i j (Quotient.exact e)

theorem endpoints :
    (∀ F : Closed, Nonempty (Classes F) ∧
      ∃ f : Classes F → Nat, ∀ x y, f x = f y → x = y) ∧
    (∀ M : Closed, ∃ x : Classes (const M), ∀ y, y = x) ∧
    (∃ f : Nat → Classes ident, ∀ i j, f i = f j → i = j) :=
  ⟨fun F => ⟨⟨cls F _ (pointFixed F)⟩, countable F⟩, oneClass,
   classInjection ident identityInfinite⟩

end FrontierResearch
