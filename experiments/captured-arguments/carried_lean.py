"""Test inert state substitution, separation, dummy delay and conditional descent."""
print(r"""import FrontierResearch.JoinCost.Expose
import FrontierResearch.OpenLabels.Fill
open FrontierResearch FrontierResearch.T FrontierResearch.Recurrence

set_option autoImplicit false
namespace Carried
variable {A B : Type} {m n : T A} {p q : T B}

def Fixed (m : T A) : Prop := ∀ n, Par m n → n = m
def Rigid (m : T A) : Prop := Fixed m ∧ ∀ b, m ≠ lam b

theorem fixedRename (h : Fixed m) (r : A → B) : Fixed (ren r m) := by
  intro y k
  obtain ⟨u, g, rfl⟩ := unrenameStep m k
  rw [h _ g]

theorem rigidRename (h : Rigid m) (r : A → B) : Rigid (ren r m) := by
  refine ⟨fixedRename h.1 r, ?_⟩
  cases m with
  | lam b => exact False.elim (h.2 b rfl)
  | var | app => intro b e; cases e

theorem rigidUp {f : A → T B} (h : ∀ x, Rigid (f x)) : ∀ x, Rigid (up f x) := by
  intro x
  cases x with
  | none =>
    constructor
    · intro y p
      simp only [up] at p
      cases p
      rfl
    · intro b e; cases e
  | some x => exact rigidRename (h x) some

-- No redexes are created at a boundary, even after contraction under many binders.
theorem pullStep (m : T A) {f : A → T B} (rigid : ∀ x, Rigid (f x))
    (h : Par (sub f m) p) : ∃ z, Par m z ∧ p = sub f z := by
  induction m generalizing B with
  | var x => exact ⟨_, .var _, (rigid x).1 _ h⟩
  | lam _ ih =>
    cases h with
    | lam u =>
      obtain ⟨_, g, rfl⟩ := ih (rigidUp rigid) u
      exact ⟨_, .lam g, rfl⟩
  | app l r ih jh =>
    rw [sub] at h
    generalize e : sub f l = a at h
    cases h with
    | app u v =>
      rw [← e] at u
      obtain ⟨_, g, rfl⟩ := ih rigid u
      obtain ⟨_, k, rfl⟩ := jh rigid v
      exact ⟨_, .app g k, rfl⟩
    | root u v =>
      obtain ⟨_, k, rfl⟩ := jh rigid v
      cases l with
      | var x => exact False.elim ((rigid x).2 _ e)
      | app => contradiction
      | lam a =>
        rw [sub] at e
        cases e
        obtain ⟨_, g, d⟩ := ih rigid (.lam u)
        cases g with
        | lam g =>
          rw [sub] at d
          cases d
          exact ⟨_, .root g k, (contractSub _ _ _).symm⟩

theorem pull (m : T A) {f : A → T B} (rigid : ∀ x, Rigid (f x))
    (h : Red (sub f m) p) : ∃ z, Red m z ∧ p = sub f z := by
  generalize e : sub f m = a at h
  induction h generalizing m with
  | refl => exact ⟨_, .refl, e.symm⟩
  | step l _ ih =>
    rw [← e] at l
    obtain ⟨_, g, d⟩ := pullStep m rigid l
    obtain ⟨_, k, v⟩ := ih _ d.symm
    exact ⟨_, .step g k, v⟩

def Uses {A : Type} (x : A) : T A → Prop
  | var y => x = y
  | app u v => Uses x u ∨ Uses x v
  | lam u => Uses (some x) u

theorem recoverRename (b : B) (h : ren some p = ren some q) : p = q := by
  have e := congrArg (sub (plug (var b))) h
  rw [subRen, subRen] at e
  change sub var p = sub var q at e
  simpa only [subId] using e

-- The alternatives a s and a c s have the final fresh variable in common.
-- The head may be any term here. The two alternatives need not have equal size.
def Shape (s : B) (p : T B) : Prop :=
  (∃ b, b ≠ s ∧ p = var b) ∨ (∃ u, p = app u (var s))

def Link (s : B) (f g : A → T B) : Prop :=
  (∀ i, Shape s (f i)) ∧ (∀ i, Shape s (g i)) ∧
    (∀ i j, f i = g j → i = j)

variable {s : B} {f g : A → T B}

theorem absent (c : ∀ i, Shape s (f i)) (m : T A) : sub f m ≠ var s := by
  intro e
  cases m with
  | app | lam => cases e
  | var i =>
    rcases c i with ⟨b, ne, h⟩ | ⟨u, h⟩
    · rw [sub, h] at e
      exact ne (T.var.inj e)
    · rw [sub, h] at e; cases e

theorem shapeUp (c : ∀ i, Shape s (f i)) : ∀ i, Shape (some s) (up f i) := by
  intro i
  cases i with
  | none => exact .inl ⟨none, by simp, rfl⟩
  | some i =>
    rcases c i with ⟨b, ne, h⟩ | ⟨u, h⟩
    · exact .inl ⟨some b, fun e => ne (Option.some.inj e), by rw [up, h]; rfl⟩
    · exact .inr ⟨ren some u, by rw [up, h]; rfl⟩

theorem linkUp (c : Link s f g) : Link (some s) (up f) (up g) := by
  refine ⟨shapeUp c.1, shapeUp c.2.1, ?_⟩
  intro i j e
  cases i <;> cases j
  · rfl
  · rename_i j
    simp only [up] at e
    generalize g j = t at e
    cases t <;> cases e
  · rename_i i
    simp only [up] at e
    generalize f i = t at e
    cases t <;> cases e
  · exact congrArg some (c.2.2 _ _ (recoverRename s e))

theorem cannotApp {v : T A} (h : Shape s p) (c : ∀ i, Shape s (g i)) :
    p ≠ app q (sub g v) := by
  intro e
  rcases h with ⟨b, _, h⟩ | ⟨u, h⟩
  · rw [h] at e; cases e
  · rw [h] at e; exact absent c v (T.app.inj e).2.symm

theorem cannotLam (h : Shape s p) (a : T (Option B)) : p ≠ lam a := by
  intro e
  rcases h with ⟨b, _, h⟩ | ⟨u, h⟩ <;> rw [h] at e <;> cases e

theorem decode (m n : T A) (c : Link s f g) (e : sub f m = sub g n) :
    m = n ∧ ∀ i, Uses i m → f i = g i := by
  induction m generalizing B with
  | var j =>
    cases n with
    | var k =>
      have d := c.2.2 j k e
      subst k
      exact ⟨rfl, fun i a => by rw [show i = j from a]; exact e⟩
    | app => exact False.elim (cannotApp (c.1 j) c.2.1 e)
    | lam => exact False.elim (cannotLam (c.1 j) _ e)
  | app u v ih jh =>
    cases n with
    | var i => exact False.elim (cannotApp (c.2.1 i) c.1 e.symm)
    | app l r =>
      obtain ⟨rfl, a⟩ := ih l c (T.app.inj e).1
      obtain ⟨rfl, b⟩ := jh r c (T.app.inj e).2
      exact ⟨rfl, fun i h => Or.elim h (a i) (b i)⟩
    | lam => cases e
  | lam u ih =>
    cases n with
    | var i => exact False.elim (cannotLam (c.2.1 i) _ e.symm)
    | app => cases e
    | lam v =>
      obtain ⟨rfl, a⟩ := ih v (linkUp c) (T.lam.inj e)
      exact ⟨rfl, fun i h => recoverRename s (a (some i) h)⟩

theorem sameSite {u v : T B} {Y Z : T Unit}
    (a : Uses () Y)
    (e : sub (fun _ => app u (var s)) Y = sub (fun _ => app v (var s)) Z) :
    Y = Z ∧ u = v := by
  have c : Link s (fun _ : Unit => app u (var s)) (fun _ => app v (var s)) :=
    ⟨fun _ => .inr ⟨_, rfl⟩, fun _ => .inr ⟨_,rfl⟩, fun _ _ _ => rfl⟩
  obtain ⟨d, b⟩ := decode Y Z c e
  exact ⟨d, (T.app.inj (b () a)).1⟩

-- Syntactic normality matters. Parallel self-loops are not enough here.
def Normal : {A : Type} → T A → Prop
  | _, var _ => True
  | _, app m n => (∀ b, m ≠ lam b) ∧ Normal m ∧ Normal n
  | _, lam u => Normal u

theorem normalFixed (h : Normal m) : Fixed m := by
  induction m with
  | var => intro _ r; cases r; rfl
  | lam _ ih =>
    intro _ r
    cases r with
    | lam r => exact congrArg lam (ih h _ r)
  | app _ _ ih jh =>
    intro _ r
    cases r with
    | app p q => rw [ih h.2.1 _ p, jh h.2.2 _ q]
    | root => exact False.elim (h.1 _ rfl)

-- Can a subtree mention the state without the outer binder and still have a redex?
def Cut {A : Type} (s b : A) (m : T A) := Uses s m ∧ ¬Uses b m ∧ ¬Normal m

def Buried : {A : Type} → A → A → T A → Prop
  | _, s, b, var x => Cut s b (var x)
  | _, s, b, app u v => Cut s b (app u v) ∨ Buried s b u ∨ Buried s b v
  | _, s, b, lam u => Cut s b (lam u) ∨ Buried (some s) (some b) u

-- Single-spelling syntax. The invariant "Bound" below also requires
-- a variable head and freedom from any temporary names, via substitution.
inductive Guard : {A : Type} → A → A → T A → Prop where
  | absent {A : Type} {s b : A} {m : T A} : ¬ Uses s m → Guard s b m
  | gate {A : Type} {s b : A} {m : T A} : Normal m → Uses b m → Guard s b m
  | ap {A : Type} {s b : A} {u v : T A} : Guard s b u → Guard s b v → Guard s b (app u v)
  | abs {A : Type} {s b : A} {u : T (Option A)} :
    Guard (some s) (some b) u → Guard s b (lam u)

variable {i j : A}

theorem noCutNormal (m : T A) (h : Normal m) : ¬Buried i j m := by
  induction m with
  | var _ => exact fun c => c.2.2 h
  | lam _ ih =>
    rintro (e|e)
    · exact e.2.2 h
    · exact ih h e
  | app _ _ ih jh =>
    rintro (e|e|e)
    · exact e.2.2 h
    · exact ih h.2.1 e
    · exact jh h.2.2 e

theorem noCutAbsent (m : T A) (h : ¬Uses i m) : ¬Buried i j m := by
  induction m with
  | var _ => exact fun c => h c.1
  | lam _ ih =>
    rintro (e|e)
    · exact h e.1
    · exact ih h e
  | app _ _ ih jh =>
    rintro (e|e|e)
    · exact h e.1
    · exact ih (fun d => h (.inl d)) e
    · exact jh (fun d => h (.inr d)) e

theorem protectedUse (g : Guard i j m) : Uses i m → Uses j m := by
  induction g with
  | absent a => exact fun h => False.elim (a h)
  | gate _ h => exact fun _ => h
  | ap _ _ ih jh => exact fun h => Or.imp ih jh h
  | abs _ ih => exact ih

theorem protectedSites (g : Guard i j m) : ¬Buried i j m := by
  induction g with
  | absent a => exact noCutAbsent _ a
  | gate h _ => exact noCutNormal _ h
  | ap u v ih jh =>
    rintro (e|e|e)
    · exact e.2.1 (protectedUse (.ap u v) e.1)
    · exact ih e
    · exact jh e
  | abs u ih =>
    rintro (e|e)
    · exact e.2.1 (protectedUse (.abs u) e.1)
    · exact ih e

theorem pendingBarrier (m n : T A) (closed : ¬Uses i m) (normal : Normal n) :
    ¬(Buried i j m ∨ Buried i j n) :=
  fun h => h.elim (noCutAbsent _ closed) (noCutNormal _ normal)

theorem usesRename (m : T A) (r : A → B) (e : Function.Injective r) :
    Uses (r i) (ren r m) ↔ Uses i m := by
  induction m generalizing B with
  | var x => exact ⟨fun h => e h, fun h => congrArg r h⟩
  | app _ _ ih jh => exact or_congr (ih r e) (jh r e)
  | lam _ ih =>
    have h : Function.Injective (Option.map r) := by
      intro x y q
      cases x <;> cases y
      · rfl
      · cases q
      · cases q
      · exact congrArg some (e (Option.some.inj q))
    exact ih (i := some i) (Option.map r) h

theorem normalRename (m : T A) (h : Normal m) (r : A → B) : Normal (ren r m) := by
  induction m generalizing B with
  | var => exact True.intro
  | lam _ ih => exact ih h (Option.map r)
  | app l _ ih jh =>
    refine ⟨?_, ih h.2.1 r, jh h.2.2 r⟩
    intro b d
    cases l with
    | lam => exact h.1 _ rfl
    | var | app => cases d

-- All images are rooted at variables, and those mentioning s have the binder too.
def Bound (s b : B) (f : A → T B) : Prop :=
  ∀ i, Normal (f i) ∧ (∀ v, f i ≠ lam v) ∧ (Uses s (f i) → Uses b (f i))

theorem upBound (b : B) (c : Bound s b f) : Bound (some s) (some b) (up f) := by
  intro a
  cases a with
  | none => exact ⟨True.intro, (by intro v e; cases e), fun h => by cases h⟩
  | some x =>
    obtain ⟨n, g, r⟩ := c x
    refine ⟨normalRename _ n some, (rigidRename ⟨normalFixed n, g⟩ some).2, ?_⟩
    intro h
    exact (usesRename (f x) some (fun {_ _} => Option.some.inj)).mpr (r ((usesRename (f x) some (fun {_ _} => Option.some.inj)).mp h))

theorem withBound (m : T A) (b : B) (c : Bound s b f) : Guard s b (sub f m) := by
  induction m generalizing B with
  | var x =>
    by_cases h : Uses s (f x)
    · exact .gate (c x).1 ((c x).2.2 h)
    · exact .absent h
  | app _ _ ih jh => exact .ap (ih _ c) (jh _ c)
  | lam _ ih => exact .abs (ih _ (upBound _ c))

theorem forever (m : T A) (b : B) (c : Bound s b f) (h : Red (sub f m) p) :
    ¬Buried s b p := by
  have r : ∀ x, Rigid (f x) := fun x => ⟨normalFixed (c x).1, (c x).2.1⟩
  obtain ⟨z, _, rfl⟩ := pull m r h
  exact protectedSites (withBound z b c)

def nodes : {A : Type} → T A → Nat
  | _, var _ => 1
  | _, app p q => 1 + nodes p + nodes q
  | _, lam u => 1 + nodes u

theorem positiveSize (m : T A) : 0 < nodes m := by cases m <;> simp only [nodes] <;> omega

theorem sizeSub (m : T A) (f : A → T B) : nodes m ≤ nodes (sub f m) := by
  induction m generalizing B with
  | var x => exact positiveSize (f x)
  | app _ _ ih jh =>
    rw [sub, nodes, nodes]
    have l := ih f
    have r := jh f
    omega
  | lam _ ih =>
    rw [sub, nodes, nodes]
    exact Nat.add_le_add_left (ih _) 1

-- Undo the state substitution on both arms of a literal meeting.
theorem meet {u v : T B} {Y Z : T Unit} (needed : ∀ M, Red Y M → Uses () M)
    (l : Rigid (app u (var s))) (r : Rigid (app v (var s)))
    (p₁ : Red (sub (fun _ => app u (var s)) Y) p)
    (p₂ : Red (sub (fun _ => app v (var s)) Z) p) :
    u = v ∧ ∃ M, Red Y M ∧ Red Z M ∧ nodes M ≤ nodes p := by
  obtain ⟨M, a, c⟩ := pull Y (fun _ => l) p₁
  obtain ⟨N, b, d⟩ := pull Z (fun _ => r) p₂
  obtain ⟨rfl, e⟩ := sameSite (needed M a) (c.symm.trans d)
  exact ⟨e, _, a, b, c.symm ▸ (sizeSub _ (fun _ => app u (var s)))⟩

-- Consuming a run of unused binders with arbitrary work in the half,
-- the operator operand and the tag. Nothing here assumes a normal half.
def identIn (A : Type) : T A := lam (var none)
def feed {A : Type} : Nat → T A → T A
  | 0, x => x
  | h+1, x => feed h (app x (identIn A))
def wait {A : Type} : Nat → T A → T A
  | 0, x => x
  | h+1, x => lam (ren some (wait h x))

theorem waitStep (h : Nat) (a : Par (wait h m) n) :
    ∃ y, Par m y ∧ n = wait h y := by
  induction h generalizing n with
  | zero => exact ⟨_, a, rfl⟩
  | succ j ih =>
    rw [wait] at a
    cases a with
    | lam p =>
      obtain ⟨_, v, rfl⟩ := unrenameStep _ p
      obtain ⟨_, g, rfl⟩ := ih v
      exact ⟨_,g,rfl⟩

theorem feedStep (h : Nat) (g : ∀ t, m ≠ lam t) (a : Par (feed h m) n) :
    ∃ y, Par m y ∧ n = feed h y := by
  induction h generalizing m n with
  | zero => exact ⟨_,a,rfl⟩
  | succ j ih =>
    rw [feed] at a
    obtain ⟨_,u,rfl⟩ := ih (by intro t e; cases e) a
    cases u with
    | app p q =>
      rw [normalFixed (show Normal (identIn A) from True.intro) _ q]
      exact ⟨_,p,rfl⟩
    | root => exact False.elim (g _ rfl)

def stage (k : Nat) (m : T A) := feed k (wait k m)
theorem stepStage (k : Nat) (a : Par (stage (k+1) m) n) :
    ∃ y, Par m y ∧ (n = stage (k+1) y ∨ n = stage k y) := by
  unfold stage at a
  rw [feed] at a
  obtain ⟨_,u,rfl⟩ := feedStep k (by intro t e; cases e) a
  rw [wait] at u
  cases u with
  | app p q =>
    obtain ⟨_, g, rfl⟩ := waitStep (k+1) (m := m) p
    rw [normalFixed (show Normal (identIn A) from True.intro) _ q]
    exact ⟨_,g,.inl rfl⟩
  | root l r =>
    obtain ⟨_, v, rfl⟩ := unrenameStep _ l
    obtain ⟨_, g, rfl⟩ := waitStep k v
    rw [cancel]
    exact ⟨_,g,.inr rfl⟩

theorem before {k : Nat} {d t v : T A} (c : Fixed v)
    (h : Par (app (app (app (stage (k+1) m) d) t) v) n) :
    ∃ y d' t' r, Par m y ∧ Par d d' ∧ Par t t' ∧ (r = k+1 ∨ r = k) ∧
      n = app (app (app (stage r y) d') t') v := by
  have clear (k : Nat) (u v : T A) : ∀ w, feed k (app u v) ≠ lam w := by
    induction k generalizing u v with
    | zero => intro w e; cases e
    | succ k ih => exact ih _ _
  have noRoot : ∀ w, stage (k+1) m ≠ lam w := clear _ _ _
  cases h with
  | app l r =>
    rw [c _ r]
    cases l with
    | app p q =>
      generalize e : stage (k+1) m = a at p
      cases p with
      | root => exact False.elim (noRoot _ e)
      | app u z =>
        rw [← e] at u
        obtain ⟨y, g, b⟩ := stepStage k u
        rcases b with rfl|rfl
        · exact ⟨_,_,_,k+1,g,z,q,.inl rfl,rfl⟩
        · exact ⟨_,_,_,k,g,z,q,.inr rfl,rfl⟩

-- The geometric premise is conditional. A common spine has the same tag,
-- or the two recorded groups meet in a strictly smaller pair of marked calls.
theorem reflect {U : Closed → T Unit}
    (need : ∀ t M, Red (U t) M → Uses () M)
    (split : ∀ t u W, Red (U t) W → Red (U u) W → Beta t u ∨
      ∃ (a b w : T Bool), Rigid (app a (var false)) ∧ Rigid (app b (var false)) ∧
        Red (sub (fun _ => app a (var false)) (U t)) w ∧
        Red (sub (fun _ => app b (var false)) (U u)) w ∧ nodes w < nodes W)
    (t u : Closed) (h : Beta (U t) (U u)) : Beta t u := by
  obtain ⟨W, l, r⟩ := churchRosser.mp h
  suffices ∀ n : Nat, ∀ p, nodes p < n → Red (U t) p → Red (U u) p → Beta t u by
    exact this (nodes W + 1) W (by omega) l r
  intro n
  induction n with
  | zero => intro p g; omega
  | succ n ih =>
    intro p g x y
    rcases split t u p x y with z|⟨a,b,w,c,d,e,f,v⟩
    · exact z
    · obtain ⟨_,M,i,j,k⟩ := meet (need t) c d e f
      exact ih M (by omega) i j

#print axioms pullStep
#print axioms pull
#print axioms decode
#print axioms sameSite
#print axioms protectedSites
#print axioms pendingBarrier
#print axioms forever
#print axioms meet
#print axioms waitStep
#print axioms feedStep
#print axioms stepStage
#print axioms before
#print axioms reflect
end Carried
""")
