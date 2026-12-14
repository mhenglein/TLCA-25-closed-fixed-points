import FrontierResearch.Slots

/-! Putting a term behind a fresh head in a one-variable context.
    A surviving use of the head determines the argument up to β. -/
namespace FrontierResearch.OpenProbe.Cancel
open T Factor BohmSeed Bohm
open Injective (it itSub)
open Slots (instantiate)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j : A} {a b m n p q r : T A} {F : Closed}

/-- A power is constant on a *variable*. -/
def Erases (F : Closed) :=
  ∃ k W, Beta (it (closedIn F) k (var ())) (closedIn W)

theorem eraseAt {k : Nat} {W : Closed}
    (h : Beta (it (closedIn F) k (var ())) (closedIn W)) (x : T A) :
    Beta (it (closedIn F) k x) (closedIn W) := by
  have d := instantiate h (fun _ => x)
  rw [itSub,closedSub,closedSub] at d
  exact d

/-- In the first term, each use of i has the form i a' with a' =β a.
    The second term omits the supplied argument at those places. -/
inductive Mark : {A : Type} → A → T A → T A → T A → Prop where
  | hit {A : Type} {i : A} {a b : T A} : Beta b a → Mark i a (var i ·ₗ b) (var i)
  | sym {A : Type} {i j : A} {a : T A} : j ≠ i → Mark i a (var j) (var j)
  | ap {A : Type} {i : A} {a m n p q : T A} :
      Mark i a m n → Mark i a p q → Mark i a (m ·ₗ p) (n ·ₗ q)
  | bind {A : Type} {i : A} {a : T A} {m n : T (Option A)} :
      Mark (some i) (ren some a) m n → Mark i a (lam m) (lam n)

theorem Mark.lifted (h : Mark i a m n) {f : A → B}
    (keep : ∀ x, x ≠ i → f x ≠ f i) :
    Mark (f i) (ren f a) (ren f m) (ren f n) := by
  induction h generalizing B with
  | hit v => exact .hit (weaken v f)
  | sym d => exact .sym (keep _ d)
  | ap _ _ l r => exact .ap (l keep) (r keep)
  | bind _ ih =>
    apply Mark.bind
    rw [renRen]
    have e := ih (f := Option.map f) (by
      intro x k
      cases x with
      | none => simp
      | some x => exact fun u => keep _ (fun a => k (congrArg some a)) (Option.some.inj u))
    rw [renRen] at e
    exact e

theorem Mark.assign (h : Mark i a m n) {j : B} {s t : A → T B}
    (u : s i = var j) (v : t i = var j)
    (r : ∀ x, x ≠ i → Mark j (sub s a) (s x) (t x)) :
    Mark j (sub s a) (sub s m) (sub t n) := by
  induction h generalizing B with
  | hit w => rw [sub,sub,sub,u,v]; exact .hit (instantiate w s)
  | sym d => exact r _ d
  | ap _ _ l k => exact .ap (l u v r) (k u v r)
  | bind _ ih =>
    apply Mark.bind
    rw [← shift]
    apply ih
    · simp only [up,u,ren]
    · simp only [up,v,ren]
    · intro x d
      rw [shift]
      cases x with
      | none => exact .sym (by simp)
      | some x =>
        exact (r x (fun h => d (congrArg some h))).lifted
          (f := some) (fun _ w q => w (Option.some.inj q))

theorem Mark.contract {u v : T (Option A)}
    (h : Mark (some i) (ren some a) u v) (k : Mark i a m n) :
    Mark i a (sub (plug m) u) (sub (plug n) v) := by
  have d := h.assign (s := plug m) (t := plug n) (j := i) rfl rfl (by
    rw [cancel]
    intro x ne
    cases x with
    | none => exact k
    | some => exact .sym (fun e => ne (congrArg some e)))
  rw [cancel] at d
  exact d

theorem Mark.step (h : Mark i a m n) (v : Par m p) :
    ∃ q, Mark i a p q ∧ Par n q := by
  induction h with
  | hit b =>
    cases v with
    | app l r => cases l; exact ⟨_,.hit (r.sound.symm.trans b),.var _⟩
  | sym d => cases v; exact ⟨_,.sym d,.var _⟩
  | bind _ ih =>
    cases v with
    | lam w =>
      obtain ⟨_,s,t⟩ := ih w
      exact ⟨_,.bind s,.lam t⟩
  | ap x _ l r =>
    cases v with
    | app u w =>
      obtain ⟨_,s,t⟩ := l u
      obtain ⟨_,a,b⟩ := r w
      exact ⟨_,.ap s a,.app t b⟩
    | root u w =>
      cases x with
      | bind =>
        obtain ⟨_,s,t⟩ := l (.lam u)
        obtain ⟨_,a,b⟩ := r w
        cases s with
        | bind s =>
          cases t with
          | lam t => exact ⟨_,s.contract a,.root t b⟩

theorem Mark.red (h : Mark i a m n) (v : Red m p) :
    ∃ q, Mark i a p q ∧ Red n q := by
  induction v generalizing n with
  | refl => exact ⟨_,h,.refl⟩
  | step w _ ih =>
    obtain ⟨_,u,t⟩ := h.step w
    obtain ⟨_,s,l⟩ := ih u
    exact ⟨_,s,.step t l⟩

/-- In a common reduct a hit can only meet another hit.
    With unequal payloads the entire projected term ignores the head. -/
theorem Mark.agree (l : Mark i a m n) (r : Mark i b m p) (d : ¬ Beta a b)
    {s t : A → T B} (e : ∀ x, x ≠ i → s x = t x) : sub s n = sub t n := by
  induction l generalizing B with
  | hit z =>
    cases r with
    | hit w => exact (d (z.symm.trans w)).elim
    | ap v _ => cases v with | sym ne => exact (ne rfl).elim
  | sym ne => exact e _ ne
  | ap v _ l k =>
    cases r with
    | hit => cases v with | sym ne => exact (ne rfl).elim
    | ap g h => rw [sub,sub,l g d e,k h d e]
  | bind _ ih =>
    cases r with
    | bind u =>
      rw [sub,sub]
      apply congrArg lam
      apply ih u
      · intro q
        have w := instantiate q (plug I)
        rw [cancel,cancel] at w
        exact d w
      · intro x ne
        cases x with
        | none => rfl
        | some => rw [up,up,e _ (fun v => ne (congrArg some v))]

theorem fresh (b : T B) (f : B → A) (h : ∀ x, f x ≠ i) :
    Mark i a (ren f b) (ren f b) := by
  induction b generalizing A with
  | var => exact .sym (h _)
  | app _ _ l r => exact .ap (l f h) (r f h)
  | lam _ l =>
    apply Mark.bind
    apply l
    intro x
    cases x with
    | none => simp
    | some => exact fun e => h _ (Option.some.inj e)

theorem markedPower (F : Closed) (k : Nat) (u : T Unit) :
    Mark () u (it (closedIn F) k (var () ·ₗ u)) (it (closedIn F) k (var ())) := by
  induction k with
  | zero => exact .hit .refl
  | succ _ h => exact .ap (fresh F Empty.elim (fun x => nomatch x)) h

theorem liftIt (F X : Closed) (n : Nat) :
    (closedIn (it F n X) : T A) = it (closedIn F) n (closedIn X) := by
  induction n with
  | zero => rfl
  | succ _ h => exact congrArg (app (closedIn F)) h

/-- In unequal colours, the projection of the first term must reduce
    to a term ignoring its only variable. -/
theorem erased {u v m n a b : T Unit}
    (l₀ : Mark () u m a) (r₀ : Mark () v n b)
    (eq : Beta m n) (ne : ¬ Beta u v) :
    Beta a (sub (fun _ => closedIn ident) a) := by
  obtain ⟨_,x,y⟩ := churchRosser.mp eq
  obtain ⟨_,l,w⟩ := l₀.red x
  obtain ⟨_,r,_⟩ := r₀.red y
  have d := l.agree r ne (s := var) (t := fun _ => (closedIn ident : T Unit))
    (fun x hx => (hx (Subsingleton.elim x ())).elim)
  have z := instantiate w.sound (fun _ => (closedIn ident : T Unit))
  rw [← d,subId] at z
  exact w.sound.trans z.symm

/-- No restriction on the payloads. They can contain the very same head. -/
theorem cancelHead (h : ¬ Erases F) (k : Nat) {u v : T Unit}
    (b : Beta (it (closedIn F) k (var () ·ₗ u)) (it (closedIn F) k (var () ·ₗ v))) :
    Beta u v := by
  apply Classical.byContradiction
  intro ne
  have p := erased (markedPower F k u) (markedPower F k v) b ne
  rw [itSub,closedSub,sub] at p
  apply h
  refine ⟨k,it F k ident,?_⟩
  rw [liftIt]
  exact p

end FrontierResearch.OpenProbe.Cancel
