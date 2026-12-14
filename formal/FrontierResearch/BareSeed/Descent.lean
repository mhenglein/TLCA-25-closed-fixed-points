import FrontierResearch.Links

/-! The reference term for the literal list classifier is V V, where
V = λx.L(x x).  A collection of other terms may include the actual list
programs themselves. Only a comparison before exposing L needs a separate
test. In particular, unlistedness need not be assumed in advance. -/
namespace FrontierResearch.BareSeed.Descent
open T Stages Recurrence
set_option autoImplicit false
variable {c : Data} {S : Closed → Prop} {X Y R : Closed}

def diag : Option Empty → Body
  | none => app (var none) (var none)
  | some x => nomatch x

def half (c : Data) : Closed := lam (sub diag (lam (body c)))
def base (c : Data) : Closed := app (half c) (half c)
def out (c : Data) (M : Closed) := Shorten.out (body c) M

theorem opens (c : Data) : WeakHead.Head (base c) (out c (base c)) := by
  have u : sub (plug (half c)) (sub diag (lam (body c))) = out c (base c) := by
    rw [subSub]
    unfold out Shorten.out
    congr 1
    funext x
    cases x with
    | none => rfl
    | some x => nomatch x
  rw [← u]
  exact .root

theorem fixed (c : Data) : Fixed (classifier c) (base c) :=
  Beta.trans Beta.root (opens c).par.sound.symm

def Pending (c : Data) (R : Closed) :=
  ∃ u v, R = app u v ∧ Red (half c) u ∧ Red (half c) v

theorem split (h : Red (base c) R) : Pending c R ∨ Red (out c (base c)) R := by
  rcases Shorten.expose (opens c) h with a|a
  · cases a with
    | app u v => exact .inl ⟨_,_,rfl,u.red,v⟩
  · exact .inr a

def Other (c : Data) (S : Closed → Prop) (M : Closed) := S M ∨ ¬ Beta (base c) M

structure Test (c : Data) (S : Closed → Prop) : Prop where
  first : ∀ k, Other c S (entry c k)
  second : ∀ k, Other c S (twice c k)
  early : ∀ {M P}, S M → Red M P → Pending c P → False
  late : ∀ {M b}, S M → Red M (lam b) → ∃ N, S N ∧ Red (out c N) (lam b)

theorem apart (h : Test c S) (a : Other c S X) : X ≠ base c := by
  intro e
  subst X
  rcases a with m|m
  · exact h.early m .refl ⟨_,_,rfl,.refl,.refl⟩
  · exact m .refl

def Smaller (c : Data) (S : Closed → Prop) (R : Closed) :=
  ∀ {N U}, Other c S N → Red (base c) U → Red N U → nodes U < nodes R → False

theorem read (h : Test c S) (a : Other c S X) (l : Red (out c (base c)) R)
    (r : Red (out c X) R) (ih : Smaller c S R) : False := by
  classical
  let f : Links.Weights c := {
    limit := nodes R
    ok := fun m => m = base c ∨ Other c S m
    val := fun m => Links.mark (m = base c)
    first := fun k => .inr (h.first k)
    second := fun k => .inr (h.second k)
    pair := fun k => by simp [Links.mark,apart h (h.first k),apart h (h.second k)]
    agree := by
      intro M N P b d u v z
      rcases b with rfl|b <;> rcases d with rfl|d
      · rfl
      · exact (ih d u v z).elim
      · exact (ih b v u z).elim
      · simp [Links.mark,apart h b,apart h d]
  }
  have y := Links.read (f := f) (.inl rfl) (.inr a) l r (Nat.le_refl _)
  simp [f,Links.mark,apart h a] at y

theorem avoid (h : Test c S) {X R : Closed} (a : Other c S X)
    (l : Red (base c) R) (r : Red X R) : False := by
  rcases a with u|n
  · rcases split l with p|p
    · exact h.early u r p
    · obtain ⟨_,rfl,_⟩ := Shorten.binder p
      obtain ⟨Y,v,b⟩ := h.late u r
      refine read h (.inl v) p b ?_
      intro N U j f g k
      exact avoid h j f g
  · exact n (l.sound.trans r.sound.symm)
termination_by nodes R

theorem different (h : Test c S) (a : Other c S X) : ¬ Beta (base c) X := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact avoid h a l r

theorem unlisted (h : Test c S) : ¬ Listed c (base c) := by
  rintro ⟨k,r|r⟩
  · exact different h (h.first k) r
  · exact different h (h.second k) r

end FrontierResearch.BareSeed.Descent
