import FrontierResearch.WeakHead
import FrontierResearch.Head
import FrontierResearch.Recurrence

/-! Different normal last arguments force a collision to be past the
    two pending substitutions. A size decrease is enough from there. -/
namespace FrontierResearch.Shorten
open T WeakHead Recurrence
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {m n p q : T A} {F X Y R : Closed} {i j : Nat}

/-- Expose the first weak head step or keep the spine and reduce only below it. -/
theorem expose (h : WeakHead.Head m n) (d : Red m p) : Below m p ∨ Red n p := by
  obtain ⟨_,path,s⟩ := factor d
  cases path with
  | refl => exact .inl s
  | step a t =>
    cases h.det a
    exact .inr (t.red.trans s.red)

theorem binder {b : T (Option A)} (h : Red (lam b) p) :
    ∃ c, p = lam c ∧ Red b c := by
  obtain ⟨_,path,s⟩ := factor h
  cases path with
  | step a => cases a
  | refl => cases s with | lam k => exact ⟨_,rfl,k⟩

/-- One argument is substituted for the outer variable of a two-binder term. -/
abbrev Template := T (Option (Option Empty))
def fn (b : Template) : Closed := lam (lam b)
def out (b : Template) (X : Closed) : Closed := sub (plug X) (lam b)
def state (b : Template) (i : Nat) := Head.tagged (lam b) (witness i)

variable {b : Template}

theorem fixed (b : Template) (i : Nat) : Fixed (fn b) (state b i) :=
  Head.taggedFixed _ _

/-- A pending endpoint still has its original final argument, regardless
    of the contractions under the pending binders. -/
theorem lastArg (p : T A) {t r : T A} (e : Rigid t) (h : Below (p ·ₗ t) r) :
    ∃ l, r = l ·ₗ t := by
  cases h with
  | app _ k => exact ⟨_,congrArg _ (e.eq k)⟩

theorem casesState (h : Red (state b i) R) :
    (∃ l, R = l ·ₗ witness i) ∨ Red (out b (state b i)) R := by
  let d := Head.loop (lam b)
  let a := sub (Head.insert) (lam b)
  let t := witness i
  have tag : Rigid t := rigidLam (rigidSpine _ _)
  have u : WeakHead.Head (state b i) (lam (sub (up (plug d)) a) ·ₗ t) :=
    .left .root
  rcases expose u h with pending | next
  · exact .inl (lastArg _ tag pending)
  have v : WeakHead.Head (lam (sub (up (plug d)) a) ·ₗ t) (out b (state b i)) := by
    unfold out state Head.tagged
    rw [←Head.compose]
    exact .root
  rcases expose v next with pending | done
  · exact .inl (lastArg _ tag pending)
  · exact .inr done

theorem both (h : i ≠ j) (l : Red (state b i) R) (r : Red (state b j) R) :
    Red (out b (state b i)) R ∧ Red (out b (state b j)) R := by
  rcases casesState l with ⟨x,e⟩ | a <;> rcases casesState r with ⟨y,f⟩ | d
  · exact (h (witnessDistinct _ _ (by rw [(app.inj (e.symm.trans f)).2]; exact .refl))).elim
  · obtain ⟨_,g,_⟩ := binder d
    cases e.symm.trans g
  · obtain ⟨_,g,_⟩ := binder a
    cases f.symm.trans g
  · exact ⟨a,d⟩

def Smaller (X Y R : Closed) : Prop :=
  ∃ S, Red X S ∧ Red Y S ∧ nodes S < nodes R

def Shortens (b : Template) : Prop :=
  ∀ X Y : Closed, Fixed (fn b) X → Fixed (fn b) Y →
    ∀ R, Red (out b X) R → Red (out b Y) R → Smaller X Y R

/-- Only pairs of distinct indices need to pass the test. -/
theorem separate (h : i ≠ j)
    (short : ∀ R, Red (out b (state b i)) R → Red (out b (state b j)) R →
      Smaller (state b i) (state b j) R)
    {R : Closed} (l : Red (state b i) R) (r : Red (state b j) R) : False := by
  obtain ⟨u,v⟩ := both h l r
  obtain ⟨_,a,d,k⟩ := short R u v
  exact separate h short a d
termination_by nodes R

theorem infiniteOnStates (e : Beta F (fn b))
    (short : ∀ i j, i ≠ j → ∀ R, Red (out b (state b i)) R →
      Red (out b (state b j)) R → Smaller (state b i) (state b j) R) :
    Infinite F := by
  refine ⟨state b, fun i => (Beta.app e .refl).trans (fixed b i), ?_⟩
  intro i j eq
  by_cases h : i = j
  · exact h
  obtain ⟨_,l,r⟩ := churchRosser.mp eq
  exact (separate h (short i j h) l r).elim

theorem infinite (e : Beta F (fn b)) (h : Shortens b) : Infinite F :=
  infiniteOnStates e (fun i j _ => h _ _ (fixed b i) (fixed b j))

/-- B(X) = λz.z X preserves the argument below the binder. -/
def box : Template := var none ·ₗ var (some none)

theorem readBox (h : Red (out box X) R) :
    ∃ S, Red X S ∧ R = lam (var none ·ₗ ren some S) := by
  obtain ⟨c,rfl,q⟩ := binder h
  change Red (var none ·ₗ ren some X) c at q
  obtain ⟨_,p,d⟩ := factor q
  cases p with
  | step k => cases k with | left l => cases l
  | refl =>
    cases d with
    | app l r =>
      cases l
      obtain ⟨_,k,rfl⟩ := unrename X r
      exact ⟨_,k,rfl⟩

theorem boxShortens : Shortens box := by
  intro X Y _ _ R l r
  obtain ⟨a,k,rfl⟩ := readBox l
  obtain ⟨b,t,e⟩ := readBox r
  have eq := (app.inj (lam.inj e)).2
  have g := congrArg (sub (plug ident)) eq
  rw [cancel,cancel] at g
  cases g
  exact ⟨_,k,t,by simp only [nodes,nodesRen]; omega⟩

theorem boxInfinite : Infinite (fn box) := infinite .refl boxShortens

theorem constantFails : ¬ Shortens (var none) := by
  intro h
  have f : Fixed (fn (var none)) ident := Beta.root
  obtain ⟨_,p,_,d⟩ := h ident ident f f ident .refl .refl
  have e : Rigid ident := rigidLam (by intro _ k; cases k; rfl)
  cases e.eq p
  exact (Nat.lt_irrefl _ d)

end FrontierResearch.Shorten
