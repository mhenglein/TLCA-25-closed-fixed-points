# Fibres.lean

Historical Lean input for related/parent-hom. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Histories
import FrontierResearch.Interpret
import FrontierResearch.Links

/- Can a single closed map have an embedded copy of all closed
   beta classes in every occupied fibre of every stronger theory?
   Build the actual enumerator. No fresh constants or axioms. -/
namespace FrontierResearch.Fibres
open T Data D E Histories
open Injective (box boxCongr subBox project)
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
variable {x y t s u v a b r₀ : Closed} {w : Nat → Closed} {g h : E}

def pair : Closed := lam (lam (box (var (some none)) (var none)))
theorem pairApply (x y : Closed) : Beta (pair ·ₗ x ·ₗ y) (box x y) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  rw [subBox,subBox]
  change Beta (box (sub (plug y) (ren some x)) y) _
  rw [cancel]
  exact .refl

def bp (g h : E) := c pair ⬝ g ⬝ h
theorem bpv (l : Beta (value w g) x) (q : Beta (value w h) y) :
    Beta (value w (bp g h)) (box x y) :=
  (Beta.app (Beta.app .refl l) q).trans (pairApply _ _)

def wrap (u v x t : Closed) := box (box u v) (box x t)
def raw (i : D) := Interpret.term (l i)
def label (i : D) := Interpret.term (l (r i))
def stop (i : D) := Interpret.term (r (r i))
def flag (i : D) := wrap (raw i) (raw i) (label i) (stop i)

def readSlot (g : E) := c Interpret.read ⬝ g
theorem readAt {i : D} (h : Beta (value w g) (lit i)) :
    Beta (value w (readSlot g)) (Interpret.term i) :=
  (Beta.app .refl h).trans (Interpret.readSound _)

def branch (G : Closed) :=
  let d := c G ⬝ second (E.v 0)
  let a := readSlot (first d)
  let x := readSlot (first (second d))
  let t := readSlot (second (second d))
  test (first (E.v 0)) ⬝ bp (bp a a) (bp x t) ⬝ t

def code (k : Nat) := listing.decode (listing.word k)
def Prints (m : Stages.Data) :=
  ∀ k, Beta (Stages.entry m k) (flag (code k)) ∧
       Beta (Stages.twice m k) (stop (code k))

theorem built : ∃ m, Prints m := by
  obtain ⟨G,read⟩ := buildSound listing.decodeBuild
  obtain ⟨s,g⟩ := buildSound (Build.pair (.fixed z) (listing.nextBuild.after (.right .input)))
  obtain ⟨f,h⟩ := buildSound (Build.pair (.fixed (p z z)) (.right .input))
  let m : Stages.Data := ⟨fn (branch G),s,f,lit (p z (listing.word 0))⟩
  have index (i : Nat) : Beta (Stages.index m i) (lit (p z (listing.word i))) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      rw [listing.step i]
      exact (Beta.app (Beta.refl (m := s)) ih).trans (g _)
  refine ⟨m,fun k => ?_⟩
  have e : Beta (m.d ·ₗ Stages.index m k) (lit (p (p z z) (listing.word k))) :=
    (Beta.app .refl (index k)).trans (h _)
  constructor
  · apply (use1 _ _).trans
    have e₀ : Beta (value (consEnv (Stages.index m k) base) (E.v 0))
        (lit (p z (listing.word k))) := index k
    unfold branch
    dsimp only
    apply (chooseZ (firstValue e₀) _ _).trans
    have b := compute read (secondValue e₀)
    have p₀ := readAt (firstValue b)
    exact bpv (bpv p₀ p₀) (bpv (readAt (firstValue (secondValue b)))
      (readAt (secondValue (secondValue b))))
  · apply (use1 _ _).trans
    have e₁ : Beta (value (consEnv (m.d ·ₗ Stages.index m k) base) (E.v 0))
        (lit (p (p z z) (listing.word k))) := e
    unfold branch
    dsimp only
    apply (chooseP (firstValue e₁) _ _).trans
    exact readAt (secondValue (secondValue (compute read (secondValue e₁))))

/- A finite path of head removals. It may never terminate for arbitrary t.
   We use it only to detect ending at a specified unequal pair. -/
inductive Finishes (r₀ : Closed) : Closed → Prop where
  | halt {t : Closed} (e : Beta t r₀) : Finishes r₀ t
  | cut {t a x s : Closed} (e : Beta t (wrap a a x s))
      (d : Finishes r₀ s) : Finishes r₀ t

theorem Finishes.pull (e : Beta t s) (h : Finishes r₀ s) : Finishes r₀ t := by
  cases h with
  | halt q => exact .halt (e.trans q)
  | cut q r => exact .cut (e.trans q) r

theorem move (e : Beta t s) : Finishes r₀ t ↔ Finishes r₀ s :=
  ⟨Finishes.pull e.symm, Finishes.pull e⟩

theorem unequal (ne : ¬ Beta u v)
    (e : Beta (wrap u v x t) (wrap a a y s)) : False :=
  let h := project (project e).1
  ne (h.1.trans h.2.symm)

theorem readEnd (ne : ¬ Beta u v) (d : Finishes r₀ (wrap u v x t)) :
    Beta (wrap u v x t) r₀ := by
  cases d with
  | halt h => exact h
  | cut h _ => exact (unequal ne h).elim

theorem strip (ne : ¬ Beta u v) :
    Finishes (wrap u v x t) (wrap a a y s) ↔ Finishes (wrap u v x t) s := by
  constructor
  · intro h
    cases h with
    | halt e => exact (unequal ne e.symm).elim
    | cut e d => exact .pull (project (project e).2).2 d
  · exact .cut .refl

variable {m : Stages.Data}
theorem detects (p₀ : Prints m) (ne : ¬ Beta u v)
    (e : Beta (Stages.classifier m ·ₗ wrap u v x t) (Stages.classifier m ·ₗ wrap a b y s))
    (ne' : ¬ Beta a b) :
    (Beta u a ∧ Beta v b) ∧ (Beta x y ∧ Beta t s) := by
  let ends := Finishes (wrap u v x t)
  have f : ends (wrap u v x t) ↔ ends (wrap a b y s) := by
    refine Links.least (D := fun i j => ends i ↔ ends j)
      (fun h => move h) Iff.symm Iff.trans (fun k => ?_) e
    obtain ⟨l,r⟩ := p₀ k
    exact (move l).trans ((strip ne).trans (move r.symm))
  have g := (readEnd ne' (f.mp (.halt .refl))).symm
  exact ⟨project (project g).1,project (project g).2⟩

theorem diagonal (p₀ : Prints m) (u x t : Closed) :
    Beta (Stages.classifier m ·ₗ wrap u u x t) (Stages.classifier m ·ₗ t) := by
  obtain ⟨i,hi⟩ := Interpret.covers u
  obtain ⟨j,hj⟩ := Interpret.covers x
  obtain ⟨k,hk⟩ := Interpret.covers t
  obtain ⟨d,w⟩ := listing.covers (p i (p j k))
  obtain ⟨l,r⟩ := p₀ d
  rw [code,w] at l r
  exact (Beta.app .refl (l.trans (boxCongr (boxCongr hi hi) (boxCongr hj hk))).symm).trans
    ((Links.realize m d).trans (Beta.app .refl (r.trans hk)))

/- An applicative congruence extending beta on ordinary closed terms.
   The same J and the same map at each pair work for every theory. -/
structure Theory (R : Closed → Closed → Prop) : Prop where
  beta : ∀ {i j : Closed}, Beta i j → R i j
  flip : ∀ {i j : Closed}, R i j → R j i
  step : ∀ {i j k : Closed}, R i j → R j k → R i k
  app : ∀ {i j k l : Closed}, R i j → R k l → R (i ·ₗ k) (j ·ₗ l)

variable {R : Closed → Closed → Prop}
theorem Theory.id (r : Theory R) (t : Closed) : R t t := r.beta .refl

theorem Theory.pair (r : Theory R) (a : R u v) (b : R x y) :
    R (box u x) (box v y) :=
  r.step (r.beta (pairApply _ _).symm)
    (r.step (r.app (r.app (r.id _) a) b) (r.beta (pairApply _ _)))

def mark (J u v t : Closed) :=
  fn (c J ⬝ bp (bp (c u) (c v)) (bp (E.v 0) (c t)))

theorem marked (J u v t x : Closed) :
    Beta (mark J u v t ·ₗ x) (J ·ₗ wrap u v x t) := by
  apply (use1 _ _).trans
  exact Beta.app .refl (bpv (bpv .refl .refl) (bpv .refl .refl))

def Injects (P : Closed) := ∀ i j : Closed, Beta (P ·ₗ i) (P ·ₗ j) → Beta i j
theorem everywhere : ∃ J : Closed, ∀ u v t : Closed, ¬ Beta u v →
    Injects (mark J u v t) ∧
    ∀ R, Theory R → R u v → ∀ x, R (mark J u v t ·ₗ x) (J ·ₗ t) := by
  obtain ⟨m,p₀⟩ := built
  refine ⟨Stages.classifier m, fun u v t ne => ⟨?_,?_⟩⟩
  · intro i j h
    exact (detects p₀ ne
      ((marked _ _ _ _ _).symm.trans (h.trans (marked _ _ _ _ _))) ne).2.1
  · intro R r e x
    exact r.step (r.beta (marked _ _ _ _ _))
      (r.step (r.app (r.id _) (r.pair (r.pair e (r.id _)) (r.id _)))
        (r.beta (diagonal p₀ v x t)))

def Gather (T J : Closed) := fn (c T ⬝ (c J ⬝ E.v 0))
theorem gather (T J x : Closed) : Beta (Gather T J ·ₗ x) (T ·ₗ (J ·ₗ x)) :=
  use1 _ _

/- Separate even with choices of a different observer on every input.
   The existence of such T for the intended observers is not assumed
   by the preceding unconditional theorem. -/
def Protects (H : Closed → Prop) (T : Closed) :=
  ∀ L M i j, H L → H M → Beta (L ·ₗ (T ·ₗ i)) (M ·ₗ (T ·ₗ j)) → Beta i j

theorem robust {H : Closed → Prop} {T : Closed} (sep : Protects H T) :
    ∃ B : Closed, ∀ u v t : Closed, ¬ Beta u v → ∃ Q : Closed,
      Protects H Q ∧
      ∀ R, Theory R → R u v → ∀ x, R (Q ·ₗ x) (B ·ₗ t) := by
  obtain ⟨J,g⟩ := everywhere
  refine ⟨Gather T J,fun u v t ne => ⟨Gather T (mark J u v t),?_,?_⟩⟩
  · intro L M i j l m e
    exact (g _ _ _ ne).1 _ _ (sep L M _ _ l m
      ((Beta.app .refl (gather _ _ _).symm).trans
        (e.trans (Beta.app .refl (gather _ _ _)))))
  · intro R r e x
    exact r.step (r.beta (gather _ _ _)) (r.step
      (r.app (r.id _) ((g u v t ne).2 R r e x)) (r.beta (gather _ _ _).symm))

theorem beyond {H : Closed → Prop} {Q : Closed} (sep : Protects H Q) (lst : List Closed) :
    ∃ k : Nat, ∀ n : Nat, k ≤ n → ∀ L, H L → ∀ y ∈ lst, ¬ Beta (L ·ₗ (Q ·ₗ witness n)) y := by
  induction lst with
  | nil => exact ⟨0,fun _ _ _ _ _ h => by cases h⟩
  | cons y ys ih =>
    obtain ⟨k,g⟩ := ih
    by_cases q : ∃ n : Nat, ∃ L, H L ∧ Beta (L ·ₗ (Q ·ₗ witness n)) y
    · obtain ⟨i,M,m,e⟩ := q
      refine ⟨max k (i+1),?_⟩
      intro n hn L l z hz t
      rcases List.mem_cons.mp hz with rfl | hz
      · have d := witnessDistinct n i (sep L M _ _ l m (t.trans e.symm))
        omega
      · exact g n (by omega) L l z hz t
    · refine ⟨k,?_⟩
      intro n hn L l z hz t
      rcases List.mem_cons.mp hz with rfl | hz
      · exact q ⟨n,L,l,t⟩
      · exact g n hn L l z hz t

theorem noMenu {H : Closed → Prop} {T : Closed} (sep : Protects H T) :
    ∃ B : Closed, ∀ R, Theory R → (∃ u v, R u v ∧ ¬ Beta u v) →
      ∀ t : Closed, ∀ lst : List Closed, ∃ x, R x (B ·ₗ t) ∧
        ∀ L, H L → ∀ y ∈ lst, ¬ Beta (L ·ₗ x) y := by
  obtain ⟨B,h⟩ := robust sep
  refine ⟨B,?_⟩
  rintro R r ⟨u,v,e,ne⟩ t lst
  obtain ⟨Q,p,g⟩ := h u v t ne
  obtain ⟨k,d⟩ := beyond p lst
  exact ⟨_,g R r e (witness k),d k (Nat.le_refl _)⟩

#print axioms everywhere
#print axioms robust
#print axioms noMenu
end FrontierResearch.Fibres

```
