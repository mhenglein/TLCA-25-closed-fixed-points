# Feedback.lean

Historical Lean input for coordinator/stream-feedback. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.ZeroReturn.Search

/- Does a nonconstant key on a closed family of solutions already
   force infinitely many keys on inputs with no abstraction reduct?
   The general bridge below uses no upper bound on the other rows. -/
namespace FrontierResearch.Feedback
open T Data D Histories Factor
open OpenLabels.Wait (Zero)
local infixl:70 " ⬝ " => T.app
set_option autoImplicit false

def hit (q Y a t : Closed) := Beta (q ⬝ (Y ⬝ t)) a

theorem searchable (q Y a : Closed) : Histories.Search (hit q Y a) :=
  ⟨fun x d => comparison.verify (p (p (p (syntaxOf q) (p (syntaxOf Y) x))
    (syntaxOf a)) d),
    comparison.build.after (.pair (.pair (.pair (.fixed _) (.pair (.fixed _)
      (.left .input))) (.fixed _)) (.right .input)),fun _ => comparison.correct _ _⟩

variable {q Y a b : Closed}

def Varies (q Y : Closed) :=
  ∃ u v : Closed, ¬ Beta (q ⬝ (Y ⬝ u)) (q ⬝ (Y ⬝ v))

theorem missOne (h : Varies q Y) (k : Closed) :
    ZeroReturn.Search.Avoid (hit q Y k) := by
  obtain ⟨u,v,ne⟩ := h
  by_cases e : Beta (q ⬝ (Y ⬝ u)) k
  · apply ZeroReturn.Search.avoidable (searchable q Y k) v
    intro x g r
    exact ne ((e.trans (Beta.symm r)).trans (.app .refl (.app .refl g)))
  · apply ZeroReturn.Search.avoidable (searchable q Y k) u
    intro x g r
    exact e ((Beta.app .refl (.app .refl g.symm)).trans r)

def Fresh (q Y : Closed) (l : List Closed) (t : Closed) :=
  Zero t ∧ ¬ ∃ k ∈ l, hit q Y k t

theorem outside (h : Varies q Y) (l : List Closed) :
    ∃ t, Fresh q Y l t :=
  ZeroReturn.Search.zeroMiss (ZeroReturn.Search.finite (Tst := hit q Y)
    l (fun k _ => missOne h k))

noncomputable def avoid (h : Varies q Y) (l : List Closed) :=
  Classical.choose (outside h l)

noncomputable def older (h : Varies q Y) (l : List Closed) : Nat → List Closed
  | 0 => l
  | i + 1 => (q ⬝ (Y ⬝ avoid h (older h l i))) :: older h l i

noncomputable def tags (h : Varies q Y) (l : List Closed) (i : Nat) :=
  avoid h (older h l i)

theorem fresh (h : Varies q Y) (l : List Closed) (i : Nat) :
    Fresh q Y (older h l i) (tags h l i) :=
  Classical.choose_spec (outside h _)

theorem keeps (h : Varies q Y) (l : List Closed) {i j : Nat} (le : i ≤ j) :
    ∀ x ∈ older h l i, x ∈ older h l j := by
  induction le with
  | refl => exact fun _ e => e
  | step _ ih => exact fun x e => List.mem_cons_of_mem _ (ih x e)

theorem later (h : Varies q Y) (l : List Closed) {i j : Nat} (lt : i < j) :
    ¬ Beta (q ⬝ (Y ⬝ tags h l j)) (q ⬝ (Y ⬝ tags h l i)) := by
  intro e
  exact (fresh h l j).2 ⟨_,keeps h l (i := i+1) lt _ (List.mem_cons_self ..),e⟩

def Many (q Y : Closed) :=
  ∀ l : List Closed, ∃ t : Nat → Closed,
    (∀ i, Zero (t i)) ∧ (∀ i a, a ∈ l → ¬ hit q Y a (t i)) ∧
    ∀ i j, Beta (q ⬝ (Y ⬝ t i)) (q ⬝ (Y ⬝ t j)) → i = j

theorem many (h : Varies q Y) : Many q Y := by
  intro l
  refine ⟨tags h l, fun i => (fresh h l i).1,?_,?_⟩
  · intro i a mem e
    exact (fresh h l i).2 ⟨a, keeps h l (Nat.zero_le i) a mem,e⟩
  · intro i j e
    rcases Nat.lt_trichotomy i j with u|u|u
    · exact False.elim (later h l u e.symm)
    · exact u
    · exact False.elim (later h l u e)

theorem infinite {G : Closed} (f : ∀ t, Fixed G (Y ⬝ t)) (h : Many q Y) :
    Infinite G := by
  obtain ⟨t,_,_,sep⟩ := h []
  exact ⟨fun i => Y ⬝ t i, fun _ => f _,fun i j e => sep i j (.app .refl e)⟩

def drive (Z q : Closed) : Closed :=
  lam (lam (ren some (ren some Z) ⬝ var none ⬝
    (ren some (ren some q) ⬝ (var (some none) ⬝ var none))))

def loop (Z q : Closed) := point (drive Z q)

theorem lift2 (X y : Closed) :
    sub (up (plug y)) (ren some (ren some X)) = ren some X := by
  rw [subRen]
  exact (renSub (ren some X) (plug y) some).symm.trans
    (congrArg (ren some) (cancel X y))

theorem unfoldLoop (Z q t : Closed) :
    Beta (loop Z q ⬝ t) (Z ⬝ t ⬝ (q ⬝ (loop Z q ⬝ t))) := by
  apply Beta.trans (Beta.app (Beta.symm (pointFixed (drive Z q))) .refl)
  unfold drive
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, lift2, up, plug]
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact .refl

structure Setup (G F q Z : Closed) : Prop where
  diag : ∀ x : Closed, Beta (G ⬝ x) (F ⬝ (q ⬝ x) ⬝ x)
  rows : ∀ t c : Closed, Fixed (F ⬝ c) (Z ⬝ t ⬝ c)

variable {G F Z K slow fast : Closed}

theorem Setup.all (s : Setup G F q Z) (t : Closed) :
    Fixed G (loop Z q ⬝ t) := by
  have r := unfoldLoop Z q t
  exact (s.diag _).trans ((Beta.app .refl r).trans ((s.rows _ _).trans r.symm))

theorem Setup.escape (s : Setup G F q Z)
    (trigger : ∀ x : Closed, Beta x (Z ⬝ slow ⬝ (q ⬝ x)) → Beta (q ⬝ x) K)
    (exclude : ¬ Beta (q ⬝ (Z ⬝ fast ⬝ K)) K) :
    Many q (loop Z q) ∧ Infinite G := by
  have h := trigger _ (unfoldLoop Z q slow)
  have v : Varies q (loop Z q) := by
    refine ⟨fast,slow,fun eq => ?_⟩
    have e := eq.trans h
    have u := (unfoldLoop Z q fast).trans (.app .refl e)
    exact exclude ((Beta.app .refl u.symm).trans e)
  exact ⟨many v, infinite s.all (many v)⟩

/- Any finite answer forces an anchor solution common to all the
   tag values in this definable family, on one and the same row. -/
theorem Setup.anchor (s : Setup G F q Z) (fin : ¬ Infinite G) :
    ∃ x : Closed, Fixed G x ∧ ∀ t : Closed, Beta x (Z ⬝ t ⬝ (q ⬝ x)) := by
  let I : Closed := lam (var none)
  have const : ∀ t : Closed, Beta (loop Z q ⬝ I) (loop Z q ⬝ t) := by
    intro t
    apply Classical.byContradiction
    intro ne
    have h : Varies I (loop Z q) := by
      refine ⟨I,t,fun e => ?_⟩
      exact ne ((show Beta (I ⬝ (loop Z q ⬝ I)) (loop Z q ⬝ I) from
        Beta.root).symm.trans (e.trans Beta.root))
    exact fin (infinite s.all (many h))
  refine ⟨_,s.all I, fun t => ?_⟩
  exact (const t).trans ((unfoldLoop Z q t).trans
    (.app .refl (.app .refl (const t).symm)))

#print axioms Setup.escape
#print axioms Setup.anchor
end FrontierResearch.Feedback

```
