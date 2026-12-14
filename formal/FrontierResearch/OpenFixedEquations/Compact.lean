import FrontierResearch.OpenFixedEquations.Section

/-! A single inner inverse gives a return on the whole image.
Two local tests suffice, and no single raw name ever suffices to refute it. -/
namespace FrontierResearch.OpenFixedEquations.Compact
open T Factor BohmSeed Bohm Probes Engine Image Section
set_option autoImplicit false
variable {p : Key}
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open UniformViews.Spine (pad)
variable {K : Closed}

def compose (H K : Closed) : Closed :=
  lam (closedIn H ·ₗ (closedIn K ·ₗ var none))

def project (p : Key) (K : Closed) : Closed :=
  lam (lam (var (some none) ·ₗ (closedIn K ·ₗ solve p (var none))))

theorem reduction (p : Key) (K H : Closed) :
    Beta (project p K ·ₗ H)
      (lam (closedIn H ·ₗ (closedIn K ·ₗ solve p (var none)))) := by
  apply Beta.trans .root
  simp only [sub,solveSub,up,plug,closedSub]
  have e : ren some H = (closedIn H : T (Option Empty)) := by
    rw [closedIn]; congr 1; funext x; cases x
  rw [e]; exact .refl

theorem lands (p : Key) (K H : Closed) : In p (project p K ·ₗ H) := by
  refine ⟨compose H K, (reduction _ _ _).trans ?_⟩
  apply Beta.lam
  apply Beta.symm
  apply (Section.abs _ _).trans
  rw [sub,sub,closedSub,closedSub]; exact .refl

theorem holds (h : Inner p K) (H : Closed) : Fixed (project p K) (item p H) := by
  apply (reduction _ _ _).trans
  apply Beta.lam
  exact (applyItem _ _ _).trans (.app .refl (h _ (fixes p (var none))))

theorem build (h : Inner p K) : Return p (project p K) := by
  apply full.mpr
  exact fun H => ⟨lands _ _ _,holds h H⟩

def Two (p : Key) :=
  ∃ R, Hit p R omegaTerm ∧ Hit p R (pad omegaTerm 2)

theorem twoIff : Two p ↔ ∃ K, Inner p K := by
  constructor
  · rintro ⟨_,a,b⟩
    exact Section.pair a b
  rintro ⟨_,p⟩
  exact ⟨_,full.mp (build p) _,full.mp (build p) _⟩

theorem compact : Two p ↔ ∃ R, Return p R :=
  ⟨fun h => (twoIff.mp h).elim fun _ p => ⟨_,build p⟩,
    fun ⟨_,r⟩ => ⟨_,full.mp r _,full.mp r _⟩⟩

theorem singletonTest (p : Key) (H : Closed) : Hit p (const (item p H)) H :=
  ⟨⟨_,constApply _ _⟩,constApply _ _⟩

theorem localIff : (∀ l : List Closed, ∃ R, ∀ h ∈ l, Hit p R h) ↔ Two p := by
  constructor
  · intro g
    obtain ⟨R,v⟩ := g [omegaTerm,pad omegaTerm 2]
    exact ⟨_,v _ List.mem_cons_self,v _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  intro q l
  obtain ⟨R,h⟩ := compact.mp q
  exact ⟨R,fun _ _ => full.mp h _⟩

theorem fixed (h : Implements p F) (x : Closed) : Fixed F (solve p x) := by
  have e := (h (solve p x)).symm.trans (fixes _ _)
  rw [closedSelf] at e; exact e

def picker (p : Key) : Closed := lam (solve p (var none))

theorem applyPicker (p : Key) (x : T A) : Beta (closedIn (picker p) ·ₗ x) (solve p x) := by
  apply (Section.abs _ _).trans
  rw [solveSub]; exact .refl

theorem pick (p : Key) (x : Closed) : Beta (picker p ·ₗ x) (solve p x) := by
  have g := applyPicker p x
  rw [closedSelf] at g
  exact g

theorem same (u : Implements p F) (h : ¬ Infinite F) (t v : Closed) :
    Beta (solve p t) (solve p v) := by
  have f (x : Closed) := stable (pick p x).symm (fixed u x)
  obtain ⟨z,a⟩ := Flexible.finite h
  exact (pick p t).symm.trans (((a _ _ (f z) (f t)).symm.trans
    (a _ _ (f z) (f v))).trans (pick p v))

theorem onFixed (u : Implements p F) (h : Inner p K) (f : Fixed F X) :
    Beta (solve p (K ·ₗ X)) X := by
  have v := u X
  rw [closedSelf] at v
  have e := h X (v.trans f)
  rw [closedSelf] at e; exact e

theorem count (u : Implements p F) (v : Two p) : Unique F ∨ Infinite F := by
  apply Classical.or_iff_not_imp_right.mpr
  intro k
  obtain ⟨K,h⟩ := twoIff.mp v
  refine ⟨point F,pointFixed _,fun Y g => ?_⟩
  exact (onFixed u h g).symm.trans ((same u k _ _).trans (onFixed u h (pointFixed _)))

theorem noPair (u : Implements p F) (k : ¬ Infinite F)
    (f : Fixed F X) (g : Fixed F Y) (d : ¬ Beta X Y) : ¬ Two p := by
  intro t
  obtain ⟨_,_,m⟩ := (count u t).resolve_right k
  exact d ((m X f).trans (m Y g).symm)

end FrontierResearch.OpenFixedEquations.Compact
