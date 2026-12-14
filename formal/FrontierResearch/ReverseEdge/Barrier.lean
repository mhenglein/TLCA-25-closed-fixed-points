import FrontierResearch.ReverseEdge.Answers

/-! Observations altered by any chain already satisfy the same tag requirements at either endpoint. -/
namespace FrontierResearch.ReverseEdge.Barrier
open T Factor RawChange.Ground Generator FiniteSections Tail FiniteIterates Menu BohmSeed
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
open DeedBox.Redex (Repeated)
variable {l : List Closed}

/-- Agreement on tests at one specified target is an applicative congruence. -/
def Tests (W X Y : Closed) :=
  ∀ H : Closed, Beta (H ·ₗ X) W ↔ Beta (H ·ₗ Y) W

theorem sound (W : Closed) : Theory (Tests W) := by
  constructor
  · intro a b e H
    exact ⟨fun p => (Beta.app .refl e.symm).trans p,fun p => (Beta.app .refl e).trans p⟩
  · exact fun a H => (a H).symm
  · exact fun a b H => (a H).trans (b H)
  · intro a b x y h j k
    constructor
    · intro p
      have z := (h (plugFn k x)).mp ((fnEq _ _ _).trans p)
      have t := (fnEq k x b).symm.trans z
      exact (argEq k b y).symm.trans ((j (plugArg k b)).mp ((argEq _ _ _).trans t))
    · intro p
      have z := (j (plugArg k b)).mpr ((argEq _ _ _).trans p)
      have t := (argEq k b x).symm.trans z
      exact (fnEq k x a).symm.trans ((h (plugFn k x)).mpr ((fnEq _ _ _).trans t))

def Required (l : List Closed) (W : Closed) :=
  Universal W ∧ Results.Allows W l

theorem tagOne (g : SameOn (pad F AllPoints.U) (tag 1 :: l)) : Repeated F 1 := by
  refine ⟨0,by decide,?_⟩
  have e := g _ List.mem_cons_self
  rw [Tag.literal,Tag.literal] at e
  exact e

theorem atEdge (a : Edge l X Y) (d : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) (e : Beta (H ·ₗ X) W) :
    Required l W := by
  obtain ⟨F,_,g,x,y⟩ := a
  have b := Deep.variesOn (once (periodDeep x)) (once (periodDeep y)) d
  have p := Injective.periodicCongr (constApply F AllPoints.U).symm .refl x
  have q := Injective.periodicCongr (constApply F AllPoints.U).symm .refl y
  exact ⟨Deep.allTerms (tagOne g) b (periodDeep x) e,
    Results.fromMenu g (Deep.variesOn (once (periodDeep p)) (once (periodDeep q)) d)
      (periodDeep p) e⟩

theorem protects (m : ¬ Required l W) (e : Gamma l X Y) : Tests W X Y := by
  refine least (sound W) ?_ e
  intro a b h k
  obtain ⟨f,v,g,p,q⟩ := h
  constructor
  · intro u
    apply Classical.byContradiction
    intro d
    exact m (atEdge ⟨f,v,g,p,q⟩ (fun t => d (t.symm.trans u)) u)
  intro u
  apply Classical.byContradiction
  intro d
  exact m (atEdge ⟨f,v,g,q,p⟩ (fun t => d (t.symm.trans u)) u)

theorem observed (h : Gamma l X Y) (v : ¬ Beta (H ·ₗ X) (H ·ₗ Y))
    (b : Beta (H ·ₗ X) W) : Required l W := by
  apply Classical.byContradiction
  intro e
  exact v (b.trans ((protects e h H).mp b).symm)

theorem literal (h : Gamma l X Y) (e : ¬ Beta X Y) (d : Beta X W) :
    Universal W := by
  have v : ¬ Beta (ident ·ₗ X) (ident ·ₗ Y) :=
    fun a => e ((identFixed _).symm.trans (a.trans (identFixed _)))
  exact (observed h v ((identFixed _).trans d)).1

open DeedBox.Redex (Cofinal width)
variable {s : List Nat}

def Repeats (l : List Closed) (s : List Nat) :=
  ∀ F, SameOn (pad F AllPoints.U) (tag 1 :: l) → ∀ i ∈ s, Repeated F i

theorem first (l : List Closed) : Repeats l [0,1] := by
  intro F v i m
  have h := tagOne v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · have e := v _ List.mem_cons_self
    rw [Tag.literal,Tag.literal] at e
    exact ⟨1,by decide,e.symm⟩
  exact h

theorem menu (s : List Nat) : Repeats (s.map tag) s := by
  intro F v i m
  by_cases e : i = 0
  · subst i
    exact first _ _ v 0 List.mem_cons_self
  have u := v _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))
  rw [Tag.literal,Tag.literal] at u
  exact ⟨0,e,u⟩

theorem wide (h : Repeats l s) (a : s.Nodup) (k : Edge l X Y)
    (d : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) (b : Beta (H ·ₗ X) W) :
    ∃ D, Red W D ∧ ∀ V, Red D V → s.length ≤ width V := by
  obtain ⟨F,_,g,x,y⟩ := k
  exact Deep.wide (Deep.variesOn (once (periodDeep x)) (once (periodDeep y)) d)
    (periodDeep x) b a (h F g)

theorem thin (h : Repeats l s) (a : s.Nodup) (u : Cofinal width W k)
    (v : k < s.length) (d : Gamma l X Y) : Tests W X Y := by
  have f {x y H} (e : Edge l x y) (p : Beta (H ·ₗ x) W) : Beta (H ·ₗ y) W := by
    apply Classical.byContradiction
    intro z
    obtain ⟨D,r,t⟩ := wide h a e (fun q => z (q.symm.trans p)) p
    obtain ⟨V,b,m⟩ := u D r
    exact (Nat.not_le_of_lt v) (Nat.le_trans (t V b) m)
  refine least (sound W) ?_ d
  rintro x y ⟨F,w,p,e,b⟩ H
  exact ⟨f ⟨F,w,p,e,b⟩,f ⟨F,w,p,b,e⟩⟩

theorem allThin (u : Cofinal width W k) (d : Common X Y) : Tests W X Y :=
  thin (menu (List.range (k+1))) List.nodup_range u (by simp) (d _)

end FrontierResearch.ReverseEdge.Barrier
