# Orbit.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Count closed beta classes on a finite family of arbitrary twists.
   The only upper hypothesis is on the actions at *actual* fixed terms.
   In particular the supplied family need not be a faithful group action. -/
namespace FrontierResearch.OrbitCount
open T
noncomputable section
open Classical

def applyAfter (f h : Closed) : Closed :=
  lam (app (ren some h) (app (ren some f) (var none)))
theorem applies (f h x : Closed) :
    Beta (app (applyAfter f h) x) (app h (app f x)) := by
  apply Beta.trans .root
  simp only [sub,plug,cancel]
  exact .refl
def hit (f h x : Closed) := Beta (app h (app f x)) x
theorem hitIff (f h x : Closed) : hit f h x ↔ Fixed (applyAfter f h) x :=
  ⟨fun q => (applies f h x).trans q,fun q => (applies f h x).symm.trans q⟩
theorem change (f h : Closed) {x y : Closed} (q : Beta x y) (a : hit f h x) :
    hit f h y := (.app .refl (.app .refl q.symm) : Beta _ _).trans (a.trans q)
theorem present (f h : Closed) : ∃ x, hit f h x :=
  ⟨_,(hitIff f h _).2 (pointFixed _)⟩

def val (P : Prop) : Nat := if P then 1 else 0
theorem yes {P : Prop} (p : P) : val P = 1 := if_pos p
theorem no {P : Prop} (p : ¬P) : val P = 0 := if_neg p

def total {α : Type 1} (l : List α) (f : α → Nat) := (l.map f).sum
theorem t_nil {α : Type 1} (f : α → Nat) : total [] f = 0 := rfl
theorem t_cons {α : Type 1} (f : α → Nat) (a : α) (l : List α) :
    total (a::l) f = f a + total l f := by simp only [total,List.map_cons,List.sum_cons]
theorem t_add {α : Type 1} (f g : α → Nat) (l : List α) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [t_cons,ih]; omega
theorem t_zero {α : Type 1} (l : List α) : total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [t_cons,ih]
theorem t_flip {α β : Type 1} (p : List α) (q : List β) (f : α → β → Nat) :
    total p (fun a => total q (f a)) = total q (fun b => total p (fun a => f a b)) := by
  induction p with
  | nil => simp only [t_nil,t_zero]
  | cons _ _ ih => rw [t_cons,ih]; simp only [t_cons,t_add]
theorem t_mono {α : Type 1} {p q : α → Nat} {s : List α} (g : ∀ a ∈ s, p a ≤ q a) :
    total s p ≤ total s q := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons a s ih =>
    rw [t_cons,t_cons]
    exact Nat.add_le_add (g a (by simp)) (ih (fun b j => g b (by simp [j])))
theorem t_one {α : Type 1} (s : List α) : total s (fun _ => 1) = s.length := by
  induction s with
  | nil => rfl
  | cons _ _ ih => rw [t_cons,ih,List.length_cons,Nat.add_comm]
theorem t_strict {α : Type 1} {p : α → Nat} {s : List α} (g : ∀ a ∈ s, 1 ≤ p a)
    {a : α} (h : a ∈ s) (j : 1 < p a) :
    s.length < total s p := by
  induction s with
  | nil => cases h
  | cons b s ih =>
    rw [t_cons,List.length_cons]
    have r : ∀ t ∈ s, 1 ≤ p t := fun t i => g t (by simp [i])
    rcases List.mem_cons.mp h with e|m
    · have h' := t_mono (p := fun _ => 1) r
      rw [t_one] at h'
      subst a; omega
    · have := ih r m
      have := g b (by simp)
      omega
#print axioms t_flip
#print axioms t_strict


def Separate (L : List Closed) := L.Pairwise (fun a b => ¬ Beta a b)
def Includes (L : List Closed) (v : Closed) := ∃ x ∈ L, Beta v x
variable {L C : List Closed} {x y f u g : Closed}

theorem contains {P : Closed → Prop} (m : x ∈ L) (q : P x) :
    1 ≤ total L (fun t => val (P t)) := by
  induction L with
  | nil => cases m
  | cons h s ih =>
    rw [t_cons]
    rcases List.mem_cons.mp m with e|m
    · subst h; rw [yes q]; omega
    · have := ih m; omega

theorem noneHit {P : Closed → Prop} (q : ∀ t ∈ L, ¬ P t) :
    total L (fun t => val (P t)) = 0 := by
  induction L with
  | nil => rfl
  | cons h s ih =>
    rw [t_cons,no (q h (by simp)),ih (fun t i => q _ (by simp [i]))]
theorem oneAtMost (r : Separate C) (y : Closed) :
    total C (fun t => val (Beta y t)) ≤ 1 := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons h l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp r
    rw [t_cons]
    by_cases q : Beta y h
    · rw [yes q,noneHit (P := Beta y) (fun t i j => a t i (q.symm.trans j))]
      omega
    · rw [no q,Nat.zero_add]
      exact ih b

theorem twoHits {P : Closed → Prop} (q : x ∈ C) (r : y ∈ C)
    (s : ¬ Beta x y) (g : P x) (h : P y) :
    1 < total C (fun t => val (P t)) := by
  induction C with
  | nil => cases q
  | cons t C ih =>
    rw [t_cons]
    rcases List.mem_cons.mp q with e|qx
    · subst t
      rcases List.mem_cons.mp r with e|r
      · subst y; exact False.elim (s .refl)
      · rw [yes g]; have := contains (P:=P) r h; omega
    · rcases List.mem_cons.mp r with e|r
      · subst t
        rw [yes h]; have := contains (P:=P) qx g; omega
      · have := ih qx r; omega

def Live (f : Closed) (L : List Closed) (a : Closed) := ∃ h ∈ L, hit f h a
theorem chooseSet (c : List Closed) (e : Separate c) (v : ∀ t ∈ c, Live f L t)
    (r : List Closed) (p : ∀ t ∈ r, t ∈ L) :
    ∃ B, Separate B ∧ (∀ t ∈ B, Live f L t) ∧ (∀ t ∈ c, t ∈ B) ∧
        ∀ h ∈ r, ∃ t ∈ B, hit f h t := by
  induction r generalizing c with
  | nil => exact ⟨c,e,v,fun _ i => i,fun _ i => nomatch i⟩
  | cons h s ih =>
    have p' : ∀ t ∈ s, t ∈ L := fun t i => p _ (by simp [i])
    obtain ⟨x,a⟩ := present f h
    by_cases b : Includes c x
    · obtain ⟨t,i,q⟩ := b
      obtain ⟨B,l,r,m,n⟩ := ih c e v p'
      refine ⟨_,l,r,m,?_⟩
      intro g j
      rcases List.mem_cons.mp j with e'|j
      · subst g; exact ⟨t,m t i,change _ _ q a⟩
      · exact n _ j
    · have ec : Separate (x::c) := by
        apply List.pairwise_cons.mpr
        exact ⟨fun y j k => b ⟨y,j,k⟩,e⟩
      have vc : ∀ t ∈ x::c, Live f L t := by
        intro t j
        rcases List.mem_cons.mp j with rfl|j
        · exact ⟨_,p h (by simp),a⟩
        · exact v t j
      obtain ⟨B,l,r,m,n⟩ := ih (x::c) ec vc p'
      refine ⟨_,l,r,fun t i => m t (by simp [i]),?_⟩
      intro g j
      rcases List.mem_cons.mp j with e'|j
      · subst g; exact ⟨x,m x (by simp),a⟩
      · exact n _ j
#print axioms chooseSet


def votes (f : Closed) (L : List Closed) (x y : Closed) :=
  total L (fun h => val (Beta (app h (app f x)) y))
def Budget (f : Closed) (L R : List Closed) :=
  ∀ x, Live f L x → votes f L x x ≤ total R (fun y => votes f L y x)
theorem package {R : List Closed} (q : Budget f L R) (r : Separate C)
    (w : ∀ t ∈ C, Live f L t) :
    total L (fun g => total C (fun t => val (hit f g t))) ≤ R.length * L.length := by
  rw [t_flip L C (fun g t => val (hit f g t))]
  change total C (fun t => votes f L t t) ≤ _
  refine Nat.le_trans (t_mono (q:=fun t => total R (fun y => votes f L y t))
    (fun t i => q t (w t i))) ?_
  rw [t_flip C R (fun t y => votes f L y t)]
  clear q
  induction R with
  | nil => rw [t_nil,List.length_nil,Nat.zero_mul]; exact Nat.le_refl _
  | cons y R ih =>
    rw [t_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (R.length * L.length)]
    apply Nat.add_le_add _ ih
    unfold votes
    rw [t_flip C L (fun t g => val (Beta (app g (app f y)) t))]
    exact Nat.le_trans (t_mono (q:=fun _ => 1) (fun _ _ => oneAtMost r _))
      (Nat.le_of_eq (t_one _))
theorem uniform (q : Budget f L [u]) (e : g ∈ L) :
    Unique (applyAfter f g) := by
  obtain ⟨x,h⟩ := present f g
  refine ⟨x,(hitIff f g x).1 h,?_⟩
  intro y j
  have yj := (hitIff f g y).2 j
  apply Classical.byContradiction
  intro miss
  have sep : Separate [y,x] := by simp [Separate,miss]
  have hits : ∀ t ∈ [y,x], Live f L t := by
    intro t ht
    rcases (show t = y ∨ t = x by simpa using ht) with rfl|rfl
    · exact ⟨g,e,yj⟩
    · exact ⟨g,e,h⟩
  obtain ⟨C,r,w,s,b⟩ := chooseSet [y,x] sep hits L (fun _ i => i)
  have both := twoHits (P:=hit f g) (s y (by simp)) (s x (by simp)) miss yj h
  have lower : ∀ a ∈ L, 1 ≤ total C (fun t => val (hit f a t)) := by
    intro a i
    obtain ⟨t,j,k⟩ := b a i
    exact contains (P:=hit f a) j k
  have smaller := t_strict lower e both
  have larger := package q r w
  simp only [List.length_cons,List.length_nil] at larger
  omega
theorem uniqueBase (q : Budget f L [u]) (e : ident ∈ L) : Unique f := by
  obtain ⟨x,r,t⟩ := uniform q e
  have j (v : Closed) : Beta (app ident v) v := .root
  exact ⟨x,(j _).symm.trans ((hitIff f ident x).2 r),
    fun y a => t y ((hitIff f ident y).1 ((j _).trans a))⟩
#print axioms package
#print axioms uniform
#print axioms uniqueBase


inductive Along (r : Closed → Closed → Prop) : List Closed → List Closed → Prop where
  | nil : Along r [] []
  | cons {x y : Closed} {L R : List Closed} : r x y → Along r L R → Along r (x::L) (y::R)
def Rotate (L : List Closed) (x y : Closed) :=
  ∃ R : List Closed, R.Perm L ∧
    Along (fun i j => Beta (app i x) (app j y)) L R

theorem perms {R : List Closed} (p : R.Perm L) (h : Closed → Nat) :
    total R h = total L h := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [t_cons,t_cons,ih]
  | swap => simp only [t_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem equalRead {R : List Closed} (s : Along
    (fun i j => Beta (app i x) (app j y)) L R) (z : Closed) :
    total L (fun i => val (Beta (app i x) z)) =
    total R (fun j => val (Beta (app j y) z)) := by
  induction s with
  | nil => rfl
  | cons q _ ih =>
    rw [t_cons,t_cons,ih]
    rw [propext (Iff.intro (fun p => q.symm.trans p) (fun p => q.trans p) :
      Beta _ z ↔ Beta _ z)]
theorem orbit (h : ∀ x, Live f L x → Rotate L (app f x) (app f u)) (e : g ∈ L) :
    Unique (applyAfter f g) := by
  apply uniform (u:=u) _ e
  intro x r
  obtain ⟨R,p,s⟩ := h x r
  rw [t_cons,t_nil,Nat.add_zero]
  unfold votes
  exact Nat.le_of_eq ((equalRead s _).trans (perms p _))
#print axioms orbit


/- A quotient assertion suffices even if restricted to the certified cases
   and with just one upper implication on its fixed set. -/
theorem oneProjection {proj step : Closed → Closed}
    (closure : ∀ x, Live f L x → Beta (step (proj (app f x))) (proj (app f x)))
    (only : ∀ y, Beta (step y) y → Beta y (proj (app f u)))
    (kernel : ∀ a b, Beta (proj a) (proj b) → Rotate L a b)
    (e : g ∈ L) : Unique (applyAfter f g) :=
  orbit (u:=u) (fun x i => kernel _ _ (only _ (closure x i))) e

theorem swap (t : Closed) (r : ∀ x, Live f [ident,t] x →
    Beta (app f x) (app f u) ∨ (Beta (app f x) (app t (app f u)) ∧
                               Beta (app t (app f x)) (app f u))) :
    Unique f ∧ Unique (applyAfter f t) := by
  have h : ∀ x, Live f [ident,t] x → Rotate [ident,t] (app f x) (app f u) := by
    intro x g
    have I (p : Closed) : Beta (app ident p) p := .root
    rcases r x g with v|⟨a,b⟩
    · exact ⟨_,List.Perm.refl _,.cons (.app .refl v) (.cons (.app .refl v) .nil)⟩
    · exact ⟨_,List.Perm.swap _ _ [],.cons ((I _).trans a)
          (.cons (b.trans (I _).symm) .nil)⟩
  have h' := orbit h (g:=ident) (by simp)
  have ix (x : Closed) : hit f ident x ↔ Fixed f x := by
    have q : Beta (app ident (app f x)) (app f x) := .root
    exact ⟨fun i => q.symm.trans i,fun i => q.trans i⟩
  obtain ⟨y,e,w⟩ := h'
  exact ⟨⟨y,(ix _).1 ((hitIff _ _ _).2 e),fun z i => w z
    ((hitIff _ _ _).1 ((ix _).2 i))⟩,orbit h (by simp)⟩
#print axioms oneProjection
#print axioms swap
end
end FrontierResearch.OrbitCount


```
