# Prefix.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- §43.4. One stream of choices per infinite continuation.
   Numbers bigger than the short horizon can stand for infinite
   depth when only compatibility inside that horizon is tested. -/
namespace Geometry.Prefix
set_option autoImplicit false

theorem collide {w : Nat} (f : Nat → Nat) (h : ∀ i, i ≤ w → f i < w) :
    ∃ i j, i < j ∧ j ≤ w ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have v : ((List.range (w+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j r s ne e
    have a := List.mem_range.mp r
    have b := List.mem_range.mp s
    by_cases q : i < j
    · exact no ⟨_,_,q,by omega,e⟩
    · exact no ⟨j,i,by omega,by omega,e.symm⟩
  have u : (List.range (w+1)).map f ⊆ List.range w := by
    intro i e
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp e
    exact List.mem_range.mpr (h j (by have a := List.mem_range.mp k; omega))
  have p := v.length_le_of_subset u
  rw [List.length_map,List.length_range,List.length_range] at p
  omega

variable {A : Type}

structure Table (A : Type) where
  t : Nat
  w : Nat
  pos : 0 < t
  count : 0 < w
  accept : Nat → A → Prop
  branch : ∀ q : Nat, ∃ k < t, ∀ a : A, ∃ y, accept ((q+k)%t) y ∧ y ≠ a
  size : Nat → Nat
  word : Nat → Nat → A
  depth : Nat → Nat
  h : Nat
  weight : ∀ j, j < w → size j ≤ w*t → h ≤ depth j

variable (b : Table A)
def valid (q : Nat) (x : Nat → A) := ∀ n : Nat, b.accept ((q+n)%b.t) (x n)
def matchesAt (x : Nat → A) (j r : Nat) :=
  ∀ n, n < r → n < b.size j → b.word j n = x n
def covered (q : Nat) := ∀ x, valid b q x →
  ∃ j, j < b.w ∧ matchesAt b x j (b.w*b.t)
def jump (x : Nat → A) (j : Nat) :=
  j < b.w ∧ b.size j ≤ b.w*b.t ∧ ∀ n, n < b.size j → b.word j n = x n

variable {q : Nat} {x : Nat → A}
theorem twig (v : valid b q x) (cov : covered b q) :
    ∃ j, jump b x j := by
  have step : ∀ i : Nat, ∃ k : Nat, i*b.t ≤ k ∧ k < (i+1)*b.t ∧
      ∃ y, valid b q y ∧ y k ≠ x k ∧ ∀ n, n < k → y n = x n := by
    intro i
    obtain ⟨u,hu,r⟩ := b.branch (q+i*b.t)
    let k := i*b.t + u
    obtain ⟨a,m,e⟩ := r (x k)
    refine ⟨k,by unfold k; omega,by rw [Nat.succ_mul]; unfold k; omega,
      fun n => if n = k then a else x n,?_,by simpa using e,?_⟩
    · intro n
      by_cases z : n = k
      · subst n
        simp only [↓reduceIte]
        exact (by rw [Nat.add_assoc] at m; exact m)
      · simpa [z] using v n
    · intro n t
      simp [show n ≠ k by omega]
  let k := fun i => Classical.choose (step i)
  have spec (i : Nat) := Classical.choose_spec (step i)
  let y := fun i => Classical.choose (spec i).2.2
  have choices : ∀ i, ∃ j, j < b.w ∧ matchesAt b (y i) j (b.w*b.t) := by
    intro i
    exact cov _ (Classical.choose_spec (spec i).2.2).1
  let f := fun i => Classical.choose (choices i)
  have supply (i : Nat) : f i < b.w ∧ matchesAt b (y i) (f i) (b.w*b.t) :=
    Classical.choose_spec (choices i)
  obtain ⟨i,j,e,l,r⟩ := collide f (fun n _ => (supply n).1)
  have hki : k i < (i+1)*b.t := (spec i).2.1
  have hkj : j*b.t ≤ k j := (spec j).1
  have p : k i < j*b.t := Nat.lt_of_lt_of_le hki (Nat.mul_le_mul_right _ e)
  have s : k i < k j := by omega
  have u : k i < b.w*b.t := Nat.lt_of_lt_of_le p (Nat.mul_le_mul_right _ l)
  have m : ∀ n, n < k j → y j n = x n :=
    (Classical.choose_spec (spec j).2.2).2.2
  have z : y i (k i) ≠ x (k i) := (Classical.choose_spec (spec i).2.2).2.1
  have c : b.size (f i) ≤ k i := by
    apply Nat.le_of_not_gt
    intro n
    have a := (supply i).2 _ u n
    rw [r] at a n
    exact z (a.symm.trans (((supply j).2 _ u n).trans (m _ s)))
  refine ⟨f i, (supply i).1, by omega, ?_⟩
  intro n hn
  have a : n < b.w*b.t := by omega
  have d : n < k j := by omega
  rw [r] at hn ⊢
  exact ((supply j).2 _ a hn).trans (m n d)

inductive Steps (E : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | nil {p} : Steps E 0 p p
  | cons {p r s n} : E p r → Steps E n r s → Steps E (n+1) p s

variable {E : Nat → Nat → Prop} {p r s n t : Nat}

theorem shorten (lim : ∀ i j, E i j → j < t) (u : p < t) (g : Steps E n p s) :
    ∃ k < t, Steps E k p s := by
  suffices ∃ l : List Nat, l.Nodup ∧ l ⊆ List.range t ∧ p ∈ l ∧
      ∀ a ∈ l, ∃ k < l.length, Steps E k a s by
    obtain ⟨l,h,d,mem,a⟩ := this
    obtain ⟨k,bk,m⟩ := a _ mem
    have z := h.length_le_of_subset d
    rw [List.length_range] at z
    exact ⟨k,by omega,m⟩
  induction g with
  | @nil p => exact ⟨[p],by simp,by simpa using u,by simp,
      fun a h => by have e : a = p := by simpa using h
                    subst a
                    exact ⟨0,by simp,.nil⟩⟩
  | @cons p r s n m _ ih =>
    obtain ⟨l,h,d,mem,a⟩ := ih (lim _ _ m)
    by_cases y : p ∈ l
    · exact ⟨l,h,d,y,a⟩
    refine ⟨p::l, List.nodup_cons.mpr ⟨y,h⟩, ?_, by simp, ?_⟩
    · intro i e
      rcases List.mem_cons.mp e with v|v
      · exact List.mem_range.mpr (v.symm ▸ u)
      exact d v
    intro i e
    rw [List.length_cons]
    rcases List.mem_cons.mp e with v|v
    · subst i
      obtain ⟨k,bk,w⟩ := a _ mem
      exact ⟨k+1, by omega,.cons m w⟩
    obtain ⟨k,bk,w⟩ := a i v
    exact ⟨k,by omega,w⟩

theorem snoc (g : Steps E n p r) (e : E r s) : Steps E (n+1) p s := by
  induction g with
  | nil => exact .cons e .nil
  | cons m _ ih => exact .cons m (ih e)

def edge (q r : Nat) := ∃ x j, valid b q x ∧ jump b x j ∧ r=(q+b.size j)%b.t
def rest (x : Nat → A) (j : Nat) := fun i => x (b.size j+i)
theorem next {j : Nat} (u : valid b q x) :
    valid b ((q+b.size j)%b.t) (rest b x j) := by
  intro n
  unfold rest
  rw [Nat.mod_add_mod, Nat.add_assoc]
  exact u _

inductive Parse (b : Table A) : Nat → (Nat → A) → Nat → Prop where
  | nil {x : Nat → A} : Parse b 0 x 0
  | cons {x : Nat → A} {j d k : Nat} : jump b x j → Parse b k (rest b x j) d →
      Parse b (k+1) x (b.depth j+d)

theorem read (cov : ∀ q, ∀ k < b.t, Steps (edge b) k 0 q → covered b q)
    (n : Nat) (r : ∃ k, Steps (edge b) k 0 q) (e : valid b q x) :
    ∃ d, n*b.h ≤ d ∧ Parse b n x d := by
  induction n generalizing q x with
  | zero => exact ⟨0,by simp,.nil⟩
  | succ n ih =>
    obtain ⟨i,g⟩ := r
    have l : ∀ q r, edge b q r → r < b.t := by
      rintro q r ⟨_,j,_,_,w⟩
      rw [w]
      exact Nat.mod_lt _ b.pos
    obtain ⟨k,t,h⟩ := shorten l b.pos g
    obtain ⟨j,p⟩ := twig b e (cov _ _ t h)
    have step : edge b q ((q+b.size j)%b.t) := ⟨x,j,e,p,rfl⟩
    obtain ⟨d,a,w⟩ := ih ⟨_,snoc g step⟩ (next b e (j:=j))
    have z := b.weight j p.1 p.2.1
    exact ⟨b.depth j+d, by rw [Nat.succ_mul]; omega,.cons p w⟩

#print axioms twig
#print axioms shorten
#print axioms read
end Geometry.Prefix


```
