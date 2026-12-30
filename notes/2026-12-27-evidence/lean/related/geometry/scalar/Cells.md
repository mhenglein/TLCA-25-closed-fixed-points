# Cells.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- §§38-39. Check the fiber cardinality estimate and the
   separation test from one family of unary cell readings.
   The positions, proofs and order leading to the data
   here are ordinary hypotheses, not a model of equality. -/
namespace Geometry.Cells
set_option autoImplicit false
variable {A : Type}

structure Chart (A : Type) where
  p : A
  f : Int → A → A
  S : List Int
  zero : 0 ∈ S
  id : ∀ x, f 0 x = x
  clear : ∀ i, i ∉ S → ∀ x, f i x = f i p
  b : Int
  pos : 0 < b
  loop : ∀ i, f (i+b) p = f i p

variable (c : Chart A) {x y z w : A} {s t : Int}

def slide (x y : A) (t : Int) := ∀ n : Int, c.f n x = c.f (n+t) y

theorem beyond (S : List Int) : ∃ k : Int, ∀ n, k ≤ n → n ∉ S := by
  induction S with
  | nil => exact ⟨0,fun _ _ h => by cases h⟩
  | cons a _ ih =>
    obtain ⟨k,g⟩ := ih
    refine ⟨max (a+1) k,?_⟩
    intro n e m
    rcases List.mem_cons.mp m with h|h
    · omega
    · exact g _ (by omega) h

theorem eventual (h : ∃ k, ∀ n : Int, k ≤ n → c.f n c.p = c.f (n+t) c.p) :
    ∀ n, c.f n c.p = c.f (n+t) c.p := by
  obtain ⟨k,r⟩ := h
  have g : ∀ i : Nat, ∀ n : Int, k ≤ n+i → c.f n c.p = c.f (n+t) c.p := by
    intro i
    induction i with
    | zero =>
      intro n l
      exact r n (by omega)
    | succ i ih =>
      intro n l
      have q := c.pos
      have u := ih (n+c.b) (by omega)
      rw [show n+c.b+t = n+t+c.b by omega, c.loop, c.loop] at u
      exact u
  intro n
  exact g (k-n).toNat n (by omega)

theorem back (h : slide c x y t) : ∀ n, c.f n c.p = c.f (n+t) c.p := by
  obtain ⟨k,q⟩ := beyond c.S
  apply eventual
  refine ⟨max k (k-t),?_⟩
  intro n e
  have l := h n
  rwa [c.clear n (q _ (by omega)), c.clear (n+t) (q _ (by omega))] at l

theorem singleton (h : slide c x c.p t) : x = c.p := by
  have u := (h 0).trans (back c h 0).symm
  rwa [c.id,c.id] at u

theorem symm (h : slide c x y t) : slide c y x (-t) := by
  intro n
  have q := h (n + -t)
  rw [show n + -t + t = n by omega] at q
  exact q.symm

theorem join (h : slide c x z t) (k : slide c y z s) :
    slide c x y (t-s) := by
  intro n
  have u := k (n+(t-s))
  rw [show n+(t-s)+s = n+t by omega] at u
  exact (h n).trans u.symm

theorem listed (h : slide c x y t) (k : x ≠ c.p) : t ∈ c.S := by
  apply Classical.byContradiction
  intro miss
  have q := (h 0).trans (c.clear _ (by rwa [Int.zero_add]) y)
  have e := q.trans (back c h 0).symm
  rw [c.id,c.id] at e
  exact k e

theorem differences {S l : List Int} (e : l.Nodup)
    (cover : ∀ i ∈ l, ∀ j ∈ l, i-j ∈ S) :
    2*l.length ≤ S.length+1 := by
  cases h : l.min? with
  | none =>
    have u := List.min?_eq_none_iff.mp h
    simp [u]
  | some a =>
    obtain ⟨m,b⟩ := List.min?_eq_some_iff.mp h
    let ys := l.erase a
    let ps := l.map (fun x => x-a)
    let ns := ys.map (fun x => a-x)
    have p : ps.Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (by intro i j w; omega) e
    have q : ns.Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (by intro i j w; omega) (e.erase a)
    have u : (ps ++ ns).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨p,q,?_⟩
      intro i li j lj
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp li
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp lj
      have g : y ≠ a := by rintro rfl; exact e.not_mem_erase hy
      have k := b y (List.mem_of_mem_erase hy)
      have v := b x hx
      omega
    have subset : ps ++ ns ⊆ S := by
      intro i hi
      rcases List.mem_append.mp hi with r|r
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp r
        exact cover x hx a m
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp r
        exact cover a m y (List.mem_of_mem_erase hy)
    have len := u.length_le_of_subset subset
    simp only [ps,ns,ys,List.length_append,List.length_map,List.length_erase_of_mem m] at len
    omega

/-- Assign an arbitrary displacement to each distinct input
    in the list, relative to a single common input z. -/
theorem fibers (l : List A) (e : l.Nodup) (t : A → Int)
    (h : ∀ x ∈ l, slide c x z (t x)) :
    2*l.length ≤ c.S.length+1 := by
  have u : (l.map t).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ e
    intro x y hx hy d q
    apply d
    have g := join c (h x hx) (h y hy) 0
    rwa [q,Int.sub_self,Int.add_zero,c.id,c.id] at g
  have k : ∀ i ∈ l.map t, ∀ j ∈ l.map t, i-j ∈ c.S := by
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    by_cases q : x = c.p
    · have hp : z = c.p := by
        have g := h x hx
        rw [q] at g
        exact singleton c (symm c g)
      have yp : y = c.p := by
        have g := h y hy
        rw [hp] at g
        exact singleton c g
      rw [q,yp,Int.sub_self]
      exact c.zero
    · exact listed c (join c (h x hx) (h y hy)) q
  have g := differences u k
  rwa [List.length_map] at g

structure Axis (s t : Int) (u v X : A) where
  h : Int → A → A → A
  power : A → A
  atp : power c.p = c.p
  y : power u ≠ c.p
  z : power v ≠ c.p
  L : ∀ n x, h n x c.p = c.f n (power x)
  R : ∀ n x, h n c.p x = c.f (n+t) (power x)
  lossL : ∀ n, n ∉ c.S → ∀ x y, h n x y = h n c.p y
  lossR : ∀ n, n+t ∉ c.S → ∀ x y, h n x y = h n x c.p
  third : ∀ n, h n u v = c.f (n+s) X

theorem wide (a : Axis c s t y z x) :
    ∃ i ∈ c.S, ∃ j ∈ c.S, t = i-j := by
  have p : ∀ n, c.f n c.p = c.f (n+t) c.p := by
    intro n
    have e := (a.L n c.p).symm.trans (a.R n c.p)
    rwa [a.atp] at e
  have q : ∀ n, c.f n c.p = c.f (n+s) c.p := by
    apply eventual
    obtain ⟨k,w⟩ := beyond c.S
    refine ⟨max k (max (k-s) (k-t)),?_⟩
    intro n e
    have g := a.third n
    rw [a.lossR n (w _ (by omega)),a.L,c.clear (n+s) (w _ (by omega))] at g
    rwa [c.clear n (w _ (by omega))] at g
  by_cases r : t ∈ c.S
  · exact ⟨_,r,_,c.zero,by omega⟩
  by_cases d : -t ∈ c.S
  · exact ⟨_,c.zero,_,d,by omega⟩
  have s₁ : s ∈ c.S := by
    apply Classical.byContradiction
    intro m
    have g := a.third 0
    rw [a.lossR 0 (by rwa [Int.zero_add]),a.L,c.id,c.clear _ (by rwa [Int.zero_add])] at g
    have v := q 0
    rw [c.id] at v
    exact a.y (g.trans v.symm)
  have s₂ : s-t ∈ c.S := by
    apply Classical.byContradiction
    intro m
    have g := a.third (-t)
    rw [a.lossL _ d,a.R,show -t+t = 0 by omega,c.id,show -t+s=s-t by omega,c.clear _ m] at g
    have v := (q (-t)).symm.trans (p (-t))
    rw [show -t+t = 0 by omega,c.id,show -t+s=s-t by omega] at v
    exact a.z (g.trans v)
  exact ⟨_,s₁,_,s₂,by omega⟩

#print axioms singleton
#print axioms fibers
#print axioms wide
end Geometry.Cells

```
