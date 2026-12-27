# Orbits.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Append to Brackets.lean.  Test for §42.2. The type A is the H orbit.
   The relation d is that of belonging to the same part in the partition
   into commutator-subgroup orbits. -/
namespace Geometry.Brackets
set_option autoImplicit false
variable {A : Type}

def maps (d : A → A → Prop) (g : Move A) :=
  ∀ i j, d (g.go i) (g.go j) ↔ d i j

structure Grid (A : Type) where
  a : A
  L : A → Bool
  R : A → Bool
  left : L a = false
  right : R a = false
  disjoint : ∀ i, L i = true → R i = false
  extra : List A
  small : ∀ i, L i = false → R i = false → i ∈ extra
  d : A → A → Prop
  self : ∀ i, d i i
  flip : ∀ i j, d i j → d j i
  chain : ∀ i j k, d i j → d j k → d i k
  transitive : ∀ i, ∃ g, maps d g ∧ g.go a = i
  U : Move A → Prop
  V : Move A → Prop
  hor : ∀ g, U g → maps d g ∧ ∀ i, R (g.go i) = R i
  ver : ∀ g, V g → maps d g ∧ ∀ i, L (g.go i) = L i
  commute : ∀ g h, U g → V h → ∀ i, d (g.go (h.go i)) (h.go (g.go i))
  bigU : ∀ s : List A, ∃ g, U g ∧ g.go a ∉ s
  bigV : ∀ s : List A, ∃ g, V g ∧ g.go a ∉ s

variable (b : Grid A) {u v : Move A} {o : List A}
def part (i : A) (s : List A) := ∀ j, j ∈ s ↔ b.d i j

theorem transport {i : A} (g : Move A) (m : maps b.d g) (p : part b i o) :
    part b (g.go i) (o.map g.go) := by
  intro j
  constructor
  · intro l
    obtain ⟨k,e,rfl⟩ := List.mem_map.mp l
    exact (m _ _).mpr ((p k).mp e)
  intro w
  refine List.mem_map.mpr ⟨g.back j, (p _).mpr ((m _ _).mp ?_), g.inv' j⟩
  rwa [g.inv']

theorem copies (p : part b b.a o) (s : List A) :
    ∃ t : List A, ∀ i ∈ s, ∀ j, b.d i j → j ∈ t := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons i s ih =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨g,m,e⟩ := b.transitive i
    have q := transport b g m p
    rw [e] at q
    refine ⟨o.map g.go ++ t,?_⟩
    intro x l j r
    rcases List.mem_cons.mp l with a|a
    · subst x
      exact List.mem_append.mpr (.inl ((q j).mpr r))
    · exact List.mem_append.mpr (.inr (h x a j r))

theorem fresh (p : part b b.a o) (s : List A) (U : Move A → Prop)
    (l : ∀ g, U g → maps b.d g) (w : ∀ t : List A, ∃ g, U g ∧ g.go b.a ∉ t) :
    ∃ g, U g ∧ ∀ j ∈ o.map g.go, j ∉ s := by
  obtain ⟨t,h⟩ := copies b p s
  obtain ⟨g,d,q⟩ := w t
  refine ⟨g,d,?_⟩
  intro j m e
  have y := (transport b g (l _ d) p j).mp m
  exact q (h j e _ (b.flip _ _ y))

theorem clean (p : part b b.a o) :
    ∃ u v, b.U u ∧ b.V v ∧ (∀ j ∈ o.map u.go, j ∉ b.extra) ∧
      (∀ j ∈ o.map v.go, j ∉ b.extra) ∧
      (∀ j ∈ (o.map v.go).map u.go, j ∉ b.extra) := by
  obtain ⟨u,h,s⟩ := fresh b p b.extra b.U (fun g w => (b.hor g w).1) b.bigU
  obtain ⟨v,k,t⟩ := fresh b p (b.extra ++ b.extra.map u.back) b.V
    (fun g w => (b.ver g w).1) b.bigV
  refine ⟨u,v,h,k,s,fun j l e => t j l (List.mem_append.mpr (.inl e)),?_⟩
  intro j m e
  obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
  exact t x r (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,e,u.inv _⟩)))

theorem noDup (g : Move A) (e : o.Nodup) : (o.map g.go).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ e
  intro i j h w
  have q := congrArg g.back w
  rw [g.inv,g.inv] at q
  exact h q

theorem samePart (p : part b b.a o) (e : o.Nodup) (h : b.U u) (k : b.V v) :
    ((o.map v.go).map u.go).Perm ((o.map u.go).map v.go) := by
  have m := (b.hor _ h).1
  have n := (b.ver _ k).1
  have l := transport b u m (transport b v n p)
  have r := transport b v n (transport b u m p)
  apply (List.perm_ext_iff_of_nodup (noDup u (noDup v e)) (noDup v (noDup u e))).mpr
  intro i
  rw [l i,r i]
  have z := b.commute u v h k b.a
  exact ⟨b.chain _ _ _ (b.flip _ _ z), b.chain _ _ _ z⟩

theorem count_le (s : List A) :
    s.countP b.L + s.countP b.R ≤ s.length := by
  induction s with
  | nil => simp
  | cons a _ ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    cases h : b.L a with
    | false => cases b.R a <;> simp <;> omega
    | true => rw [b.disjoint _ h]; simp; omega

theorem gap {s : List A} (h : b.a ∈ s) :
    s.countP b.L + s.countP b.R < s.length := by
  induction s with
  | nil => cases h
  | cons a r ih =>
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    rcases List.mem_cons.mp h with e|e
    · subst a
      have t := count_le b r
      rw [b.left,b.right]; simp; omega
    · have u := ih e
      cases g : b.L a with
      | false => cases b.R a <;> simp <;> omega
      | true => rw [b.disjoint _ g]; simp; omega

theorem full {s : List A} (f : ∀ j ∈ s, j ∉ b.extra) :
    s.countP b.L + s.countP b.R = s.length := by
  induction s with
  | nil => simp
  | cons a r ih =>
    have t := ih (fun j m => f j (List.mem_cons.mpr (.inr m)))
    rw [List.countP_cons,List.countP_cons,List.length_cons]
    cases g : b.L a with
    | false =>
      cases w : b.R a with
      | false => exact (f a (by simp) (b.small a g w)).elim
      | true => simp; omega
    | true => rw [b.disjoint _ g]; simp; omega

theorem unlimited (p : part b b.a o) (e : o.Nodup) : False := by
  obtain ⟨u,v,h,k,i,j,l⟩ := clean b p
  have X := full b i
  have Y := full b j
  have Z := full b l
  have P := (b.hor u h).2
  have Q := (b.ver v k).2
  have U : ∀ s : List A, (s.map u.go).countP b.R = s.countP b.R := by
    intro s
    rw [List.countP_map, show b.R ∘ u.go = b.R from funext P]
  have V : ∀ s : List A, (s.map v.go).countP b.L = s.countP b.L := by
    intro s
    rw [List.countP_map, show b.L ∘ v.go = b.L from funext Q]
  rw [U,List.length_map] at X
  rw [V,List.length_map] at Y
  rw [List.length_map,List.length_map,U] at Z
  have T := List.Perm.countP_eq b.L (samePart b p e h k)
  rw [V] at T
  have G := gap b ((p _).mpr (b.self _))
  omega

#print axioms unlimited
end Geometry.Brackets


```
