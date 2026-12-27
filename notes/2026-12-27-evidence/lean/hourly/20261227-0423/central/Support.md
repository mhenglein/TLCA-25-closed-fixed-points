# Support.lean

Historical Lean input for hourly/20261227-0423/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Reset
open Word Tree
variable (ok : Nat → Prop)
def Supported : Word → Prop
 | leaf n => ok n
 | cat a b => Supported a ∧ Supported b
 | wrap _ u => Supported u

theorem valid {w : Word} {x : Nat} {l : List Bool}
    (s : Supported ok w) (r : Via w l x) : ok x := by
  induction w generalizing l with
  | leaf n => rw [Via] at r; rw [r.2]; exact s
  | cat a b ha hb =>
    rw [Via] at r
    exact r.elim (ha s.1) (hb s.2)
  | wrap b u ih =>
    rw [Via] at r
    obtain ⟨_,_,v⟩ := r
    exact ih s v

variable {P : Word → Prop}
theorem supportPut {a : Word} {t : Tree} (ha : Supported ok a)
    (ht : All (Supported ok) t) : All (Supported ok) (put a t) := by
  cases t with
  | v => exact ⟨ha,ht⟩
  | lam => exact ⟨⟨ha,ht.1⟩,ht.2⟩
  | app => exact ⟨⟨ha,ht.1⟩,ht.2⟩

theorem supportSub {x : Tree} (hx : All (Supported ok) x) {b : Word}
    (hb : Supported ok b) (d : Nat) {t : Tree} (h : All (Supported ok) t) :
    All (Supported ok) (sub x b d t) := by
  induction t generalizing d with
  | v w i =>
    simp only [sub]; split
    · exact supportPut ok ⟨h,hb⟩ (raiseAll _ _ hx)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a c => exact ⟨h.1,a _ h.2.1,c _ h.2.2⟩

theorem supportStep {x y : Tree} (s : Red P x y)
    (h : All (Supported ok) x) : All (Supported ok) y := by
  induction s with
  | beta a b f x low =>
    exact supportPut ok ⟨h.1,h.2.1.1⟩ (supportSub ok h.2.2 h.2.1.1 0 h.2.1.2)
  | under _ _ ih => exact ⟨h.1,ih h.2⟩
  | left _ _ _ ih => exact ⟨h.1,ih h.2.1,h.2.2⟩
  | right _ _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem supportStar {x y : Tree} (s : Star P x y)
    (h : All (Supported ok) x) : All (Supported ok) y := by
  induction s with
  | refl => exact h
  | snoc _ r ih => exact supportStep ok r ih

variable (g : Nat → Word) (q : Nat)

-- Numbers of the three fresh scripts belong to their actual domains.
-- Only the table on Mid is needed. The predecessor contributes to
-- the composed word at the exact same final field position.
theorem actualStep {p : Nat} {gU alpha beta hB : Nat → Word}
    {field : Word} {site x : Nat} {l : List Bool}
    (Us Mid Prev : Nat → Prop)
    (fieldSupport : Supported Mid field)
    (uSupport : ∀ i, Mid i → Supported Us (gU i))
    (bSupport : ∀ i, Mid i → Supported Prev (hB i))
    (live : Via field [] site) (h : Via (subst alpha (gU site)) l x)
    (bound : ∀ z, Low (p+1) (alpha z))
    (top : ∀ z, HasTop (beta z))
    (align : ∀ l x, Via (subst beta (gU site)) l x ↔ Via (subst g (hB site)) l x)
    (fresh : Fresh g q (hB site)) (big : p+q+1 < l.length) :
    Mid site ∧ ∃ (z : Nat) (f a : List Bool), Us z ∧ l = f++a ∧ a.length ≤ p ∧
        q+1 < f.length ∧ Via (alpha z) a x ∧ Via (subst gU field) f z ∧
        HasTop (beta z) ∧ ∀ b y, Via (beta z) b y →
          ∃ t, Prev t ∧ Via (hB site) [] t ∧ Via (subst hB field) [] t ∧ Via (g t) (f++b) y := by
  have sm := valid Mid fieldSupport live
  obtain ⟨z,f,a,r,ra,rfl⟩ := (factor alpha (gU site) l x).mp h
  have ha := bound z a x ra
  rw [List.length_append] at big
  refine ⟨sm,z,f,a,valid Us (uSupport site sm) r,rfl,by omega,by omega,ra,
    directFlow gU live r,top z,?_⟩
  intro b y hb
  have via := (align (f++b) y).mp
    ((factor beta _ _ _).mpr ⟨z,f,b,r,hb,rfl⟩)
  obtain ⟨t,ht,rt⟩ := direct g q fresh via (by rw [List.length_append]; omega)
  exact ⟨t,valid Prev (bSupport site sm) ht,ht,predecessor live ht,rt⟩

#print axioms supportStar
#print axioms valid
#print axioms actualStep
end Reset

```
