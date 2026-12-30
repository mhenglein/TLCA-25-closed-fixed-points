# Live.lean

Historical Lean input for hourly/20261227-0423/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Reset
open Word Tree
-- Run a vertical script on fresh integers. Subst g gives actual written
-- labels. A route longer than q survives a WHOLE direct source occurrence.
variable (g : Nat → Word) (q : Nat)

def Fresh : Word → Prop
 | leaf _ => True
 | cat a b => Fresh a ∧ Fresh b
 | wrap _ u => Low q (subst g u)

theorem direct {w : Word} (ok : Fresh g q w) {l : List Bool} {x : Nat}
    (r : Via (subst g w) l x) (big : q < l.length) :
    ∃ z, Via w [] z ∧ Via (g z) l x := by
  induction w generalizing l with
  | leaf n => exact ⟨n,⟨rfl,rfl⟩,r⟩
  | cat a b ha hb =>
    rw [subst,Via] at r
    rcases r with r | r
    · obtain ⟨z,h,t⟩ := ha ok.1 r big
      exact ⟨z,Or.inl h,t⟩
    · obtain ⟨z,h,t⟩ := hb ok.2 r big
      exact ⟨z,Or.inr h,t⟩
  | wrap b u ih =>
    rw [subst,Via] at r
    obtain ⟨a,rfl,v⟩ := r
    have := (show Low q (subst g u) from ok) a x v
    rw [List.length_cons] at big
    omega

theorem freshPut {a : Word} {t : Tree} (ha : Fresh g q a)
    (ht : All (Fresh g q) t) : All (Fresh g q) (put a t) := by
  cases t with
  | v => exact ⟨ha,ht⟩
  | lam => exact ⟨⟨ha,ht.1⟩,ht.2⟩
  | app => exact ⟨⟨ha,ht.1⟩,ht.2⟩

theorem freshSub {x : Tree} (hx : All (Fresh g q) x) {b : Word}
    (hb : Low q (subst g b)) (d : Nat) {t : Tree} (h : All (Fresh g q) t) :
    All (Fresh g q) (sub x b d t) := by
  induction t generalizing d with
  | v w i =>
    simp only [sub]; split
    · exact freshPut g q ⟨h,hb⟩ (raiseAll _ _ hx)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a c => exact ⟨h.1,a _ h.2.1,c _ h.2.2⟩

theorem freshStep {x y : Tree} (s : Red (fun b => Low q (subst g b)) x y)
    (h : All (Fresh g q) x) : All (Fresh g q) y := by
  induction s with
  | beta a b f x low =>
    exact freshPut g q ⟨h.1,low⟩ (freshSub g q h.2.2 low 0 h.2.1.2)
  | under _ _ ih => exact ⟨h.1,ih h.2⟩
  | left _ _ _ ih => exact ⟨h.1,ih h.2.1,h.2.2⟩
  | right _ _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem freshStar {x y : Tree} (s : Star (fun b => Low q (subst g b)) x y)
    (h : All (Fresh g q) x) : All (Fresh g q) y := by
  induction s with
  | refl => exact h
  | snoc _ r ih => exact freshStep g q r ih

-- If u is a direct contributor to a field word, every route in the
-- substituted word at u is a route in that field word, even if copied.
theorem directFlow {w : Word} {z : Nat} {l : List Bool} {x : Nat}
    (h : Via w [] z) (r : Via (g z) l x) : Via (subst g w) l x :=
  (factor g w l x).mpr ⟨z,[],l,h,r,rfl⟩

-- The two views of one node of u_k. h and fresh refer to the SAME
-- position. The resulting U node z is forced, before choosing a response.
theorem liveStep {p : Nat} {gU alpha beta : Nat → Word}
    {field : Word} {site x : Nat} {l : List Bool} {w : Word}
    (live : Via field [] site) (h : Via (subst alpha (gU site)) l x)
    (bound : ∀ z, Low (p+1) (alpha z))
    (top : ∀ z, HasTop (beta z))
    (align : ∀ l x, Via (subst beta (gU site)) l x ↔ Via (subst g w) l x)
    (fresh : Fresh g q w) (big : p+q+1 < l.length) :
    ∃ (z : Nat) (f a : List Bool), l = f++a ∧ a.length ≤ p ∧ q+1 < f.length ∧
        Via (alpha z) a x ∧ Via (subst gU field) f z ∧ HasTop (beta z) ∧
        ∀ b y, Via (beta z) b y → ∃ t, Via w [] t ∧ Via (g t) (f++b) y := by
  obtain ⟨z,f,a,r,ra,rfl⟩ := (factor alpha (gU site) l x).mp h
  have ha := bound z a x ra
  rw [List.length_append] at big
  refine ⟨z,f,a,rfl,by omega,by omega,ra,directFlow gU live r,top z,?_⟩
  intro b y hb
  apply direct g q fresh
  · apply (align _ _).mp
    exact (factor beta _ _ _).mpr ⟨z,f,b,r,hb,rfl⟩
  · rw [List.length_append]; omega

-- A particular predecessor is at the same physical site of the composed continuation.
theorem predecessor {field : Word} {hB : Nat → Word} {site t : Nat}
    (live : Via field [] site) (ht : Via (hB site) [] t) :
    Via (subst hB field) [] t := directFlow hB live ht

#print axioms predecessor
#print axioms freshStar
#print axioms liveStep
#print axioms directFlow
end Reset

```
