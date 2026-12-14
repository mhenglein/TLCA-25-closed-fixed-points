import FrontierResearch.Arity.Masks

/-! Essential inputs are semantic. Replacing an inessential input leaves
    the value unchanged for every setting of the other inputs. -/
namespace FrontierResearch.Arity.Support
open Masks
universe u
variable {S : Type u} {I : Type} {H : (I → S) → S} {m : S → S → S} {k : Nat}

def Essential (H : (I → S) → S) (i : I) :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ H x ≠ H y

def Many (H : (I → S) → S) (k : Nat) :=
  ∃ l : List I, l.length = k ∧ l.Nodup ∧ ∀ i ∈ l, Essential H i

theorem agree (l : List I) (x y : I → S)
    (outside : ∀ i, i ∉ l → x i = y i)
    (inside : ∀ i, Essential H i → x i = y i) : H x = H y := by
  classical
  induction l generalizing x with
  | nil => exact congrArg H (funext fun i => outside i (by simp))
  | cons i l ih =>
    let z := fun j => if j = i then y j else x j
    have h : H x = H z := by
      by_cases e : Essential H i
      · apply congrArg H
        funext j
        by_cases g : j = i
        · subst j; exact (inside i e).trans (if_pos rfl).symm
        · exact (if_neg g).symm
      · exact Classical.byContradiction fun bad => e ⟨x,z,fun _ g => (if_neg g).symm,bad⟩
    refine h.trans (ih z ?_ ?_)
    · intro j f
      unfold z
      split
      · rfl
      · rename_i ne
        exact outside j (by simp [ne,f])
    · intro j e
      unfold z
      split
      · rfl
      · exact inside j e

def node (m : S → S → S) (H : (I → S) → S) (z : Bool × I → S) :=
  m (H fun i => z (true,i)) (H fun i => z (false,i))

def join (x y : I → S) (p : Bool × I) := if p.1 then x p.2 else y p.2

theorem joined (m : S → S → S) (H : (I → S) → S) (x y : I → S) :
    node m H (join x y) = m (H x) (H y) := rfl

theorem cover (l : List I) (h : ∀ i, i ∈ l) :
    ∀ i, i ∈ l.map (true,·) ++ l.map (false,·) := by
  rintro ⟨b,i⟩
  cases b
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,h i,rfl⟩))
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,h i,rfl⟩))

/-- Unless some position matters on both sides, a mask suffices. -/
theorem split (fin : ∃ l : List I, ∀ i, i ∈ l) (d : ∀ x, m x x = x)
    (none : ¬ ∃ i, Essential (node m H) (true,i) ∧ Essential (node m H) (false,i)) :
    ∃ A, Selects H m A := by
  classical
  obtain ⟨l,c⟩ := fin
  let A := fun i => decide (Essential (node m H) (true,i))
  refine ⟨A,fun x y => ?_⟩
  let w := mix A x y
  have h : node m H (join x y) = node m H (join w w) := by
    refine agree _ _ _ (fun i f => (f (cover l c i)).elim) ?_
    rintro ⟨b,i⟩ e
    cases b
    · have ne : ¬ Essential (node m H) (true,i) := fun g => none ⟨i,g,e⟩
      simp [join,w,mix,A,ne]
    · simp [join,w,mix,A,e]
  exact h.trans (d (H w))

theorem persists (d : ∀ x, m x x = x) (i : I) (h : Essential H i) :
    ∃ b, Essential (node m H) (b,i) := by
  obtain ⟨x,y,u,v⟩ := h
  by_cases e : m (H x) (H y) = H y
  · refine ⟨false,join x x,join x y,?_,?_⟩
    · rintro ⟨b,j⟩ ne
      cases b
      · exact u j (fun f => ne (Prod.ext rfl f))
      · rfl
    · rw [joined,joined,d,e]; exact v
  · refine ⟨true,join x y,join y y,?_,?_⟩
    · rintro ⟨b,j⟩ ne
      cases b
      · rfl
      · exact u j (fun f => ne (Prod.ext rfl f))
    · rw [joined,joined,d]; exact e

theorem grow (d : ∀ x, m x x = x) (h : Many H k)
    (two : ∃ i, Essential (node m H) (true,i) ∧ Essential (node m H) (false,i)) :
    Many (node m H) (k+1) := by
  classical
  obtain ⟨l,e,g,f⟩ := h
  obtain ⟨i,t,a⟩ := two
  let A := fun j => decide (Essential (node m H) (true,j))
  let take := fun j => (A j,j)
  refine ⟨(false,i) :: l.map take, by simp [e], List.nodup_cons.mpr ⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨j,_,p⟩ := List.mem_map.mp h
    have u : j = i := congrArg Prod.snd p
    subst j
    simp [take,A,t] at p
  · exact List.pairwise_map.mpr (g.imp (fun ne p => ne (congrArg Prod.snd p)))
  · intro j u
    rcases List.mem_cons.mp u with rfl|b
    · exact a
    obtain ⟨v,w,rfl⟩ := List.mem_map.mp b
    by_cases p : Essential (node m H) (true,v)
    · simp [take,A,p]
    obtain ⟨b,r⟩ := persists d v (f v w)
    cases b
    · simpa [take,A,p] using r
    · exact (p r).elim

end FrontierResearch.Arity.Support
