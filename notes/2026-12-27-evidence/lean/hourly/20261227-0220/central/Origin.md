# Origin.lean

Historical Lean input for hourly/20261227-0220/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Origin
-- Keep only top-level R tokens, measuring the binder charge and
-- whether the special letter is directly inside. All later new tokens
-- have bit false because the letter is already enclosed.
abbrev W := List (Nat × Bool)
def costs (w : W) := w.map Prod.fst
def Price (b m : Nat) (hosts : List (List Nat)) :=
  ∃ l r, l ++ (m :: r) ∈ hosts ∧ ∀ z ∈ r, z ≤ b

-- Every directly marked heavy occurrence followed only by light
-- entries has a matching paying node already in the written hosts.
def covered (hosts : List (List Nat)) (w : W) : Prop :=
  ∀ (l : W) (m : Nat) (r : W) (b : Nat),
  w = l ++ (m,true) :: r → (∀ z ∈ costs r, z ≤ b) → Price b m hosts

theorem node {hosts : List (List Nat)} {w : W} (h : costs w ∈ hosts) :
    covered hosts w := by
  intro l m r b eq light
  subst w
  exact ⟨costs l,costs r, by simpa [costs] using h, light⟩

theorem clean (hosts : List (List Nat)) (w : W) (free : ∀ a ∈ w, a.2=false) :
    covered hosts w := by
  intro l m r b eq _
  subst w
  have := free (m,true) (by simp)
  contradiction

theorem combine {hosts : List (List Nat)} {x y : W}
    (a : covered hosts x) (c : covered hosts y) :
    covered hosts (x ++ y) := by
  intro l m r b eq light
  have cut : ∀ (u v : W), u ++ y = v ++ (m,true)::r →
      (∃ pre rest, u=pre ++ (m,true)::rest ∧ r=rest ++ y) ∨
      (∃ pre, y=pre ++ (m,true)::r) := by
    intro u
    induction u with
    | nil => intro v e; exact Or.inr ⟨v,e⟩
    | cons t u ih =>
      intro v e
      cases v with
      | nil =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at e
        exact Or.inl ⟨[],u,by simp [e.1],e.2.symm⟩
      | cons s v =>
        simp only [List.cons_append,List.cons.injEq] at e
        rcases ih v e.2 with ⟨pre,rest,p,q⟩ | last
        · exact Or.inl ⟨t::pre,rest,by simp [p],q⟩
        · exact Or.inr last
  rcases cut x l eq with ⟨pre,rest,p,q⟩ | ⟨pre,p⟩
  · apply a pre m rest b p
    intro z hz
    apply light z
    rw [q]
    simp only [costs,List.map_append,List.mem_append]
    exact Or.inl hz
  · exact c pre m r b p light

-- Reuse any word as many times as needed; discard any words.
inductive Generated (hosts : List (List Nat)) : W → Prop
 | saved (w : W) : costs w ∈ hosts → Generated hosts w
 | blank (w : W) : (∀ a ∈ w, a.2=false) → Generated hosts w
 | cat {x y : W} : Generated hosts x → Generated hosts y → Generated hosts (x ++ y)

theorem origin {hosts : List (List Nat)} {w : W} (g : Generated hosts w) :
    covered hosts w := by
  induction g with
  | saved _ h => exact node h
  | blank w h => exact clean _ w h
  | cat _ _ h k => exact combine h k

theorem count (k b : Nat) (f : Nat → Nat) (hosts : List (List Nat))
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (high : ∀ i, i < k → b < f i)
    (paid : ∀ i, i < k → ∃ l r : W,
      Generated hosts (l ++ (f i,true)::r) ∧ (∀ z ∈ costs r, z ≤ b)) :
    k ≤ hosts.length := by
  apply Marker.size k b f hosts strict high
  intro i hi
  obtain ⟨l,r,g,h⟩ := paid i hi
  exact origin g l (f i) r b rfl h

theorem exit {h i d r l t v n : Nat} (depth : l ≤ h+d+1)
    (floorHit : h+i+1+r ≤ l+t) (cost : t-1 ≤ v)
    (slack : n+d < i) (pos : 1 ≤ r) :
    i+r ≤ v+d+1 ∧ n+(r-1) < v := by omega
#print axioms count
#print axioms exit
end Origin

```
