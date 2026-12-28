# Atom choice by induction · Lean input

28 December 2026 · [Reproduction](tree-replay.md) · [Scope](systems.md)

The graph hypothesis is verified in the [ordinary proof](systems.md). The Lean calculation concerns only activity and atom choice.

SHA-256 `89df765d8150808d8d7415a343ac82131db7a659b9e5748d1fc5c2d8bc828b4c`

```lean
/- The non-b status equations are positive. The atom choices themselves
need not be monotone. Solve them once the status equations have been solved.
The graph may have arbitrary cardinality. -/
namespace TreeChoice
inductive Root (I : Type) where
  | atomA
  | other
  | hole (j : I)

structure Graph (I : Type) where
  seed : I → Prop
  edge : I → I → Prop
  root : I → Root I
  direct : ∀ i j, root i = .hole j → ¬seed i ∧ ∀ k, edge i k ↔ k = j
  firstActive : (I → Prop) → I → Prop

variable {I : Type} (g : Graph I)
inductive On : I → Prop
  | start {i : I} (s : g.seed i) : On i
  | step {i j : I} (e : g.edge i j) (p : On j) : On i

theorem flag (i : I) : On g i ↔ g.seed i ∨ ∃ j, g.edge i j ∧ On g j := by
  constructor
  · rintro (h|⟨e, p⟩)
    · exact .inl h
    · exact .inr ⟨_, e, p⟩
  · rintro (h|⟨_, e, p⟩)
    · exact .start h
    · exact .step e p

-- D i t records that, when active, the value at i is d iff t.
inductive D : I → Prop → Prop
  | base {i : I} (r : ∀ j, g.root i ≠ .hole j) :
      D i (g.firstActive (On g) i ∧ g.root i = .atomA)
  | link {i j : I} {t : Prop} (r : g.root i = .hole j) (p : D j t) :
      D i (g.firstActive (On g) i ∧ ¬t)

theorem present {i : I} (p : On g i) : ∃ t, D g i t := by
  induction p with
  | @start i s =>
    exact ⟨_, .base fun j r => (g.direct i j r).1 s⟩
  | @step i j e _ ih =>
    by_cases h : ∃ k, g.root i = .hole k
    · obtain ⟨k, r⟩ := h
      have q := ((g.direct i k r).2 j).mp e
      subst k
      obtain ⟨_, p⟩ := ih
      exact ⟨_, .link r p⟩
    · exact ⟨_, .base fun _ r => h ⟨_, r⟩⟩

theorem unique {i : I} {t u : Prop} (p : D g i t) (q : D g i u) : t ↔ u := by
  induction p generalizing u with
  | base r =>
    cases q with
    | base => exact Iff.rfl
    | link s _ => exact False.elim (r _ s)
  | link r _ ih =>
    cases q with
    | base s => exact False.elim (s _ r)
    | link s d =>
      have e := Root.hole.inj (r.symm.trans s)
      cases e
      exact and_congr Iff.rfl (not_congr (ih d))

def dark (i : I) := On g i ∧ ∃ t, D g i t ∧ t

theorem value {i : I} {t : Prop} (h : On g i) (p : D g i t) : dark g i ↔ t :=
  ⟨fun ⟨_, _, d, hu⟩ => (unique g d p).mp hu, fun ht => ⟨h, _, p, ht⟩⟩

def secondIsA (color : I → Prop) (i : I) :=
  g.root i = .atomA ∨ ∃ j, g.root i = .hole j ∧ On g j ∧ ¬color j

theorem coloring (i : I) : dark g i ↔
    On g i ∧ g.firstActive (On g) i ∧ secondIsA g (dark g) i := by
  by_cases h : On g i
  · by_cases s : ∃ j, g.root i = .hole j
    · obtain ⟨j,r⟩ := s
      obtain ⟨_, e, p⟩ := ((flag g i).mp h).resolve_left (g.direct i j r).1
      have hj := ((g.direct i j r).2 _).mp e
      subst_vars
      obtain ⟨t,d⟩ := present g p
      rw [value g h (.link r d)]
      simp [secondIsA, r, h, p, value g p d]
    · have r : ∀ j, g.root i ≠ .hole j := fun _ q => s ⟨_, q⟩
      rw [value g h (.base r)]
      simp [secondIsA, r, h]
  · simp [dark, h]

#print axioms flag
#print axioms coloring
end TreeChoice
```
