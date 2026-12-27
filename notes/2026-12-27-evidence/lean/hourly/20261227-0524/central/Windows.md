# Windows.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Needs
def X : List Bool := [true,false,false,false,false,false,true,true]
def Y : List Bool := [true,false,false,true,false,false,true,true]
def req (v w : List Bool) (i : Nat) : List Bool × Nat :=
  (((v ++ w).drop i).take 9, (((v.take i).reverse).takeWhile (fun b => !b)).length)
def pure := (List.range 8).map (req X X) ++ (List.range 8).map (req Y Y)
def mix (i : Nat) (b : Bool) := if b then req X Y i else req Y X i
def pick (a b c d : Bool) := [mix 3 a, mix 4 b, mix 5 c, mix 6 d] ++ pure
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem distinct : ∀ a b c d, (pick a b c d).Nodup := by decide

theorem twenty (Q : List Bool × Nat → Prop)
    (each : ∀ i, i<8 → Q (req X X i) ∧ Q (req Y Y i))
    (cross : ∀ i, 3≤i → i≤6 → Q (req X Y i) ∨ Q (req Y X i)) :
    ∃ L : List (List Bool × Nat), L.length = 20 ∧ L.Nodup ∧ ∀ t ∈ L, Q t := by
  have one (i : Nat) (f : 3≤i) (l : i≤6) : ∃ b, Q (mix i b) := by
    rcases cross i f l with e|e
    · exact ⟨true,e⟩
    · exact ⟨false,e⟩
  obtain ⟨a,ha⟩ := one 3 (by decide) (by decide)
  obtain ⟨b,hb⟩ := one 4 (by decide) (by decide)
  obtain ⟨c,hc⟩ := one 5 (by decide) (by decide)
  obtain ⟨d,hd⟩ := one 6 (by decide) (by decide)
  refine ⟨pick a b c d, rfl,distinct a b c d,?_⟩
  intro t ht
  simp only [pick,pure,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range] at ht
  rcases ht with (rfl|rfl|rfl|rfl) | (⟨i,f,rfl⟩|⟨i,f,rfl⟩)
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact (each i f).1
  · exact (each i f).2

#print axioms twenty
end Needs

```
