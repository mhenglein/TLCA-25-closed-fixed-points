# Web · Lean input

Finite use of web clauses and projection. See [the audit response](history.md). See the [replay instructions](README.md#replay) and [axioms](../../results/readings27/Web.txt).

SHA-256 `e6454502dfa6c27206ff1160ba71b7293d681b80ea3f2755ae134c1eec9edbde`

```lean
import FrontierResearch

/- Positive membership on a multiple-arrow web. Legality is external:
   every assertion here works on arbitrary finite clause families.
   The list 'reads' records every non-atom whose clauses were used. -/
namespace FrontierResearch.ReadingsWeb
open T

abbrev Rule (D : Type) := List D × D
abbrev Web (D : Type) := D → List (Rule D)
abbrev Env (A D : Type) := A → D → Prop

variable {A D K : Type}

def extend (a : Env A D) (d : List D) : Env (Option A) D
  | none => fun s => s ∈ d
  | some x => a x

def has (w : Web D) {A : Type} : T A → Env A D → D → Prop
  | var x, a, r => a x r
  | app f x, a, r => ∃ t d, has w f a t ∧ (d,r) ∈ w t ∧ ∀ u ∈ d, has w x a u
  | lam b, a, r => w r ≠ [] ∧ ∀ c ∈ w r, has w b (extend a c.1) c.2

def along (j : D → K) (a : Env A D) (b : Env A K) := ∀ x t, a x t → b x (j t)

def image (j : D → K) (c : Rule D) : Rule K := (c.1.map j, j c.2)

def copy (w : Web D) (v : Web K) (j : D → K) (r : D) : Prop :=
  ∀ c, c ∈ v (j r) ↔ ∃ e ∈ w r, image j e = c

theorem extended {a : Env A D} {b : Env A K} {j : D → K} (h : along j a b)
    (d : List D) : along j (extend a d) (extend b (d.map j)) := by
  rintro (_|x) t ht
  · exact List.mem_map.mpr ⟨t,ht,rfl⟩
  · exact h x t ht

-- Collect all obligations in a finite domain or a finite family of clauses.
theorem collect {I : Type} (l : List I) (w : Web D) (f : I → T A) (env : I → Env A D)
    (out : I → D)
    (hit : ∀ i ∈ l, ∃ s : List D, (∀ t ∈ s, w t ≠ []) ∧
      ∀ (v : Web K) (j : D → K), (∀ t ∈ s, copy w v j t) →
        ∀ b, along j (env i) b → has v (f i) b (j (out i))) :
    ∃ s : List D, (∀ t ∈ s, w t ≠ []) ∧
      ∀ (v : Web K) (j : D → K), (∀ t ∈ s, copy w v j t) →
        ∀ i ∈ l, ∀ b, along j (env i) b → has v (f i) b (j (out i)) := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨s,a,b⟩ := hit i (by simp)
    obtain ⟨t,c,d⟩ := ih (fun k hk => hit k (by simp [hk]))
    refine ⟨s ++ t,?_,?_⟩
    · intro u e
      exact (List.mem_append.mp e).elim (a u) (c u)
    · intro v j h k hk
      rcases List.mem_cons.mp hk with rfl|e
      · exact b v j (fun x hx => h _ (List.mem_append.mpr (.inl hx)))
      · exact d v j (fun x hx => h _ (List.mem_append.mpr (.inr hx))) k e

theorem finiteReads (K : Type) (w : Web D) (m : T A) (a : Env A D) (r : D)
    (h : has w m a r) :
    ∃ s : List D, (∀ t ∈ s, w t ≠ []) ∧
      ∀ (v : Web K) (j : D → K), (∀ t ∈ s, copy w v j t) →
        ∀ b, along j a b → has v m b (j r) := by
  induction m generalizing r with
  | var x => exact ⟨[],by simp,fun _ _ _ _ e => e x _ h⟩
  | app f x hf hx =>
    obtain ⟨u,d,op,c,arg⟩ := h
    obtain ⟨s,a₁,b₁⟩ := hf a u op
    obtain ⟨t,a₂,b₂⟩ := collect (K:=K) d w (fun _ => x) (fun _ => a) id
      (fun i hi => hx a i (arg i hi))
    have nonempty : w u ≠ [] := by intro e; rw [e] at c; cases c
    refine ⟨u :: (s ++ t),?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|e
      · exact nonempty
      · exact (List.mem_append.mp e).elim (a₁ z) (a₂ z)
    · intro v j e b k
      have l := b₁ v j (fun z hz => e z (by simp [hz])) b k
      have p := b₂ v j (fun z hz => e z (by simp [hz]))
      have rule : (d.map j, j r) ∈ v (j u) := (e u (by simp) _).mpr ⟨_,c,rfl⟩
      refine ⟨_,_,l,rule,?_⟩
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact p i hi b k
  | lam m ih =>
    obtain ⟨nonempty,clauses⟩ := h
    obtain ⟨s,a₁,b₁⟩ := collect (K:=K) (w r) w (fun _ => m)
      (fun c => extend a c.1) Prod.snd
      (fun i hi => ih _ _ (clauses i hi))
    refine ⟨r::s,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|e
      · exact nonempty
      · exact a₁ z e
    · intro v j e b k
      have c := e r (by simp)
      refine ⟨?_,?_⟩
      · intro emp
        apply nonempty
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have d := (c _).mpr ⟨z,hz,rfl⟩
        rw [emp] at d
        cases d
      · intro z hz
        obtain ⟨i,hi,rfl⟩ := (c z).mp hz
        exact b₁ v j (fun u hu => e _ (List.mem_cons.mpr (.inr hu))) i hi _ (extended k i.1)

theorem projection (w : Web D) (v : Web K) (j : D → K)
    (keep : ∀ t, w t ≠ [] → copy w v j t)
    (m : T A) (a : Env A D) (b : Env A K) (r : D)
    (env : along j a b) (h : has w m a r) : has v m b (j r) := by
  obtain ⟨s,nonempty,get⟩ := finiteReads K w m a r h
  exact get v j (fun t ht => keep t (nonempty _ ht)) b env

def emptyEnv (D : Type) : Env Empty D := fun x => nomatch x

-- 'build' is the separate finite-core completion construction. The carrier K
-- may be fixed first. Its witnesses and the iterate may depend on the reads.
theorem transfer (K : Type) (w : Web D) (r : D) (m : Closed) (family : Nat → Closed)
    (h : has w m (emptyEnv D) r)
    (build : ∀ s : List D, (∀ t ∈ s, w t ≠ []) →
      ∃ (v : Web K) (j : D → K) (p : K → D),
        p (j r) = r ∧
        (∀ t ∈ s, copy w v j t) ∧ (∀ t, v t ≠ [] → copy v w p t) ∧
        (has v m (emptyEnv K) (j r) → ∃ n, has v (family n) (emptyEnv K) (j r))) :
    ∃ n, has w (family n) (emptyEnv D) r := by
  obtain ⟨s,a,b⟩ := finiteReads K w m (emptyEnv D) r h
  obtain ⟨v,j,p,rp,up,down,cut⟩ := build s a
  obtain ⟨n,d⟩ := cut (b v j up _ (fun x => nomatch x))
  have ok := projection v w p down (family n) _ (emptyEnv D) _ (fun x => nomatch x) d
  rw [rp] at ok
  exact ⟨n,ok⟩

#print axioms transfer
#print axioms finiteReads
#print axioms projection
end FrontierResearch.ReadingsWeb
```
