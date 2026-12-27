# Depth.lean

Historical Lean input for hourly/20261227-0828/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

-- Deep d k x says every node at absolute right depth >= k is marked.
def Deep {A : Type} (d k : Nat) : W A → Prop
 | v b _ => (k ≤ d → b = true)
 | l b t => (k ≤ d → b = true) ∧ Deep d k t
 | a b f x => (k ≤ d → b = true) ∧ Deep d k f ∧ Deep (d+1) k x

variable {d k r j : Nat}

theorem looser (w : Deep d k x) (h : k ≤ j) : Deep d j x := by
   induction x generalizing d with
   | v => exact fun g => w (Nat.le_trans h g)
   | l _ _ ih => exact ⟨fun g => w.1 (Nat.le_trans h g),ih w.2⟩
   | a _ _ _ l r => exact ⟨fun g => w.1 (Nat.le_trans h g),l w.2.1,r w.2.2⟩

theorem depthShift (w : Deep d k x) {u v : Nat} (h : k+u ≤ v+d) :
    Deep u v x := by
   induction x generalizing d u with
   | v => intro z;apply w;omega
   | l _ _ ih => exact ⟨fun g => w.1 (by omega),ih w.2 h⟩
   | a _ _ _ l r => exact ⟨fun g => w.1 (by omega),l w.2.1 h,r w.2.2 (by omega)⟩
theorem deepRn (w : Deep d k x) (f : A → B) : Deep d k (wr f x) := by
   induction x generalizing B d with
   | v => exact w
   | l _ _ ih => exact ⟨w.1,ih w.2 _⟩
   | a _ _ _ l r => exact ⟨w.1,l w.2.1 _,r w.2.2 _⟩
theorem paintMore (w : Deep d k x) (b : Bool) : Deep d k (paint b x) := by
   cases x with
   | v c i => intro g;rw [w g];cases b <;> rfl
   | l c t => exact ⟨fun g => by rw [w.1 g];cases b <;> rfl,w.2⟩
   | a c f u => exact ⟨fun g => by rw [w.1 g];cases b <;> rfl,w.2⟩

-- Conditional at the specific site of each bound occurrence. No bound on
-- occurrences of other variables is needed.
def Fits {A B : Type} (s : A → W B) (d k : Nat) : W A → Prop
 | v c i => Deep d k (paint c (s i))
 | l _ f => Fits (lift s) d k f
 | a _ f t => Fits s d k f ∧ Fits s (d+1) k t
theorem deepPs (w : Deep d k x) (s : A → W B) (g : Fits s d k x) :
    Deep d k (ws s x) := by
  induction x generalizing B d with
  | v => exact g
  | l _ _ ih => exact ⟨w.1,ih w.2 _ g⟩
  | a _ _ _ l r => exact ⟨w.1,l w.2.1 _ g.1,r w.2.2 _ g.2⟩

-- Only occurrences selected by p must obey the depth cap e.
def Within {A : Type} (p : A → Prop) (d e : Nat) : W A → Prop
 | v _ i => p i → d ≤ e
 | l _ f => Within (fun j => ∃ a, j = some a ∧ p a) d e f
 | a _ f t => Within p d e f ∧ Within p (d+1) e t

theorem fitBound {p : A → Prop} {e : Nat} (w : Deep d k x)
    (s : A → W B) (h : Within p d e x)
    (used : ∀ i, p i → Deep e k (s i))
    (other : ∀ i, ¬p i → ∃ j, s i = v false j) : Fits s d k x := by
  induction x generalizing B d with
  | v c i =>
    by_cases g : p i
    · exact paintMore (depthShift (used i g) (by have := h g;omega)) _
    · obtain ⟨b,t⟩ := other i g
      rw [Fits,t,paint];intro r
      rw [w r];rfl
  | l _ _ ih =>
    refine ih w.2 _ h ?_ ?_
    · intro i hx;obtain ⟨a,rfl,ha⟩ := hx
      exact deepRn (used a ha) some
    · intro i ht
      cases i with
      | none => exact ⟨_,rfl⟩
      | some a =>
        obtain ⟨z,r⟩ := other a (fun hh => ht ⟨a,rfl,hh⟩)
        rw [lift,r];exact ⟨_,rfl⟩
  | a _ _ _ l r => exact ⟨l w.2.1 _ h.1 used other,r w.2.2 _ h.2 used other⟩

theorem supplyCost (t : W (Option A)) (u : W A) (b c : Bool)
    (w : Deep d k (a b (l c t) u)) (e : Nat)
    (h : Within (fun i => i = none) d (d+e) t) :
    Deep d (k+(e-1)) (paint b (ws (fill u) t)) := by
  have n := looser w.2.1.2 (Nat.le_add_right k (e-1))
  apply paintMore
  apply deepPs n
  apply fitBound n _ h
  · intro i eq;subst i
    exact depthShift w.2.2 (by omega)
  · intro i g;cases i with
    | none => exact (g rfl).elim
    | some j => exact ⟨_,rfl⟩

theorem noCost (t : W (Option A)) (u : W A) (b : Bool)
    (w : Deep d k t) (all : ∀ f, Deep f 0 u) :
    Deep d k (paint b (ws (fill u) t)) := by
  apply paintMore
  apply deepPs w
  suffices z : ∀ (x : W (Option A)), ∃ e, Within (fun i => i=none) d e x by
    obtain ⟨e,g⟩ := z t
    apply fitBound w _ g
    · intro i a;subst i
      exact looser (all e) (Nat.zero_le _)
    · intro i a;cases i with
      | none => exact (a rfl).elim
      | some => exact ⟨_,rfl⟩
  intro t
  exact ⟨d + htR (bare t),by
    suffices v : ∀ {A : Type} (x : W A) (p : A → Prop) (d e : Nat), d + htR (bare x) ≤ e → Within p d e x from
      v t _ _ _ (by omega)
    intro A x
    induction x with
    | v => intro p d e i;intro _;omega
    | l _ _ ih => intro p d e i;exact ih _ _ _ i
    | a _ _ _ l r =>
      intro p d e i;rw [bare,htR] at i
      exact ⟨l _ _ _ (by omega),r _ _ _ (by omega)⟩⟩

#print axioms supplyCost
#print axioms noCost
end Lab

```
