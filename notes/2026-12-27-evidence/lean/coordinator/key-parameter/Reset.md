# Reset.lean

Historical Lean input for coordinator/key-parameter. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Probes
import FrontierResearch.Directed.Delay

/- Can an arbitrarily large circuit of key resets keep an
   earlier key expensive if each gate satisfies two closed tests? -/
namespace Reset
open FrontierResearch FrontierResearch.T FrontierResearch.Probes
open FrontierResearch.Factor FrontierResearch.Directed FrontierResearch.Directed.Budget
set_option autoImplicit false

variable {A B : Type} {s t : A → T B} {m n : T A} {r p : Nat}

theorem pull (a : inert s) {z : T B} (b : Rounds r (sub s m) z) :
    ∃ n, Rounds r m n ∧ sub s n = z := by
  induction r generalizing m with
  | zero =>
    cases b
    exact ⟨_,.done,rfl⟩
  | succ r ih =>
    cases b with
    | more h v =>
      obtain ⟨_,g,rfl⟩ := pullPar a h
      obtain ⟨_,l,e⟩ := ih v
      exact ⟨_,.more g l,e⟩

theorem together (a : Rounds r m n) (h : ∀ i, Rounds r (s i) (t i)) :
    Rounds r (sub s m) (sub t n) := by
  induction a generalizing s t with
  | done =>
    have e : s = t := by
      funext i
      have same {x y : T B} (e : Rounds 0 x y) : x = y := by cases e; rfl
      exact same (h i)
    rw [e]
    exact .done
  | @more i x y z u _ ih =>
    have step : ∀ k, ∃ w, Par (s k) w ∧ Rounds i w (t k) := by
      intro k
      have e := h k
      cases e with
      | more a b => exact ⟨_,a,b⟩
    exact .more (u.subst (fun k => (Classical.choose_spec (step k)).1))
      (ih (s := fun k => Classical.choose (step k))
        (fun k => (Classical.choose_spec (step k)).2))

def Tests (r : Nat) (m : T A) (winner : A) :=
  Rounds r (sub (fun _ => omegaTerm) m) omegaTerm ∧
  ∃ (K : Closed) (v : A → Closed), ¬Beta omegaTerm K ∧
    Beta (sub v m) K ∧ ∀ i, Beta (v i) K → i = winner

theorem exactly {w : A} (h : Tests r m w) : Rounds r m (var w) := by
  obtain ⟨a,K,v,k,b,p⟩ := h
  obtain ⟨u,l,e⟩ := pull (s := fun _ : A => omegaTerm) (fun _ => .inr rfl) a
  have act := subRed v (erase l)
  cases u with
  | var z =>
    have eq := p z (act.sound.symm.trans b)
    rw [eq] at l
    exact l
  | lam => cases e
  | app _ _ =>
    obtain ⟨d,f⟩ := T.app.inj e
    have same {t : T A} (ht : sub (fun _ => omegaTerm) t = Factor.self) :
        sub v t = Factor.self :=
      (normalUnchanged (s := fun _ => omegaTerm) (m := t)
        (by rw [ht]; rfl) (by intro _ k; cases k)).trans ht
    rw [sub,same d,same f] at act
    exact False.elim (k (act.sound.symm.trans b))

theorem diagonal {w : A} (K : Closed) (v : A → Closed) (k : ¬Beta omegaTerm K)
    (b : Beta (sub v m) K) (p : ∀ i, Beta (v i) K → i = w)
    (l : Beta (sub (fun _ => omegaTerm) m) omegaTerm) : ∃ r, Tests r m w := by
  obtain ⟨_,a,t⟩ := churchRosser.mp l
  rw [omegaControl.2.1 _ t] at a
  obtain ⟨r,h⟩ := count a
  exact ⟨r,h,K,v,k,b,p⟩

theorem instantiate {w : A} (b : Tests r m w) (g : r ≤ p)
    {z : T B} (a : Rounds p (s w) z) : Rounds p (sub s m) z := by
  classical
  let t (i : A) := if i = w then z else s i
  have v : ∀ i, Rounds p (s i) (t i) := by
    intro i
    by_cases e : i = w
    · subst i
      simpa only [t,if_pos rfl] using a
    · simp only [t,if_neg e]
      exact pad (i := 0) .done (Nat.zero_le _)
  have f := together (pad (exactly b) g) v
  simpa only [sub,t,if_pos rfl] using f

/-- All other inputs may be arbitrary. The tree along the chosen
    sequence of entries may have unbounded finite depth. -/
inductive Tree (p : Nat) (leaf : T B) : T B → Prop where
  | stop : Tree p leaf leaf
  | node {A : Type} {w : A} {m : T A} {r : Nat} {s : A → T B} :
      Tests r m w → r ≤ p → Tree p leaf (s w) → Tree p leaf (sub s m)

theorem shortcut {x y : T B} (h : Tree p y x) : Rounds p x y := by
  induction h with
  | stop => exact pad (i := 0) .done (Nat.zero_le _)
  | node b g _ ih => exact instantiate b g ih

theorem fullShortcut {x y z : T B} (h : Tree p y x) (q : Rounds p y z) :
    Rounds p x z := by
  induction h with
  | stop => exact q
  | node b g _ ih => exact instantiate b g ih

#print axioms exactly
#print axioms fullShortcut

def pair (x y : T B) : Bool → T B
  | false => x
  | true => y

def keep (m : T Bool) (x y : T B) := sub (pair x y) m
def chain (m : T Bool) (first last : T B) : Nat → T B
  | 0 => last
  | k+1 => keep m first (chain m first last k)

variable {op : T Bool} {K : Closed}

theorem reset (a : Closed) (neq : ¬Beta a K) (nk : ¬Beta omegaTerm K)
    (diag : Beta (keep op omegaTerm omegaTerm) omegaTerm)
    (out : Beta (keep op a K) K) : ∃ p, Tests p op true := by
  have ep : pair omegaTerm omegaTerm = fun _ => omegaTerm := by
    funext x; cases x <;> rfl
  rw [keep,ep] at diag
  apply diagonal K (pair a K) nk out _ diag
  intro i e
  cases i with
  | false => exact False.elim (neq e)
  | true => rfl

theorem repeated (h : Tests p op true) (x y : T B) (k : Nat) :
    Tree p y (chain op x y k) := by
  induction k with
  | zero => exact .stop
  | succ k ih => exact .node (s := pair x (chain op x y k)) h (Nat.le_refl _) ih

theorem strip {x y z : T B} (h : Rounds p x y) (a : Par x z) :
    ∃ w, Rounds p z w ∧ Par y w := by
  induction h generalizing z with
  | done => exact ⟨_,.done,a⟩
  | more b _ ih =>
    obtain ⟨_,r,s⟩ := b.diamond a
    obtain ⟨_,u,v⟩ := ih r
    exact ⟨_,.more s u,v⟩

theorem join {x y z : T B} (h : Rounds p x y) (a : Rounds r x z) :
    ∃ w, Rounds p z w ∧ Rounds r y w := by
  induction a generalizing y with
  | done => exact ⟨_,h,.done⟩
  | more b _ ih =>
    obtain ⟨_,r,s⟩ := strip h b
    obtain ⟨_,u,v⟩ := ih r
    exact ⟨_,u,.more s v⟩

theorem stays {u : T (Option Empty)} {t : Closed} (h : Red (lam u) t) :
    ∃ v, t = lam v := by
  generalize e : (lam u : Closed) = s at h
  induction h generalizing u with
  | refl => exact ⟨_,e.symm⟩
  | step a _ ih =>
    subst_vars
    cases a with
    | lam => exact ih rfl

def slow (h : Nat) (k : Closed) := Delay.point h (FrontierResearch.const k)

theorem slowCost {u : T (Option Empty)} (h : Nat) :
    Beta (slow h (lam u)) (lam u) ∧
    ∀ i, Compare i (slow h (lam u)) (lam u) → h ≤ i := by
  refine ⟨(Delay.fixed h (FrontierResearch.const (lam u))).symm.trans (constApply _ _),?_⟩
  intro i e
  obtain ⟨t,a,b⟩ := e
  obtain ⟨v,rfl⟩ := stays b
  obtain ⟨j,l,_⟩ := Delay.spent a
  omega

/-- Row inputs have only a long comparison. Every circuit length,
    even after any r rounds, has a short one to the official value. -/
theorem hidden {u : T (Option Empty)} (q : Tests p op true) (h : Nat) :
    ∃ c, Beta c (lam u) ∧ (∀ i, Compare i c (lam u) → h ≤ i) ∧
    ∀ n r z, Rounds r (chain op c (lam u) n) z →
      ∃ w, Rounds p z w ∧ Rounds r (lam u) w := by
  obtain ⟨e,t⟩ := slowCost (u := u) h
  exact ⟨_,e,t,fun n _ _ x => join (shortcut (repeated q _ _ n)) x⟩

#print axioms reset
#print axioms hidden
end Reset

```
