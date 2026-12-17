"""Can a single linear round budget align the full set of openings?"""
print(r"""import FrontierResearch.JoinCost.Expose
open FrontierResearch FrontierResearch.T FrontierResearch.FastestPoint.Development
open FrontierResearch.Directed.Budget
set_option autoImplicit false
namespace Readings
variable {A B C : Type} {m n p q : T A} {i j k : Nat}

def run (u : T A) : Nat → T A
  | 0 => u
  | d+1 => dev (run u d)

theorem plus (u : T A) (a b : Nat) : run u (a+b) = run (run u a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,run,run,ih]

theorem keep (h : Rounds i m n) : Rounds i (dev m) (dev n) :=
  Directed.Budget.map dev (fun w => finish (finish w)) h

theorem hold (h : Rounds i m n) (b : Nat) : Rounds i (run m b) (run n b) := by
  induction b with
  | zero => exact h
  | succ _ ih => exact keep ih

theorem advance (h : Rounds i m n) : Rounds i n (run m i) := by
  induction h with
  | done => exact .done
  | @more i m n p a _ ih =>
    have u : Rounds 1 n (dev m) := .more (finish a) .done
    have v := append ih (hold u i)
    rw [←show run m 1 = dev m from rfl,←plus,Nat.add_comm 1] at v
    exact v

theorem actual (u : T A) (i : Nat) : Rounds i u (run u i) := by
  induction i with
  | zero => exact .done
  | succ i ih => exact append ih (.more (all _) .done : Rounds 1 _ _)

def Meet (i : Nat) (u v : T A) := ∃ w, Rounds i u w ∧ Rounds i v w

theorem Meet.flip (h : Meet i m n) : Meet i n m := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,b,a⟩

theorem Meet.toRun (h : Meet i m n) : Rounds (i+i) n (run m i) := by
  obtain ⟨_,a,b⟩ := h
  exact append b (advance a)

theorem Meet.cone (h : Meet i m n) (s : Rounds j n p) :
    Rounds (j+(i+i)) p (run m (i+j)) := by
  rw [plus]
  exact append (advance s) (hold h.toRun j)

theorem Meet.back (h : Meet i m n) (b : Nat) :
    Rounds (i+i) (run m (i+b)) (run n (i+b+i)) := by
  rw [show i+b+i = i+(i+b) by omega,plus n]
  exact hold h.flip.toRun _

theorem strip (h : Rounds i m n) (s : Par m p) :
    ∃ u, Rounds i p u ∧ Par n u := by
  induction h generalizing p with
  | done => exact ⟨_,.done,s⟩
  | more a _ ih =>
    obtain ⟨_,w,z⟩ := a.diamond s
    obtain ⟨_,u,v⟩ := ih w
    exact ⟨_,.more z u,v⟩

theorem grid (h : Rounds i m n) (s : Rounds j m p) :
    ∃ u, Rounds i p u ∧ Rounds j n u := by
  induction s generalizing n with
  | done => exact ⟨_,h,.done⟩
  | more a _ ih =>
    obtain ⟨_,w,z⟩ := strip h a
    obtain ⟨_,u,v⟩ := ih w
    exact ⟨_,u,.more z v⟩

theorem Meet.chain (h : Meet i m n) (s : Meet j n p) : Meet (i+j) m p := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,u,v⟩ := s
  obtain ⟨_,l,r⟩ := grid b u
  have d := append v l
  rw [Nat.add_comm] at d
  exact ⟨_,append a r,d⟩

theorem Meet.fill (h : Meet i m n) (s : A → T B) :
    Meet i (sub s m) (sub s n) := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,Directed.Budget.map (sub s) (fun k => k.subst (fun _ => .refl _)) a,
           Directed.Budget.map (sub s) (fun k => k.subst (fun _ => .refl _)) b⟩

def Silent (y : T B) : Prop := ∀ t, ¬Red y (lam t)

theorem Silent.step {u v : T B} (h : Silent u) (r : Par u v) : Silent v :=
  fun _ k => h _ (.step r k)

theorem commute {s : A → T B} (ok : ∀ x, Silent (s x)) (t : T A) (n : Nat) :
    run (sub s t) n = sub (fun x => run (s x) n) (run t n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : ∀ x, Factor.absHead (run (s x) n) = false := by
      intro x
      cases e : run (s x) n with
      | var | app => rfl
      | lam b =>
        have u := erase (actual (s x) n)
        rw [e] at u
        exact (ok _ _ u).elim
    rw [run,ih,JoinCost.Expose.commute a]
    rfl

-- Any number of assignments use one and the same run of the open template.
theorem same {t : T A} {s : C → A → T B} {goal endpoint : C → T B}
    (ok : ∀ c x, Silent (s c x))
    (cost : ∀ c, Meet i (sub (s c) t) (goal c))
    (choice : ∀ c, Rounds j (goal c) (endpoint c)) :
    ∀ c, Rounds (j+(i+i)) (endpoint c)
      (sub (fun x => run (s c x) (i+j)) (run t (i+j))) := by
  intro c
  rw [←commute (ok c)]
  exact (cost c).cone (choice c)

theorem batch {s t : A → T B} (h : ∀ x, Rounds i (s x) (t x)) (u : T A) :
    Rounds i (sub s u) (sub t u) := by
  induction i generalizing s with
  | zero =>
    have e : s = t := by
      funext x
      have aux : ∀ {a b : T B}, Rounds 0 a b → a = b := by
        intro a b r; cases r; rfl
      exact aux (h x)
    rw [e]
    exact .done
  | succ i ih =>
    have k : ∀ x, ∃ y, Par (s x) y ∧ Rounds i y (t x) := by
      intro x
      cases h x with
      | more a b => exact ⟨_,a,b⟩
    apply Steps.more ((Par.refl u).subst (fun x => (Classical.choose_spec (k x)).1))
    exact ih (fun x => (Classical.choose_spec (k x)).2)

theorem together {s t : A → T B} (h : ∀ x, Meet i (s x) (t x)) (u : T A) :
    Meet i (sub s u) (sub t u) :=
  ⟨_,batch (fun x => (Classical.choose_spec (h x)).1) u,
      batch (fun x => (Classical.choose_spec (h x)).2) u⟩

def many (g : T A) (x : T Unit) : T Unit := sub (fun _ => x) g

def forest (g : T A) (start : T Unit) : Nat → T (List A)
  | 0 => sub (fun _ => var []) start
  | n+1 => sub (fun w => ren (fun i => i :: w) g) (forest g start n)

def z : T Unit := var ()
variable [DecidableEq A]

def axis (y : T Unit) (i : A) (a : A) : T Unit := if a = i then z else y

omit [DecidableEq A] in
theorem uniform {g : T A} {start y : T Unit} {c : Nat}
    (step : Meet c (many g y) y)
    (base : Meet c (many start y) y) (n : Nat) :
    Meet ((n+1)*c) (many (forest g start n) y) y := by
  induction n with
  | zero =>
    simpa [forest,many,subSub,sub] using base
  | succ n ih =>
    unfold many at ih ⊢
    rw [forest,subSub,Nat.succ_mul,Nat.add_comm _ c]
    refine Meet.chain (together ?_ _) ih
    intro x
    rw [subRen]
    exact step

theorem word {g : T A} {start y : T Unit} {c : Nat} {targets : Nat → T Unit}
    (closed : ∀ v : T Unit, sub (fun _ => v) y = y)
    (old : Meet c (many g y) y)
    (base : start = targets 0)
    (step : ∀ n a, Meet c (many (targets n) (sub (axis y a) g)) (targets (n+1)))
    (w : List A) :
    Meet (w.length*(c+c)) (sub (axis y w) (forest g start w.length)) (targets w.length) := by
  classical
  induction w with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,forest,subSub,sub]
    have h : (fun _ : Unit => axis y ([] : List A) []) = var := by
      funext x; cases x; simp [axis,z]
    rw [h,subId,base]
    exact ⟨_,.done,.done⟩
  | cons a w ih =>
    let b := sub (axis y a) g
    have q := ih.fill (fun _ => b)
    rw [subSub] at q
    simp only [List.length_cons,forest,subSub]
    rw [Nat.succ_mul, Nat.add_comm _ (c+c),
        show c+c+w.length*(c+c) = c+(w.length*(c+c)+c) by omega]
    refine Meet.chain (together ?_ _) (q.chain (step _ a))
    intro v
    rw [subRen]
    by_cases e : v = w
    · subst v
      have f : (fun i => axis y (a::w) (i::w)) = axis y a := by
        funext i; simp [axis]
      rw [f]
      have t : axis y w w = z := by simp [axis]
      rw [t]
      exact ⟨_,pad .done (Nat.zero_le _),pad .done (Nat.zero_le _)⟩
    · have f : (fun i => axis y (a::w) (i::v)) = (fun _ => y) := by
        funext i; simp [axis,e]
      have t : axis y w v = y := by simp [axis,e]
      rw [f,t,closed]
      exact old

open FrontierResearch.OpenLabels.Fill (Fills pullStep)

-- One instance selects a particular group, other fillings stay literal.
omit [DecidableEq A] in
theorem later {s : A → Option Closed} (h : Fills s m n) (r : Rounds i n p) :
    ∃ t, Rounds i m t ∧ Fills s t p := by
  induction r generalizing m with
  | done => exact ⟨_,.done,h⟩
  | more a _ ih =>
    obtain ⟨_,b,k⟩ := pullStep h a
    obtain ⟨_,d,e⟩ := ih k
    exact ⟨_,.more b d,e⟩

omit [DecidableEq A] in
theorem outside {a : T A} {s : A → Option Closed} (h : Fills s m n)
    (r : Rounds (i+i) n q) (d : Rounds k q p)
    (j₀ : Rounds (j+(i+i)) a m)
    (prop : T A → Prop) (needed : ∀ t, Red a t → prop t) :
    ∃ t, Rounds (j+4*i+k) a t ∧ Fills s t p ∧ prop t := by
  obtain ⟨_,b,u⟩ := later h (append r d)
  rw [show j+4*i+k = j+(i+i)+(i+i+k) by omega]
  exact ⟨_,append j₀ b,u,needed _ (erase (append j₀ b))⟩

#print axioms advance
#print axioms Meet.toRun
#print axioms Meet.cone
#print axioms Meet.back
#print axioms Meet.chain
#print axioms commute
#print axioms same
#print axioms together
#print axioms uniform
#print axioms word
#print axioms later
#print axioms outside
end Readings""")
