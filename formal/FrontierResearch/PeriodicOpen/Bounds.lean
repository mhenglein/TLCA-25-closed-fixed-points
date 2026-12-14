import FrontierResearch.Generator
import FrontierResearch.Order
import FrontierResearch.Directed.Budget

/-! Test open equality by one rigid closed substitution at a time.
    A bound on one path suffices when the other path carries a different tag. -/
namespace FrontierResearch.PeriodicOpen.Bounds
open T Relevant Recurrence Directed.Budget Bohm
set_option autoImplicit false
variable {A B : Type} {m n : T A} {s : A → T B} {i j k l : Nat}

theorem positive (m : T A) : 1 ≤ nodes m := by
  cases m <;> simp [nodes]

theorem subBound (m : T A) (p : 1 ≤ k) (a : ∀ x, nodes (s x) ≤ k) :
    nodes (sub s m) ≤ nodes m * k := by
  induction m generalizing B with
  | var x => simpa [sub,nodes] using a x
  | app u v ih jh =>
    rw [sub,nodes,nodes,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add (ih a) (jh a)) p
  | lam u ih =>
    rw [sub,nodes,nodes,Nat.add_mul,Nat.one_mul]
    refine Nat.add_le_add (ih ?_) p
    rintro (_|x)
    · exact p
    · rw [up,nodesRen]; exact a x

theorem monoPow (h : i ≤ j) : 4 ^ i ≤ (4 : Nat) ^ j :=
  Nat.pow_le_pow_right (by decide) h

theorem parBound (h : Par m n) : nodes n ≤ 4 ^ nodes m := by
  induction h with
  | var => simp [nodes]
  | @lam _ u x a ih =>
    rw [nodes,nodes,Nat.pow_succ]
    have p := positive x
    omega
  | @app _ u v x y a b ih jh =>
    rw [nodes,nodes,Nat.pow_succ]
    have c := Nat.le_trans ih (monoPow (Nat.le_add_right (nodes u) (nodes v)))
    have d := Nat.le_trans jh (monoPow (Nat.le_add_left (nodes v) (nodes u)))
    have f := positive x
    omega
  | @root _ u x v y a b ih jh =>
    have d : ∀ z, nodes (plug y z) ≤ nodes y := by
      rintro (_|z)
      · exact Nat.le_refl _
      · exact positive y
    apply Nat.le_trans (subBound x (positive y) d)
    apply Nat.le_trans (Nat.mul_le_mul ih jh)
    rw [← Nat.pow_add,nodes,nodes]
    exact monoPow (by omega)

def bound : Nat → Nat → Nat
  | 0, n => n
  | b+1, n => bound b (4 ^ n)

theorem roundsBound (h : Rounds k m n) (a : nodes m ≤ l) : nodes n ≤ bound k l := by
  induction h generalizing l with
  | done => exact a
  | more h _ ih => exact ih (Nat.le_trans (parBound h) (monoPow a))

theorem pullRounds (a : Filling i s) {z : T B} (h : Rounds k (sub s m) z) :
    ∃ r, Rounds k m r ∧ sub s r = z := by
  generalize e : sub s m = y at h
  induction h generalizing m with
  | done => exact ⟨_,.done,e⟩
  | more p _ ih =>
    rw [← e] at p
    obtain ⟨_,b,k⟩ := a.step p
    obtain ⟨_,c,d⟩ := ih k
    exact ⟨_,.more b c,d⟩

/-- No copy of the closed marker at any depth. -/
def Clear (i : Nat) {A : Type} : T A → Prop
  | var _ => True
  | lam b => Clear i b
  | app u v => app u v ≠ mark i ∧ Clear i u ∧ Clear i v

theorem clearSpine (x : A) (i j : Nat) : Clear i (spine x j) := by
  induction j with
  | zero => exact True.intro
  | succ _ ih => exact ⟨(fun h => nomatch h),True.intro,ih⟩

theorem clearBody (i j : Nat) :
    Clear i (Relevant.omega : T A) ∧ Clear i (lam (numeral j) : T A) :=
  ⟨⟨(fun h => nomatch h),clearSpine _ _ _,clearSpine _ _ _⟩, clearSpine _ _ _⟩

theorem clearMark (d : i ≠ j) : Clear j (mark i : T A) :=
  ⟨fun h => d (spineInj _ _ _ (lam.inj (lam.inj (app.inj h).2))), clearBody j i⟩

theorem sizeClear (a : Filling i s) (e : Clear i (sub s m)) :
    nodes m = nodes (sub s m) := by
  induction m generalizing B with
  | var x =>
    rcases a x with ⟨y,h⟩|h
    · rw [sub,h]; rfl
    rw [sub,h] at e
    exact False.elim (e.1 rfl)
  | lam b ih => rw [sub,nodes,nodes,ih a.lift e]
  | app u v ih jh => rw [sub,nodes,nodes,ih a e.2.1,jh a e.2.2]

/-- An entire marker assembled at an application node costs more than j
    nodes before filling. Neither child can have used a marker. -/
theorem manufactured {u v : T A} (a : Filling i s)
    (e : sub s (app u v) = mark j) : j < nodes (app u v) := by
  obtain ⟨b,c⟩ := app.inj e
  have f := clearBody (A := B) i j
  rw [← b, ← c] at f
  rw [nodes,sizeClear a f.2,c,nodes]
  have t : j < nodes (numeral j : T (Option B)) := tagLarge j
  omega

theorem avoid (a : Filling i s) (d : i ≠ j) (h : nodes m ≤ j) : Clear j (sub s m) := by
  induction m generalizing B with
  | var x =>
    rcases a x with ⟨y,e⟩|e
    · rw [sub,e]; exact True.intro
    rw [sub,e]; exact clearMark d
  | lam b ih =>
    rw [nodes] at h
    exact ih a.lift (by omega)
  | app u v ih jh =>
    refine ⟨fun e => Nat.not_lt_of_le h (manufactured a e),?_⟩
    rw [nodes] at h
    exact ⟨ih a (by omega),jh a (by omega)⟩

theorem carries {x : A} (a : s x = mark i) (u : Uses x m) : ¬ Clear i (sub s m) := by
  induction m generalizing B with
  | var y =>
    cases (show x = y from u)
    rw [sub,a]
    exact fun e => e.1 rfl
  | lam b ih => exact ih (s := up s) (by rw [up,a,markRen]) u
  | app l r ih jh =>
    intro h
    rcases u with u|u
    · exact ih a u h.2.1
    · exact jh a u h.2.2

theorem upInj (a : Filling i s) (inj : ∀ x y, s x = s y → x = y) :
    ∀ x y, up s x = up s y → x = y := by
  rintro (_|x) (_|y) e
  · rfl
  · rcases a y with ⟨z,h⟩|h <;> rw [up,up,h] at e <;> cases e
  · rcases a x with ⟨z,h⟩|h <;> rw [up,up,h] at e <;> cases e
  · exact congrArg some (inj x y (Generator.renInj some (fun _ _ => Option.some.inj) e))

theorem noMatch {x : A} {u v : T A} (a : Filling i s) (h : nodes (app u v) ≤ i)
    (e : sub s (app u v) = s x) : False := by
  rcases a x with ⟨_,b⟩|b
  · rw [b] at e; cases e
  exact Nat.not_lt_of_le h (manufactured a (e.trans b))

theorem smallInj (a : Filling i s) (inj : ∀ x y, s x = s y → x = y)
    (u : nodes m ≤ i) (v : nodes n ≤ i) (e : sub s m = sub s n) : m = n := by
  induction m generalizing B with
  | var x =>
    cases n with
    | var y => exact congrArg var (inj _ _ e)
    | app => exact False.elim (noMatch (x := x) a v e.symm)
    | lam => rcases a x with ⟨_,b⟩|b <;> rw [sub,b] at e <;> cases e
  | lam b ih =>
    obtain ⟨_,rfl⟩ := a.head e.symm
    rw [nodes] at u v
    exact congrArg lam (ih a.lift (upInj a inj) (by omega) (by omega) (lam.inj e))
  | app b c ih jh =>
    cases n with
    | var x => exact False.elim (noMatch (x := x) a u e)
    | lam => cases e
    | app d f =>
      rw [nodes] at u v
      rw [ih a inj (n := d) (by omega) (by omega) (app.inj e).1,
          jh a inj (n := f) (by omega) (by omega) (app.inj e).2]

def atMark (i : Nat) (m : T Unit) : Closed := sub (fun _ => mark i) m

theorem fillMark (i : Nat) : Filling i (fun _ : Unit => (mark i : Closed)) :=
  fun _ => .inr rfl

def Meet (k l : Nat) (m n : T A) := ∃ z, Rounds k m z ∧ Rounds l n z

variable {p q : T Unit}

theorem test (u : bound k (nodes p) ≤ i) (v : bound l (nodes q) ≤ i) :
    Meet k l (atMark i p) (atMark i q) ↔ Meet k l p q := by
  constructor
  · rintro ⟨_,b,c⟩
    obtain ⟨_,e,rfl⟩ := pullRounds (fillMark i) b
    obtain ⟨_,f,g⟩ := pullRounds (fillMark i) c
    have d := smallInj (fillMark i) (by rintro ⟨⟩ ⟨⟩ _; rfl)
      (Nat.le_trans (roundsBound f (Nat.le_refl _)) v)
      (Nat.le_trans (roundsBound e (Nat.le_refl _)) u) g
    cases d
    exact ⟨_,e,f⟩
  · rintro ⟨z,e,f⟩
    have h : ∀ {x y}, Par x y → Par (atMark i x) (atMark i y) :=
      fun d => d.subst (fun _ => .refl _)
    exact ⟨_,Directed.Budget.map _ h e,Directed.Budget.map _ h f⟩

theorem uniform :
    Beta p q ↔ ∃ k l, ∀ r, ∃ i, r ≤ i ∧ Meet k l (atMark i p) (atMark i q) := by
  constructor
  · intro h
    obtain ⟨_,a,b⟩ := churchRosser.mp h
    obtain ⟨k,c⟩ := count a
    obtain ⟨l,d⟩ := count b
    refine ⟨k,l,fun r => ⟨max r (max (bound k (nodes p)) (bound l (nodes q))),by omega,?_⟩⟩
    exact (test (by omega) (by omega)).mpr ⟨_,c,d⟩
  · rintro ⟨k,l,h⟩
    obtain ⟨i,w,a⟩ := h (max (bound k (nodes p)) (bound l (nodes q)))
    obtain ⟨_,b,c⟩ := (test (by omega) (by omega)).mp a
    exact (erase b).sound.trans (erase c).sound.symm

theorem disappears (h : ¬ Uses () p) : ∃ W : Closed, p = closedIn W := by
  refine ⟨sub (fun _ => ident) p,?_⟩
  rw [closedIn,renSub]
  exact (subId p).symm.trans (Order.subAgree (by rintro ⟨⟩ u; exact False.elim (h u)))

/-- Only the first path is bounded. Its index may depend on the second. -/
theorem directed (d : i ≠ j) (u : bound k (nodes p) ≤ j)
    (h : Compare k (atMark i p) (atMark j q)) :
    ∃ W : Closed, Beta q (closedIn W) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,f,rfl⟩ := pullRounds (fillMark i) a
  obtain ⟨t,g,e⟩ := (fillMark j).pull b
  have c := avoid (fillMark i) d (Nat.le_trans (roundsBound f (Nat.le_refl _)) u)
  rw [← e] at c
  have v : ¬ Uses () t := fun w => carries (s := fun _ => (mark j : Closed)) rfl w c
  obtain ⟨W,rfl⟩ := disappears v
  exact ⟨_,g.sound⟩

theorem directedIff :
    (∃ W : Closed, Beta p (closedIn W)) ↔
    ∃ k, ∀ r, ∃ i j, i ≠ j ∧ r ≤ j ∧ Compare k (atMark i p) (atMark j p) := by
  constructor
  · rintro ⟨W,h⟩
    obtain ⟨_,a,b⟩ := churchRosser.mp h
    obtain ⟨k,f⟩ := count a
    obtain ⟨z,_,e⟩ := unrename W b
    rw [e] at f
    have t (i : Nat) : Rounds k (atMark i p) z := by
      have q := Directed.Budget.map (atMark i) (fun h => Par.subst h (fun _ => .refl _)) f
      change Rounds _ _ (sub _ (closedIn z)) at q
      rw [closedSub,closedSelf] at q
      exact q
    exact ⟨k,fun r => ⟨r,r+1,by omega,by omega,z,t _,erase (t _)⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨_,_,d,a,b⟩ := h (bound k (nodes p))
    exact directed d a b

end FrontierResearch.PeriodicOpen.Bounds
