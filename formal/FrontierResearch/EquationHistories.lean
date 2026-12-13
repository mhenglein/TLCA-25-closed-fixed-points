import FrontierResearch.EquationStreams

/-! Simultaneous replacement of complete β histories. The safe
    right sides for the delayed search are genuine fixed points. -/
namespace FrontierResearch.EquationHistories
open T Data D Histories Equations EquationStreams RawChange.Ground
open DeedBox.Missed (transport)
open Injective (fst it)
local infixl:70 " ·ₗ " => T.app
variable {x y a b F G A B : Closed} {P : Closed → Prop} {R : Rel}

def Bad (G : Closed) (P : Closed → Prop) (x : Closed) :=
  ∃ y a b : Closed, Fixed G y ∧ Extend x y a b ∧ P (a ·ₗ b)

theorem searchBad (G : Closed) (p₀ : Search P) (t : Stable P) :
    Search (Bad G P) := by
  obtain ⟨f,g,test⟩ := p₀
  obtain ⟨h,hb,q⟩ := checkedSearch g
  let code := fun s => syntaxOf (Interpret.term (l s))
  let check := fun s => comparison.verify
    (p (p (p (syntaxOf G) (code s)) (code s)) (l (r s)))
  let run := fun x s => pick (check s) (h (p x (code s)) (r (r s))) (p z z)
  have u : Build (fun d => code (r d)) := Interpret.codeBuild.after (.left (.right .input))
  have j : Build (fun d => check (r d)) := comparison.build.after
    (.pair (.pair (.pair (.fixed _) u) u) (.left (.right (.right .input))))
  refine ⟨run,.casesD j (hb.two (.pair (.left .input) u)
    (.right (.right (.right .input)))) (.fixed _),?_⟩
  intro x
  constructor
  · rintro ⟨y,a,b,m,e,d⟩
    obtain ⟨i,k⟩ := Interpret.covers y
    obtain ⟨s,w⟩ := (comparison.correct _ _).mp (transport k.symm m)
    obtain ⟨l₁,l₂,v,u₁,eq,m₁,m₂⟩ := Equations.complete (Equations.replace k.symm e)
    obtain ⟨r₁,e₁⟩ := (test _).mp (t m₁.symm m₂.symm d)
    have b₁ : Checked f (x ·ₗ Interpret.term i) := ⟨l₁,l₂,r₁,by rw [eq]; exact e₁⟩
    obtain ⟨r₂,e₂⟩ := (q _).mp b₁
    refine ⟨p i (p s r₂),?_⟩
    change pick (comparison.verify (p (p (syntaxOf (G ·ₗ Interpret.term i))
      (syntaxOf (Interpret.term i))) s)) (h (syntaxOf (x ·ₗ Interpret.term i)) r₂) _ = z
    rw [w,e₂]; rfl
  · rintro ⟨s,e⟩
    unfold run at e
    cases c : check s with
    | p _ _ => rw [c] at e; cases e
    | z =>
      rw [c] at e
      let y := Interpret.term (l s)
      have fix : Fixed G y := (comparison.correct _ _).mpr ⟨_,c⟩
      obtain ⟨i,l,j,w⟩ := (q (x ·ₗ y)).mpr ⟨r (r s),e⟩
      obtain ⟨a,b,m,k⟩ := sound x y i l
      rw [m] at w
      exact ⟨y,a,b,fix,k,(test _).mpr ⟨_,w⟩⟩

/-- Any of the fixed right sides absorbs the delay. -/
theorem delayed (h : Beta x (it G n a)) (f : Fixed G y)
    (e : Extend x y A B) : Extend a y A B := by
  have k : Extend a y (it G n a) (it G n y) := by
    clear e h
    induction n with
    | zero => exact .add ⟨rfl,rfl⟩
    | succ _ ih => exact .apply (.base .refl) ih
  refine least (generated _) ?_ e
  rintro _ _ ⟨rfl,rfl⟩
  exact .chain (.base h) (.chain k (.base (Tail.fixedIter f _)))

theorem history (G : Closed) (d : Detects R) :
    ∃ s, Back G s ∧ ∀ t : Closed, Fixed G t → ∀ a b, R a b → ¬ Extend (s 0) t a b := by
  obtain ⟨P,v,t,dis,all⟩ := d
  obtain ⟨u,m⟩ := protect v dis
  have ok : Safe G u (Bad G P) := by
    rintro n x h ⟨y,a,b,f,e,bad⟩
    obtain ⟨_,_,l,j,avoid⟩ := m y a b (delayed h f e)
    exact avoid (t l.symm j.symm bad)
  obtain ⟨s,g,k,_⟩ := avoid listing (searchBad G v t) emptySearch ok
    (A := u) (B := u) (fun _ _ _ b => b)
  exact ⟨s,g,fun y f a b i e => k ⟨y,a,b,f,e,all _ _ i⟩⟩

/-- At each time store one whole column of entries. -/
abbrev store (F : Closed) := StreamGap.step (mapper F)
def row (s : Nat → Closed) (i j : Nat) := coord i (fst (s j))

variable {s : Nat → Closed} {w : Nat → Closed}

theorem backward (g : Back (store F) s) (i : Nat) : Back F (row s i) := by
  intro j
  exact (coordMap _ _ _).symm.trans (under betaTheory (StreamGap.heads g j) i)

/-- The single equation makes every row constant. One can then try to
    prescribe a fixed value independently for each row. -/
abbrev freeze (F : Closed) (s : Nat → Closed) := Extend (s 0) (store F ·ₗ s 0)
def impose (F : Closed) (s : Nat → Closed) (w : Nat → Closed) (a b : Closed) :=
  (a = s 0 ∧ b = store F ·ₗ s 0) ∨ ∃ i j, a = row s i j ∧ b = w i

def Independent (F : Closed) (s : Nat → Closed) (R : Rel) :=
  ∀ w : Nat → Closed, (∀ i, Fixed F (w i)) →
    ∀ a b, R a b → ¬ Gen (impose F s w) a b

theorem included (e : freeze F s a b) (w : Nat → Closed) :
    Gen (impose F s w) a b :=
  least (generated _) (fun h => .add (.inl h)) e

theorem constantRow (g : Back (store F) s) (i j : Nat) :
    freeze F s (row s i j) (row s i 0) := by
  have same (k : Nat) : freeze F s (s k) (s 0) := by
    induction k with
    | zero => exact .base .refl
    | succ k ih =>
      have e : freeze F s (s k) (store F ·ₗ s 0) := .chain ih (.add ⟨rfl,rfl⟩)
      have u := (Beta.app (StreamGap.split g k) .refl).trans (Injective.sndBox _ _)
      have v := (Beta.app (StreamGap.run (mapper F) (s 0)) .refl).trans (Injective.sndBox _ _)
      exact along (generated _) (.apply e (.base .refl)) u v
  exact under (generated _) (.apply (same j) (.base .refl)) i

theorem fixedRow (g : Back (store F) s) (i : Nat) :
    freeze F s (F ·ₗ row s i 0) (row s i 0) :=
  .chain (.apply (.base .refl) (.flip (constantRow g i 1))) (.base (backward g i 0))

/-- Every finite set of indices can be assigned at *all* times, using
    the genuine fixed point which repeats a suitable finite prefix. -/
theorem realize (g : Back (store F) s) (all : ∀ i, Fixed F (w i))
    (e : Gen (impose F s w) a b) :
    ∃ t, Fixed (store F) t ∧ Extend (s 0) t a b := by
  let P := fun i (r : Rel) => r (s 0) (store F ·ₗ s 0) ∧ ∀ j, r (row s i j) (w i)
  have req : ∀ a b, impose F s w a b → ∃ i, ∀ r : Rel, Theory r → P i r → r a b := by
    rintro _ _ (⟨rfl,rfl⟩ | ⟨i,j,rfl,rfl⟩)
    · exact ⟨0,fun _ _ u => u.1⟩
    · exact ⟨i,fun _ _ u => u.2 j⟩
  obtain ⟨n,h⟩ := finiteUse e P req
  let t := fill (point (mapper F)) n w
  have f : Fixed (mapper F) t := fillFixed _ (pointFixed _) n w all
  let v := StreamGap.repeatOf t
  have k : Fixed (store F) v := StreamGap.stable f
  have r : Extend (s 0) v (s 0) v := .add ⟨rfl,rfl⟩
  refine ⟨v,k,h _ (generated _) ?_⟩
  intro i l
  refine ⟨.chain r (.chain (.base k.symm) (.flip (.apply (.base .refl) r))),?_⟩
  intro j
  have u : Extend (s 0) v (fst (s j)) t :=
    along (generated _) (context (generated _) (StreamGap.atIndex j) r)
      (StreamGap.readAt g j) (StreamGap.constantAt f j)
  exact .chain (under (generated _) u i) (.base (reads _ w l))

theorem independent (F : Closed) (d : Detects R) :
    ∃ s, Back (store F) s ∧ Independent F s R := by
  obtain ⟨s,g,h⟩ := history (store F) d
  refine ⟨s,g,?_⟩
  intro w all a b r e
  obtain ⟨t,k,l⟩ := realize g all e
  exact h t k a b r l

theorem separate (h : Independent F s R) (p : Fixed F A) (q : Fixed F B) (d : R A B)
    (i j : Nat) (e : freeze F s (row s i 0) (row s j 0)) : i = j := by
  apply Classical.byContradiction
  intro n
  let w := fun k : Nat => if k = i then A else B
  have all (k) : Fixed F (w k) := by
    unfold w
    split
    · exact p
    · exact q
  have f (k) : Gen (impose F s w) (row s k 0) (w k) := .add (.inr ⟨k,0,rfl,rfl⟩)
  have u : Gen (impose F s w) (row s i 0) A := by simpa only [w,if_true] using f i
  have v : Gen (impose F s w) (row s j 0) B := by
    simpa only [w,if_neg (Ne.symm n)] using f j
  exact h w all A B d (.chain (.flip u) (.chain (included e w) v))

theorem frozenIter (g : Back (store F) s) (i n : Nat) :
    freeze F s (it F n (row s i 0)) (row s i 0) := by
  induction n with
  | zero => exact .base .refl
  | succ n ih => exact .chain (.apply (.base .refl) ih) (fixedRow g i)

theorem components (g : Back (store F) s) (h : Independent F s R)
    (p : Fixed F A) (q : Fixed F B) (d : R A B)
    (i j : Nat) (e : Meet F (row s i 0) (row s j 0)) : i = j := by
  obtain ⟨k,l,r⟩ := e
  exact separate h p q d i j
    (.chain (.flip (frozenIter g i k)) (.chain (.base r) (frozenIter g j l)))

theorem noOld (h : Independent F s (Different F)) (p : Fixed F A)
    (q : Fixed F B) (n : ¬ Beta A B) (i : Nat) (f : Fixed F a)
    (e : freeze F s (row s i 0) a) : False := by
  have same (c : Closed) (k : Fixed F c) : Beta c a := by
    apply Classical.byContradiction
    intro d
    exact h (fun _ => c) (fun _ => k) c a ⟨k,f,d⟩
      (.chain (.flip (.add (.inr ⟨i,0,rfl,rfl⟩))) (included e _))
  exact n ((same A p).trans (same B q).symm)

theorem noEnd (g : Back (store F) s) (h : Independent F s (Different F))
    (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B) (i : Nat) : ¬ Ends F (row s i 0) := by
  rintro ⟨a,f,k,l,e⟩
  exact noOld h p q n i f
    (.chain (.flip (frozenIter g i k)) (.base (e.trans (Tail.fixedIter f l))))

/-- Unconditional control. Protect a named pair through every assignment.
    There may be other fixed classes which are identified. -/
theorem pair (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B) :
    ∃ s, Back (store F) s ∧
      (∀ i, Back F (row s i)) ∧
      (∀ w, (∀ i, Fixed F (w i)) → ¬ Gen (impose F s w) A B) ∧
      (∀ i j, freeze F s (row s i 0) (row s j 0) → i = j) ∧
      ∀ i j, Meet F (row s i 0) (row s j 0) → i = j := by
  have d : ∀ ab ∈ [(A,B)], ¬ Beta ab.1 ab.2 := by
    intro ab r
    have e := List.mem_singleton.mp r
    rw [e]; exact n
  obtain ⟨s,g,h⟩ := independent F (pairsTest _ d)
  exact ⟨s,g,backward g,fun w k => h w k A B (.head _),
    separate h p q (.head _),components g h p q (.head _)⟩

/-- All the histories are fixed in one extension. In β each belongs
    to its own component which contains no fixed point. -/
theorem finite (fin : ¬ Infinite F) (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B) :
    ∃ s, Back (store F) s ∧ Independent F s (Different F) ∧
      (∀ i, Back F (row s i)) ∧ (∀ i, ¬ Ends F (row s i 0)) ∧
      (∀ i j, Meet F (row s i 0) (row s j 0) → i = j) ∧
      (∀ i, freeze F s (F ·ₗ row s i 0) (row s i 0)) ∧
      (∀ i j, freeze F s (row s i 0) (row s j 0) → i = j) ∧
      ∀ i a, Fixed F a → ¬ freeze F s (row s i 0) a := by
  obtain ⟨s,g,h⟩ := independent F (finiteTest fin)
  have d : Different F A B := ⟨p,q,n⟩
  exact ⟨s,g,h,backward g,noEnd g h p q n,components g h p q d,fixedRow g,
    separate h p q d,fun i _ f => noOld h p q n i f⟩

/-- The matching restriction on assignments is forced already by β.
    Two times in a single history cannot receive different fixed values. -/
theorem conflict {r : Rel} (k : Theory r) (g : Back F s) (p : Fixed F A)
    (q : Fixed F B) (i j : Nat) (u : r (s i) A) (v : r (s j) B) : r A B := by
  have atZero (t : Closed) (m : Fixed F t) (l : Nat) (e : r (s l) t) : r (s 0) t := by
    have h (n : Nat) : r (it F n (s l)) (it F n t) := by
      induction n with
      | zero => exact e
      | succ _ ih => exact context k F ih
    have z := g.history 0 l
    rw [Nat.zero_add] at z
    exact along k (h l) z (Tail.fixedIter m _)
  exact k.chain (k.flip (atZero _ p i u)) (atZero _ q j v)

def AssignRows (x : Nat → Nat → Closed) (w : Nat → Closed) (a b : Closed) :=
  ∃ i j, a = x i j ∧ b = w i

def Collision (F : Closed) (x : Nat → Nat → Closed) :=
  ∃ w : Nat → Closed, (∀ i, Fixed F (w i)) ∧
    ∃ a b, Different F a b ∧ Gen (AssignRows x w) a b

/-- This sufficient condition uses only the row equations. It refers
    neither to the stream code nor to the extra equation on the code. -/
theorem infinite (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B)
    (h : ∀ x : Nat → Nat → Closed, (∀ i, Back F (x i)) →
      (∀ i j, Meet F (x i 0) (x j 0) → i = j) → Collision F x) :
    Infinite F := by
  apply Classical.byContradiction
  intro fin
  obtain ⟨s,_,k,b,_,m,_⟩ := finite fin p q n
  obtain ⟨w,d,a,c,r,e⟩ := h (row s) b m
  exact k w d a c r (least (generated _) (fun u => .add (.inr u)) e)

/-- A fixed pair with the return property supplies a collision from
    just one row, even without any assumptions on the array. -/
theorem returning (p : Fixed F A) (q : Fixed F B) (n : ¬ Beta A B)
    (u : Pointwise.Returns F A B) (x : Nat → Nat → Closed) : Collision F x := by
  obtain ⟨h,e,d,k⟩ := u (x 0 0)
  have one (c : Closed) (f : Fixed F c) (m : Beta (h ·ₗ c) c) (l : ¬ Beta (h ·ₗ x 0 0) c) :
      Collision F x :=
    ⟨fun _ => c,fun _ => f,_,c,⟨k,f,l⟩,
      .chain (.apply (.base .refl) (.add ⟨0,0,rfl,rfl⟩)) (.base m)⟩
  by_cases v : Beta (h ·ₗ x 0 0) A
  · exact one _ q d (fun t => n (v.symm.trans t))
  · exact one _ p e v

theorem omega (x : Nat → Nat → Closed) : Collision Factor.omegaTerm x := by
  obtain ⟨u,f,d,k⟩ := Rigid.Return.positive
  exact returning (f 0) (f 1) (fun t => Nat.zero_ne_one (d 0 1 t)) (k 0 1) x

/-- A closed context with a distinguished variable, which may occur
    under any number of binders, any number of times. No η rule. -/
theorem inContext {r : Rel} (k : Theory r) (e : r a b) (u : T (Option Empty)) :
    r (sub (plug a) u) (sub (plug b) u) :=
  along k (context k (lam u) e) .root .root

/-- The history equation implies the earlier stream equation on its
    initial column. This does not assume a history for an arbitrary Z. -/
theorem firstColumn (e : Extra F (fst (s 0)) a b) : freeze F s a b := by
  have u : freeze F s (s 0) (store F ·ₗ s 0) := .add ⟨rfl,rfl⟩
  have h : Beta (fst (store F ·ₗ s 0)) (mapper F ·ₗ fst (s 0)) :=
    (Beta.app (StreamGap.run _ _) .refl).trans (Injective.fstBox _ _)
  refine least (generated _) ?_ e
  rintro _ _ ⟨rfl,rfl⟩
  exact .chain (.apply u (.base .refl)) (.base h)

end FrontierResearch.EquationHistories
