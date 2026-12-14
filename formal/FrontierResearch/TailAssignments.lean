import FrontierResearch.PeriodicRows

/-! One array works on every suffix. At row k add test k. Carry an
    earlier test forward by charging the chosen start to the left of a
    pair, with the remaining equations encoded by the right component. -/
set_option autoImplicit false
namespace FrontierResearch.TailAssignments
open Factor (I)
open T Data D Histories Equations EquationStreams RawChange.Ground
open EquationHistories (store row)
open Injective (box fst snd Periodic)
open PeriodicRows (Cycles SafeRows)
local infixl:70 " ·ₗ " => T.app

/-- The search reads the two children separately. No search for the
    complement of β is assumed. -/
structure Test where
  pred : Closed → Prop
  scan : Search pred
  stable : Stable pred
  valid : ∀ a b : Closed, Beta a b → ¬ pred (a ·ₗ b)

abbrev Hit (P : Test) (a b : Closed) := P.pred (a ·ₗ b)

def either (P Q : Test) : Test where
  pred w := P.pred w ∨ Q.pred w
  scan := P.scan.union Q.scan
  stable u v := Or.imp (P.stable u v) (Q.stable u v)
  valid a b e w := Or.elim w (P.valid a b e) (Q.valid a b e)

variable {x y a b F G u v : Closed} {P Q : Test}

theorem move (l : Beta u x) (r : Beta v y) (h : Extend u v a b) :
    Extend x y a b := by
  refine least (generated _) ?_ h
  rintro _ _ ⟨rfl,rfl⟩
  exact .chain (.base l) (.chain (.add ⟨rfl,rfl⟩) (.base r.symm))

def Fails (P : Test) (x y : Closed) :=
  ∃ a b, Extend x y a b ∧ Hit P a b

/-- Reuse the proof checker for a single added equation. -/
theorem scanFailure (P : Test) :
    ∃ f, Build (pack2 f) ∧ ∀ x y,
      Fails P x y ↔ ∃ s, f (p (syntaxOf x) (syntaxOf y)) s = z := by
  obtain ⟨h,hb,ht⟩ := P.scan
  obtain ⟨f,fb,ft⟩ := checkedSearch hb
  refine ⟨f,fb,?_⟩
  intro x y
  change Fails P x y ↔ ∃ s, f (syntaxOf (x ·ₗ y)) s = z
  rw [← ft]
  constructor
  · rintro ⟨a,b,e,t⟩
    obtain ⟨i,j,c,d,w,l,r⟩ := Equations.complete e
    obtain ⟨s,k⟩ := (ht _).mp (P.stable l.symm r.symm t)
    exact ⟨i,j,s,by rw [w]; exact k⟩
  · rintro ⟨i,j,s,k⟩
    obtain ⟨a,b,w,e⟩ := Equations.sound x y i j
    rw [w] at k
    exact ⟨a,b,e,(ht _).mpr ⟨s,k⟩⟩

/-- Both arguments can be inserted by syntax-tree pairing alone. -/
def ctor : Closed := lam (lam (box (var (some none)) (var none)))

theorem packEq (x y : Closed) : Beta (ctor ·ₗ x ·ₗ y) (box x y) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [sub,Injective.subBox]
  apply Beta.trans Beta.root
  simp only [Injective.subBox,sub,up,plug,cancel]
  exact .refl

def Later (P : Test) (G u x y : Closed) :=
  ∃ t, Periodic G t ∧ Fails P (box u x) (box t y)

/-- Search for a periodic replacement for this one row. The other
    input x = y may encode any number of later equations. -/
theorem scanLater (P : Test) (G u : Closed) :
    ∃ B, Search B ∧ ∀ x y : Closed, B (x ·ₗ y) ↔ Later P G u x y := by
  obtain ⟨f,fb,ft⟩ := scanFailure P
  obtain ⟨g,gb,gt⟩ := PeriodicRows.periodSearch G
  let code := fun d => syntaxOf (Interpret.term (l d))
  let check := fun w d => pick (g (code d) (l (r d)))
    (f (p (p (syntaxOf (ctor ·ₗ u)) (l w))
      (p (p (syntaxOf ctor) (code d)) (r w))) (r (r d))) (p z z)
  have c : Build (fun d => code (r d)) := Interpret.codeBuild.after (.left (.right .input))
  have test : Build (pack2 check) :=
    .casesD (gb.two c (.left (.right (.right .input))))
      (fb.two (.pair (.pair (.fixed _) (.left (.left .input)))
        (.pair (.pair (.fixed _) c) (.right (.left .input))))
        (.right (.right (.right .input)))) (.fixed _)
  refine ⟨fun w => ∃ d, check (syntaxOf w) d = z,⟨check,test,fun _ => Iff.rfl⟩,?_⟩
  intro x y
  constructor
  · rintro ⟨d,k⟩
    let t := Interpret.term (l d)
    dsimp only [check] at k
    cases h : g (code d) (l (r d)) with
    | p _ _ => rw [h] at k; cases k
    | z =>
      rw [h] at k
      obtain ⟨a,b,e,m⟩ := (ft (ctor ·ₗ u ·ₗ x) (ctor ·ₗ t ·ₗ y)).mpr ⟨r (r d),k⟩
      exact ⟨t,(gt _).mpr ⟨_,h⟩,a,b,move (packEq _ _) (packEq _ _) e,m⟩
  · rintro ⟨t,k,a,b,e,m⟩
    obtain ⟨i,h⟩ := Interpret.covers t
    obtain ⟨j,v⟩ := (gt _).mp (Injective.periodicCongr .refl h.symm k)
    have r₀ := (packEq (Interpret.term i) y).trans (Injective.boxCongr h .refl)
    obtain ⟨s,q⟩ := (ft _ _).mp ⟨a,b,move (packEq u x).symm r₀.symm e,m⟩
    refine ⟨p i (p j s),?_⟩
    change pick (g (syntaxOf (Interpret.term i)) j) _ _ = z
    rw [v]
    exact q

/-- Choose one row before its target, leaving a valid test on the tail. -/
theorem advance (G : Closed) (P : Test) :
    ∃ s Q, Back G s ∧ ∀ x y, Hit Q x y ↔ Later P G (s 0) x y := by
  have d : Detects (Hit P) := ⟨_,P.scan,P.stable,P.valid,fun _ _ h => h⟩
  obtain ⟨s,b,safe⟩ := PeriodicRows.history G d (PeriodicRows.periodSearch _)
    (fun e h => Injective.periodicCongr .refl e h) (fun _ h => Tail.once (Tail.periodDeep h))
  obtain ⟨B,test,k⟩ := scanLater P G (s 0)
  have stable : Stable B := by
    intro x y a b l r w
    obtain ⟨t,p,c,d,e,m⟩ := (k _ _).mp w
    exact (k _ _).mpr ⟨t,p,c,d,move (Injective.boxCongr .refl l) (Injective.boxCongr .refl r) e,m⟩
  have valid (x y : Closed) (h : Beta x y) : ¬ B (x ·ₗ y) := by
    intro w
    obtain ⟨t,p,c,d,e,m⟩ := (k _ _).mp w
    apply safe t p c d m
    refine least (generated _) ?_ e
    rintro _ _ ⟨rfl,rfl⟩
    exact boxEq (generated _) (.add ⟨rfl,rfl⟩) (.base h)
  exact ⟨s,⟨B,test,stable,valid⟩,b,k⟩

/-- The combined test at k covers requirement k. A violation using
    row k and one remaining equation passes the latter to test k+1. -/
theorem schedule (G : Closed) (R : Nat → Rel) (d : ∀ i, Detects (R i)) :
    ∃ (s : Nat → Nat → Closed) (B : Nat → Test), (∀ i, Back G (s i)) ∧
      (∀ i a b, R i a b → Hit (B i) a b) ∧
      ∀ i x y, Later (B i) G (s i 0) x y → Hit (B (i+1)) x y := by
  have ex (i) : ∃ P : Test, ∀ a b, R i a b → Hit P a b := by
    obtain ⟨P,l,r,m,h⟩ := d i
    exact ⟨⟨P,l,r,m⟩,h⟩
  let fresh := fun i => Classical.choose (ex i)
  have step (P : Test) : ∃ v : (Nat → Closed) × Test,
      Back G v.1 ∧ ∀ x y, Hit v.2 x y ↔ Later P G (v.1 0) x y := by
    obtain ⟨s,Q,b,k⟩ := advance G P
    exact ⟨(s,Q),b,k⟩
  let go := fun P => Classical.choose (step P)
  let B : Nat → Test := Nat.rec (fresh 0) (fun i P => either (fresh (i+1)) (go P).2)
  refine ⟨fun i => (go (B i)).1,B,fun i => (Classical.choose_spec (step (B i))).1,?_,?_⟩
  · intro i a b h
    have e := Classical.choose_spec (ex i) a b h
    cases i with
    | zero => exact e
    | succ i => exact Or.inl e
  · intro i x y h
    exact Or.inr (((Classical.choose_spec (step (B i))).2 x y).mpr h)

abbrev Table := Nat → Nat → Closed

def suffix (x : Table) (k : Nat) : Table := fun i => x (k+i)

def starts (s : Table) (k : Nat) (i : Nat) := s (k+i) 0

/-- A finite block of paired start equations cannot violate the
    accumulated test, including when the block is empty. -/
theorem noBlock {s : Table} {B : Nat → Test}
    (step : ∀ i x y, Later (B i) G (s i 0) x y → Hit (B (i+1)) x y)
    (k n : Nat) (t : Nat → Closed) (p : ∀ i, Periodic G (t i)) :
    ¬ Fails (B k) (fill I n (starts s k)) (fill I n t) := by
  induction n generalizing k t with
  | zero =>
    rintro ⟨a,b,h,e⟩
    exact (B k).valid a b (collapse .refl h) e
  | succ n ih =>
    intro h
    have l : (fun i => starts s k (i+1)) = starts s (k+1) := by
      funext i
      simp only [starts,Nat.succ_add,Nat.add_succ]
    rw [fill,fill,l] at h
    apply ih (k+1) (fun i => t (i+1)) (fun i => p (i+1))
    exact ⟨_,_,.add ⟨rfl,rfl⟩,step k _ _ ⟨t 0,p 0,h⟩⟩

/-- Use just the first coordinate of a C029 stream. Each target
    history gets its own storage term and its own period. -/
theorem oneRow {s w : Nat → Closed} (g : Back (store F) s)
    (c : Back F w ∧ ∀ j, Periodic F (w j)) :
    ∃ t, Periodic (store F) t ∧ ∀ j, Extend (s 0) t (row s 0 j) (w j) := by
  obtain ⟨t,p,h⟩ := PeriodicRows.pack (PeriodicRows.column F 1
    (fun _ => w 0) (fun _ => c.2 0))
  have k : Beta (coord 0 (fst t)) (w 0) :=
    (under betaTheory h 0).trans (Injective.fstBox _ _)
  exact ⟨t,p,PeriodicRows.matchTime (w := fun _ => w) g p (fun _ => c) k⟩

/-- Any single proof uses only finitely many row indices. Pack their
    requirements in order, starting at the specified cutoff. -/
theorem block {s w : Table} (g : ∀ i, Back (store F) (s i))
    (k : Nat) (c : Cycles F w)
    (e : Gen (PeriodicRows.assign (suffix (fun i => row (s i) 0) k) w) a b) :
    ∃ (n : Nat) (t : Nat → Closed), (∀ i, Periodic (store F) (t i)) ∧
      Extend (fill I n (starts s k)) (fill I n t) a b := by
  let h := fun i => oneRow (g (k+i)) (c i)
  let t := fun i => Classical.choose (h i)
  let req := fun i (r : Rel) => r (starts s k i) (t i)
  have get : ∀ x y, PeriodicRows.assign (suffix (fun i => row (s i) 0) k) w x y →
      ∃ i, ∀ r : Rel, Theory r → req i r → r x y := by
    rintro _ _ ⟨i,j,rfl,rfl⟩
    refine ⟨i,?_⟩
    intro r l m
    refine least l ?_ ((Classical.choose_spec (h i)).2 j)
    rintro _ _ ⟨rfl,rfl⟩
    exact m
  obtain ⟨n,v⟩ := finiteUse e req get
  refine ⟨n,t,fun i => (Classical.choose_spec (h i)).1,v _ (generated _) ?_⟩
  intro i l
  exact along (generated _) (under (generated _) (.add ⟨rfl,rfl⟩) i)
    (reads I (starts s k) l) (reads I t l)

/-- No uniform enumeration of the tests is required. The kth test
    protects its entire relation on every row at and after k. -/
theorem family (F : Closed) (R : Nat → Rel) (d : ∀ k, Detects (R k)) :
    ∃ x : Table, (∀ i, Back F (x i)) ∧ ∀ k, SafeRows F (suffix x k) (R k) := by
  obtain ⟨s,B,g,cover,step⟩ := schedule (store F) R d
  refine ⟨fun i => row (s i) 0,fun i => EquationHistories.backward (g i) 0,?_⟩
  intro k w c a b h e
  obtain ⟨n,t,p,v⟩ := block g k c e
  exact noBlock step k n t p ⟨a,b,v,cover k a b h⟩

/-- Removing more initial rows is safe. Fill the unused prefix by
    copies of row zero of the proposed periodic assignment. -/
theorem laterRows {x : Table} {k n : Nat} {R : Rel} (le : k ≤ n)
    (h : SafeRows F (suffix x k) R) : SafeRows F (suffix x n) R := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  intro w c a b t e
  apply h (fun i => w (i-d)) (fun i => c (i-d)) a b t
  refine least (generated _) ?_ e
  rintro _ _ ⟨i,j,rfl,rfl⟩
  exact .add ⟨d+i,j,by simp only [suffix,Nat.add_assoc],by simp only [Nat.add_sub_cancel_left]⟩

def cutoff (a b : Closed) := code Empty.elim (a ·ₗ b) + 1

def atCode (k : Nat) (a b : Closed) := cutoff a b = k ∧ ¬ Beta a b

/-- At most one syntactic pair can be requested at a given code.
    The case split is classical. It is not a decision algorithm. -/
theorem detectCode (k : Nat) : Detects (atCode k) := by
  by_cases h : ∃ a b, atCode k a b
  · obtain ⟨a,b,l,n⟩ := h
    have m := pairsTest [(a,b)] (by
      intro t u
      cases List.mem_singleton.mp u
      exact n)
    obtain ⟨P,s,t,v,g⟩ := m
    refine ⟨P,s,t,v,?_⟩
    rintro x y ⟨e,_⟩
    have d := Nat.succ.inj (e.trans l.symm)
    obtain ⟨rfl,rfl⟩ := T.app.inj (codeInj Empty.elim (fun i => nomatch i) _ _ d)
    exact g _ _ (.head _)
  · exact ⟨_,emptySearch,fun _ _ p => p,fun _ _ _ m => m,fun a b m => h ⟨a,b,m⟩⟩

def ProtectsTails (F : Closed) (x : Table) :=
  ∀ a b n, cutoff a b ≤ n → ∀ w, Cycles F w →
    Gen (PeriodicRows.assign (suffix x n) w) a b → Beta a b

/-- One array and a computable upper bound for each pair. An arbitrary
    detectable relation can additionally be protected from row zero. -/
theorem together (F : Closed) {R : Rel} (h : Detects R) :
    ∃ x, (∀ i, Back F (x i)) ∧ SafeRows F x R ∧ ProtectsTails F x := by
  let tests : Nat → Rel := fun k => if k = 0 then R else atCode k
  have d (k) : Detects (tests k) := by
    unfold tests
    split
    · exact h
    · exact detectCode k
  obtain ⟨x,g,m⟩ := family F tests d
  refine ⟨x,g,?_,?_⟩
  · have h₀ : suffix x 0 = x := by funext i; simp only [suffix,Nat.zero_add]
    simpa only [tests,if_pos,h₀] using m 0
  · intro a b n le w c e
    apply Classical.byContradiction
    intro v
    have r : tests (cutoff a b) a b := by
      rw [show tests (cutoff a b) = atCode (cutoff a b) from if_neg (Nat.succ_ne_zero _)]
      exact ⟨rfl,v⟩
    exact laterRows le (m _) w c a b r e

theorem allPairs (F : Closed) :
    ∃ x : Table, (∀ i, Back F (x i)) ∧ ProtectsTails F x := by
  obtain ⟨x,h,_,s⟩ := together F (pairsTest [] (by intro _ h; cases h))
  exact ⟨x,h,s⟩

/-- An assignment may even change with the cutoff. -/
theorem intersection {x : Table} (p : ProtectsTails F x) (w : Nat → Table)
    (c : ∀ i, Cycles F (w i)) (a b : Closed) :
    Beta a b ↔ ∀ n, Gen (PeriodicRows.assign (suffix x n) (w n)) a b :=
  ⟨fun e _ => .base e,fun h => p a b _ (Nat.le_refl _) _ (c _) (h _)⟩

/-- Two periodic classes preclude any one cutoff for every pair.
    This needs no conditions at all on the source array. -/
theorem noCommon (p : Periodic F a) (q : Periodic F b) (d : ¬ Beta a b)
    (x : Table) (n : Nat) :
    ¬ (∀ u v w, Cycles F w → Gen (PeriodicRows.assign (suffix x n) w) u v → Beta u v) := by
  intro h
  have eq (t : Closed) (z : Periodic F t) : Beta (x n 0) t := by
    obtain ⟨v,g,m,e⟩ := PeriodicRows.phase z 0
    exact (h _ _ (fun _ => v) (fun _ => ⟨g,m⟩)
      (.add ⟨0,0,rfl,rfl⟩) : Beta (x n 0) (v 0)).trans e
  exact d ((eq a p).symm.trans (eq b q))

/-- Even a single proper two-cycle suffices to separate the bounds. -/
theorem swap :
    (∃ x : Table, (∀ i, Back Injective.swap (x i)) ∧ ProtectsTails Injective.swap x) ∧
    ∀ (x : Table) n, ¬ (∀ u v w, Cycles Injective.swap w →
      Gen (PeriodicRows.assign (suffix x n) w) u v → Beta u v) := by
  have cycle (x y : Closed) : Periodic Injective.swap (box x y) :=
    ⟨1,(Beta.app .refl (Injective.swapBox _ _)).trans (Injective.swapBox _ _)⟩
  exact ⟨allPairs _,noCommon (cycle (witness 0) (witness 1))
    (cycle (witness 1) (witness 0)) (fun h => by
      cases witnessDistinct _ _ (Injective.project h).1)⟩

end FrontierResearch.TailAssignments
