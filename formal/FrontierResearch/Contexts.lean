import FrontierResearch.AllPoints

/-! A closed observer can discard parts common to every solution.
    Only one output needs a representative avoiding the chosen seeds. -/
namespace FrontierResearch.Contexts
open T Factor BohmView BohmSeed Bohm Recurrence Generator AllPoints
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {e : Program} {i j : Nat} {t : T Bool}
variable {F H X Y Z W D : Closed}

/-- Observe the original solution after decoding a solution of the compiled problem. -/
def observe (e : Program) (H : Closed) (t : T A) : T A :=
  closedIn H ·ₗ (t ·ₗ closedIn run ·ₗ closedIn (dataTerm e))

theorem observeSub (s : Bool → Closed) :
    sub s (observe e H t) = H ·ₗ read e (sub s t) := by
  simp only [observe, sub, closedSub, closedSelf, Factor.read]

theorem rightAxis (hx : Fixed (later e) X)
    (b : Beta (sub (fill (const X) (seed e j)) t) W) (a : Avoids e j W) :
    ∃ k, ∀ N, k ≤ N → Beta (sub (fill (closedIn X) (var true)) (cut e i j N t))
      (closedIn W) := by
  have u : Track e j Empty.elim id (sub (fill (const X) (seed e j)) t)
      (sub (fill (closedIn (const X)) (var 0)) t) := by
    apply trackSub
    intro z
    cases z with
    | false => exact Track.plain _
    | true => exact .token 0
  obtain ⟨k,w⟩ := exactTransfer u b a
  refine ⟨k,?_⟩
  intro N hN
  have v := w _ (nestChain e j (var true) hN)
  rw [subFill,closedSub,sub,Nat.sub_zero] at v
  rw [cutSub]
  exact (betaFill (nestLift hx i N) .refl t).trans v

theorem leftAxis (hx : Fixed (later e) X)
    (b : Beta (sub (fill (seed e i) (const X)) t) W) (a : Avoids e i W) :
    ∃ k, ∀ N, k ≤ N → Beta (sub (fill (var false) (closedIn X)) (cut e i j N t))
      (closedIn W) := by
  have u : Track e i Empty.elim id (sub (fill (seed e i) (const X)) t)
      (sub (fill (var 0) (closedIn (const X))) t) := by
    apply trackSub
    intro z
    cases z with
    | false => exact .token 0
    | true => exact Track.plain _
  obtain ⟨k,w⟩ := exactTransfer u b a
  refine ⟨k,?_⟩
  intro N hN
  have v := w _ (nestChain e i (var false) hN)
  rw [subFill,closedSub,sub,Nat.sub_zero] at v
  rw [cutSub]
  exact (betaFill .refl (nestLift hx j N) t).trans v

theorem observeCut (h : Recovers e i j t) (hx : Fixed (later e) X) (N : Nat) :
    Beta (sub (fill X (loop e j)) (cut e i j N (observe e H t))) (H ·ₗ read e X) := by
  rw [cutSub, observeSub]
  apply Beta.app .refl
  apply readCongr
  rw [← cutSub]
  exact recoverCut h hx N

/-- Two avoided indices cannot collide if any two observed solutions differ. -/
theorem collapse (eq : Beta (loop e i) (loop e j)) (ne : i ≠ j)
    (hx : Fixed (later e) X) (hy : Fixed (later e) Y) (hz : Fixed (later e) Z)
    (b : Beta (H ·ₗ read e Z) W) (ai : Avoids e i W) (aj : Avoids e j W) :
    Beta (H ·ₗ read e X) (H ·ₗ read e Y) := by
  obtain ⟨t,h⟩ := collision eq ne
  obtain ⟨k,u⟩ := leftAxis (j := j) (t := observe e H t) hz
    (by rw [observeSub]; exact (Beta.app .refl (readCongr _ (h Z hz).2)).trans b) ai
  obtain ⟨l,w⟩ := rightAxis (i := i) (t := observe e H t) hz
    (by rw [observeSub]; exact (Beta.app .refl (readCongr _ (h Z hz).1)).trans b) aj
  let N := max k l
  let c := cut e i j N (observe e H t)
  have a : Mask false c (sub (fill (closedIn Z) (var true)) c) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have d : Mask true c (sub (fill (var false) (closedIn Z)) c) :=
    Mask.inst _ _ _ (by intro v hv; cases v <;> first | contradiction | rfl)
  have s := perpendicular a d (w N (Nat.le_max_right ..)) (u N (Nat.le_max_left ..))
    (fill X (loop e j)) (fill Y (loop e j))
  exact (observeCut h hx N).symm.trans (s.trans (observeCut h hy N))

def Separates (F H : Closed) : Prop :=
  ∃ X Y, Fixed F X ∧ Fixed F Y ∧ ¬ Beta (H ·ₗ X) (H ·ₗ Y)

theorem alongSequence (s : Separates F H) (hz : Fixed F Z) (b : Beta (H ·ₗ Z) W)
    (f : Nat → Nat) (inj : ∀ i j, f i = f j → i = j)
    (a : ∀ i, Avoids (compile F) (f i) W) : Infinite F := by
  obtain ⟨X,Y,hx,hy,diff⟩ := s
  have undo {x} (h : Fixed F x) :
      Beta (H ·ₗ read (compile F) (pack x)) (H ·ₗ x) := .app .refl ((readPack _ _).trans h)
  apply infiniteBack
  refine ⟨fun i => loop _ (f i),fun _ => loopFixed _ _,?_⟩
  intro i j eq
  by_cases ne : f i = f j
  · exact inj i j ne
  · have r := collapse eq ne (packFixed hx) (packFixed hy) (packFixed hz)
      ((undo hz).trans b) (a i) (a j)
    exact (diff ((undo hx).symm.trans (r.trans (undo hy)))).elim

theorem recurrentImage (s : Separates F H) (hz : Fixed F Z)
    (b : Beta (H ·ₗ Z) W) (a : Recurrent W) : Infinite F :=
  alongSequence s hz b (fun i => nodes W + i) (fun _ _ => Nat.add_left_cancel)
    (fun _ => recurrentAvoids _ a (Nat.le_add_right ..))

theorem missingImage (s : Separates F H) (hz : Fixed F Z)
    (b : Beta (H ·ₗ Z) W) (a : ¬ Generates W D) : Infinite F := by
  have sp : Separates (pad F D) H := by
    obtain ⟨X,Y,hx,hy,d⟩ := s
    exact ⟨X,Y,padFixed D hx,padFixed D hy,d⟩
  have avoid (i : Nat) : Avoids (compile (pad F D)) i W := by
    intro t u
    exact ⟨_,.refl,lacksFromMissing (seedGenerates F D i) (fun p => a (generatesBack u p))⟩
  obtain ⟨v,h,r⟩ := alongSequence sp (padFixed D hz) b id (fun _ _ eq => eq) avoid
  exact ⟨v,fun i => unpadFixed (h i),r⟩

/-- The observed output can be chosen anywhere on the fixed set.
    It need not be one of the two outputs witnessing separation. -/
theorem imageRestriction (fin : ¬ Infinite F) (s : Separates F H)
    (hz : Fixed F Z) (b : Beta (H ·ₗ Z) W) : Universal W ∧ ¬ Recurrent W :=
  ⟨fun _ => Classical.byContradiction (fun a => fin (missingImage s hz b a)),
    fun a => fin (recurrentImage s hz b a)⟩

theorem observer (s : Separates F H) (hz : Fixed F Z)
    (b : Beta (H ·ₗ Z) W) (a : Recurrent W ∨ ¬ Universal W) : Infinite F := by
  apply Classical.byContradiction
  intro fin
  have r := imageRestriction fin s hz b
  exact a.elim r.2 (fun h => h r.1)

/-- Without separation an erased argument would give a misleading test. -/
theorem constantControl (F D : Closed) : ¬ Separates F (const D) := by
  rintro ⟨X,Y,_,_,h⟩
  exact h ((constApply _ _).trans (constApply _ _).symm)

/-! Several fixed arguments. Hold a suffix constant, replace the first
    argument, then pass the same representative to the next replacement. -/
def applyAll (h : Closed) : List Closed → Closed
  | [] => h
  | x :: xs => applyAll (h ·ₗ x) xs

def sectionAt (h : Closed) : List Closed → Closed
  | [] => h
  | x :: xs => sectionAt (lam (ren some h ·ₗ var none ·ₗ ren some x)) xs

theorem sectionAtBeta (h x : Closed) (xs : List Closed) :
    Beta (sectionAt h xs ·ₗ x) (applyAll (h ·ₗ x) xs) := by
  induction xs generalizing h with
  | nil => exact .refl
  | cons d ds ih =>
    apply (ih _).trans
    have step : Beta (lam (ren some h ·ₗ var none ·ₗ ren some d) ·ₗ x)
        (h ·ₗ x ·ₗ d) := by
      apply Beta.trans Beta.root
      rw [sub,sub,cancel,cancel]
      exact .refl
    have lift {a b : Closed} (r : Beta a b) (l : List Closed) :
        Beta (applyAll a l) (applyAll b l) := by
      induction l generalizing a b with
      | nil => exact r
      | cons z _ k => exact k (.app r .refl)
    exact lift step ds

def Solutions (F : Closed) (xs : List Closed) := ∀ x ∈ xs, Fixed F x

theorem tupleConstant (fin : ¬ Infinite F) (xs ys : List Closed)
    (same : xs.length = ys.length) (a : Solutions F xs) (d : Solutions F ys)
    (b : Beta (applyAll H xs) W) (small : Recurrent W ∨ ¬ Universal W) :
    Beta (applyAll H ys) W := by
  induction xs generalizing H ys with
  | nil =>
    cases ys with
    | nil => exact b
    | cons => cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      have hx := a x List.mem_cons_self
      have hy := d y List.mem_cons_self
      have r := (sectionAtBeta H x xs).trans b
      have eq : Beta (sectionAt H xs ·ₗ x) (sectionAt H xs ·ₗ y) :=
        Classical.byContradiction (fun u =>
          fin (observer ⟨x,y,hx,hy,u⟩ hx r small))
      exact ih (H := H ·ₗ y) ys (Nat.succ.inj same)
        (fun z hz => a z (List.mem_cons_of_mem _ hz))
        (fun z hz => d z (List.mem_cons_of_mem _ hz))
        ((sectionAtBeta H y xs).symm.trans (eq.symm.trans r))

/-! Strictness. Take Ω itself as the function, and apply the C007
    decoration. In the undecorated problem use two different return paths
    A A → Ω (A A) and D E → Ω (E I E) → Ω (D E). -/
def switcher : Closed :=
  lam (ren some omegaTerm ·ₗ (var none ·ₗ I ·ₗ var none))

def back := const switcher
def first := point omegaTerm
def second := switcher ·ₗ back
def middle := back ·ₗ I ·ₗ back

theorem secondFixed : Fixed omegaTerm second := by
  have rewind : Beta middle second := .app (constApply _ _) .refl
  have start : Beta second (omegaTerm ·ₗ middle) := by
    apply Beta.trans Beta.root
    rw [sub,cancel]
    exact .refl
  exact (Beta.app .refl rewind.symm).trans start.symm

theorem renamedRigid {m : T A} (h : Rigid m) : Rigid (ren some m) := by
  intro _ r
  obtain ⟨_,p,rfl⟩ := unrenameStep m r
  rw [h p]

theorem omegaRigidApp {a : T (Option Empty)} (h : Rigid a) :
    Rigid (ren some omegaTerm ·ₗ a) := by
  intro _ p
  cases p with
  | app d r => rw [renamedRigid omegaRigid d,h r]

theorem switchRigid : Rigid switcher :=
  rigidLam (omegaRigidApp (normalRigid rfl))

theorem backRigid : Rigid back := rigidLam (renamedRigid switchRigid)

inductive Path : Bool → Closed → Prop where
  | one : Path false first
  | two : Path true second
  | mid : Path true middle
  | more {k x} : Path k x → Path k (omegaTerm ·ₗ x)

theorem pathStep {k} (h : Path k X) (p : Par X Y) : Path k Y := by
  induction h generalizing Y with
  | one =>
    have u : Rigid (delta omegaTerm) := rigidLam (omegaRigidApp (normalRigid rfl))
    cases p with
    | app d r => rw [u d,u r]; exact .one
    | root d r =>
      cases u r
      cases omegaRigidApp (a := var none ·ₗ var none) (normalRigid rfl) d
      exact .more .one
  | two =>
    cases p with
    | app d r => rw [switchRigid d,backRigid r]; exact .two
    | root d r =>
      cases backRigid r
      cases omegaRigidApp (a := var none ·ₗ I ·ₗ var none) (normalRigid rfl) d
      exact .more .mid
  | mid =>
    cases p with
    | app d r =>
      cases backRigid r
      cases d with
      | app a b =>
        rw [backRigid a,(show Rigid (I : Closed) from normalRigid rfl) b]
        exact .mid
      | root a b =>
        cases (show Rigid (I : Closed) from normalRigid rfl) b
        cases renamedRigid switchRigid a
        exact .two
  | more _ ih =>
    cases p with
    | app d r =>
      rw [omegaRigid d]
      exact .more (ih r)

theorem pathRed {k} (h : Path k X) (r : Red X Y) : Path k Y := by
  induction r with
  | refl => exact h
  | step p _ ih => exact ih (pathStep h p)

/-- Only the second path has adjacent abstractions. -/
theorem pathShape {k} (h : Path k X) : separated X ↔ k = false := by
  have w : separated omegaTerm :=
    ⟨⟨rfl,trivial,trivial⟩,rfl,trivial,trivial⟩
  induction h with
  | one =>
    have a : separated (delta omegaTerm) :=
      ⟨rfl,⟨⟨rfl,trivial,trivial⟩,rfl,trivial,trivial⟩,trivial,trivial⟩
    exact ⟨fun _ => rfl,fun _ => ⟨a,a⟩⟩
  | two => exact ⟨fun h => (by cases h.2.1),fun h => (by cases h)⟩
  | mid => exact ⟨fun h => (by cases h.2.1),fun h => (by cases h)⟩
  | more _ ih => exact ⟨fun a => ih.mp a.2,fun a => ⟨w,ih.mpr a⟩⟩

theorem twoPaths : ¬ Beta first second := by
  intro h
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  have diff := (pathShape (pathRed .two v)).mp ((pathShape (pathRed .one u)).mpr rfl)
  cases diff

theorem firstMisses : ¬ Universal first := by
  intro h
  obtain ⟨_,u,a⟩ := h K
  exact noK a ((pathShape (pathRed .one u)).mpr rfl)

theorem omegaPrefix (h : Red (omegaTerm ·ₗ X) Y) : ∃ Z, Y = omegaTerm ·ₗ Z := by
  generalize e : omegaTerm ·ₗ X = t at h
  induction h generalizing X with
  | refl => exact ⟨_,e.symm⟩
  | step p _ ih =>
    rw [← e] at p
    cases p with
    | app d _ =>
      rw [omegaRigid d] at ih
      exact ih rfl

theorem sameDecoration {v : View Empty}
    (h : Reads (put (omegaTerm ·ₗ X)) v) : Reads (put (omegaTerm ·ₗ Y)) v := by
  obtain ⟨_,r,a⟩ := h
  obtain ⟨u,_,s,d,rfl⟩ := duoRed r
  obtain ⟨_,rfl⟩ := omegaPrefix d
  have t : Red (put (omegaTerm ·ₗ Y)) (duo u (omegaTerm ·ₗ Y)) :=
    .lam (.app (.app .refl (renameRed s some)) .refl)
  refine ⟨_,t,?_⟩
  cases a with
  | skip => exact .skip
  | abs b =>
    apply See.abs
    cases b with
    | skip => exact .skip
    | ap c l w =>
      apply See.ap c l
      cases w with
      | skip => exact .skip
      | ap f m _ =>
        obtain ⟨_,b⟩ := m.headed f
        cases b with | app d => cases d

theorem shapeOfImage (h : Fixed (transform omegaTerm) X) :
    Beta X (put (omegaTerm ·ₗ take omegaTerm X)) :=
  (h.symm.trans (putTake _ _)).trans (putCongr (takeFixed h).symm)

theorem sameImages (hx : Fixed (transform omegaTerm) X) (hy : Fixed (transform omegaTerm) Y) :
    SameViews X Y := by
  intro v
  have go {a b : Closed} (ha : Fixed (transform omegaTerm) a)
      (hb : Fixed (transform omegaTerm) b) (p : Reads a v) : Reads b v :=
    Observes.beta (sameDecoration (Observes.beta p (shapeOfImage ha))) (shapeOfImage hb).symm
  exact ⟨go hx hy,go hy hx⟩

def project : Closed := lam (var none ·ₗ ren some (const omegaTerm))

theorem restore (h : Fixed omegaTerm X) : Beta (project ·ₗ put X) X := by
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact (takePut _ _).trans h

theorem projectionSeparates : Separates (transform omegaTerm) project := by
  have a : Fixed omegaTerm first := pointFixed _
  refine ⟨put first,put second,putFixed a,putFixed secondFixed,?_⟩
  intro h
  exact twoPaths ((restore a).symm.trans (h.trans (restore secondFixed)))

/-- Every representative has both C007 properties. All points agree on
    finite views. The observer theorem still produces an infinite sequence. -/
theorem strictExample :
    Restricted (transform omegaTerm) ∧
    (∀ x y, Fixed (transform omegaTerm) x → Fixed (transform omegaTerm) y → SameViews x y) ∧
    Separates (transform omegaTerm) project ∧ Infinite (transform omegaTerm) := by
  have a : Fixed omegaTerm first := pointFixed _
  exact ⟨transformRestricted _, fun _ _ => sameImages, projectionSeparates,
    observer projectionSeparates (putFixed a) (restore a) (.inr firstMisses)⟩

end FrontierResearch.Contexts
