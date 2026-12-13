import FrontierResearch.Recurrence

/-! A finite counterexample would make every solution a universal generator.
    The inserted, unused argument must occur literally, even if it diverges.
    For this reason the compiler facts below use forward reduction. -/
namespace FrontierResearch.Generator
open T Factor BohmSeed Bohm Recurrence
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A}

theorem fire {body : T (Option A)} {arg : T A} :
    Red (lam body ·ₗ arg) (sub (plug arg) body) :=
  .step (.root (.refl _) (.refl _)) .refl

theorem renameRed (h : Red m n) (r : A → B) : Red (ren r m) (ren r n) :=
  h.map (fun x => x.rename r)

theorem openRed {m : T A} {b : T (Option A)} (h : Red m (lam b)) :
    Red (ren some m ·ₗ var none) b := by
  apply Red.trans (Red.app (renameRed h some) .refl)
  rw [ren]
  apply Red.trans fire
  rw [subRen]
  have e : (fun x : Option A => plug (var none) (Option.map some x)) = var := by
    funext x
    cases x <;> rfl
  rw [e, subId]
  exact .refl

theorem applySRed (a b : T A) :
    Red (S ·ₗ a ·ₗ b)
      (lam (ren some a ·ₗ var none ·ₗ (ren some b ·ₗ var none))) := by
  apply Red.trans (Red.app fire .refl)
  simp only [sub, up, plug]
  apply Red.trans fire
  simp only [sub, up]
  have eq : sub (up (plug b)) (ren some (ren some a)) = ren some a := by
    rw [subRen, subRen]
    exact (subRen a some var).symm.trans (subId _)
  rw [eq]
  exact .refl

theorem bracketRed (e : Tree (Option A)) : Red (eval (bracket e)) (lam (eval e)) := by
  induction e with
  | leaf x => cases x with
    | none => exact .refl
    | some => exact fire
  | s | k | i => exact fire
  | node l r ih jh =>
    exact (applySRed _ _).trans (.lam (.app (openRed ih) (openRed jh)))

theorem compileRed (m : T A) : Red (eval (compile m)) m := by
  induction m with
  | var => exact .refl
  | app _ _ l r => exact .app l r
  | lam _ ih => exact (bracketRed _).trans (.lam ih)

theorem foldRed (e : Program) : Red (fold J S K I e) (eval e) := by
  induction e with
  | leaf x => nomatch x
  | s | k | i => exact .refl
  | node _ _ l r =>
    apply Red.trans (Red.app (Red.app .refl l) r)
    apply Red.trans (Red.app fire .refl)
    simp only [sub, up]
    apply Red.trans fire
    rw [sub, cancel]
    exact .refl

theorem decodeRed (e : Program) : Red (dataTerm e ·ₗ J ·ₗ S ·ₗ K ·ₗ I) (eval e) := by
  apply Red.trans (Red.app (Red.app (Red.app fire .refl) .refl) .refl)
  simp only [sub, subFold, up, plug]
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [sub, subFold, up]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, subFold, up]
  apply Red.trans fire
  rw [subFold]
  exact foldRed e

theorem readPackRed (F z : Closed) :
    Red (Factor.read (compile F) (pack z)) (F ·ₗ z) := by
  unfold Factor.read pack
  apply Red.trans (Red.app fire .refl)
  rw [sub, cancel]
  change Red (run ·ₗ z ·ₗ _) _
  apply Red.trans (Red.app fire .refl)
  simp only [sub, up]
  apply Red.trans fire
  simp only [sub, cancel]
  exact .app ((decodeRed _).trans (compileRed F)) .refl

variable {F X Y Z D : Closed} {e : Program} {i : Nat}

/-- Literal closed subtree, lifted through any surrounding binders. -/
inductive Part (D : Closed) : {A : Type} → T A → Prop where
  | here {A : Type} : Part D (closedIn D : T A)
  | left {A : Type} {l r : T A} : Part D l → Part D (app l r)
  | right {A : Type} {l r : T A} : Part D r → Part D (app l r)
  | under {A : Type} {b : T (Option A)} : Part D b → Part D (lam b)

def Generates (m : T A) (D : Closed) : Prop := ∃ n, Red m n ∧ Part D n

def Universal (X : Closed) : Prop := ∀ D : Closed, Generates X D

theorem partSelf (D : Closed) : Part D D := by
  have h : Part D (closedIn D : Closed) := .here
  rwa [closedSelf] at h

theorem partRen (h : Part D m) (f : A → B) : Part D (ren f m) := by
  induction h generalizing B with
  | here =>
    rw [closedIn,renRen]
    have g : (fun x : Empty => f (Empty.elim x)) = Empty.elim := by
      funext x; nomatch x
    rw [g]
    exact .here
  | left _ ih => exact .left (ih f)
  | right _ ih => exact .right (ih f)
  | under _ ih => exact .under (ih _)

theorem generatesRen (h : Generates m D) (f : A → B) : Generates (ren f m) D := by
  obtain ⟨_,r,k⟩ := h
  exact ⟨_,renameRed r f,partRen k f⟩

theorem generatesBack (h : Red m n) (a : Generates n D) : Generates m D := by
  obtain ⟨_,r,k⟩ := a
  exact ⟨_,h.trans r,k⟩

theorem generatesLeft (h : Generates m D) : Generates (app m n) D := by
  obtain ⟨_,r,k⟩ := h
  exact ⟨_,r.app .refl,.left k⟩

theorem generatesRight (h : Generates n D) : Generates (app m n) D := by
  obtain ⟨_,r,k⟩ := h
  exact ⟨_,Red.app .refl r,.right k⟩

theorem generatesUnder {b : T (Option A)} (h : Generates b D) : Generates (lam b) D := by
  obtain ⟨_,r,k⟩ := h
  exact ⟨_,r.lam,.under k⟩

theorem seedRed (e : Program) (i : Nat) :
    Red (seed e i : Closed) (const (pack (Factor.read e (loop e i)))) := by
  unfold seed
  refine Red.trans (fire (body := layer e i (var none ·ₗ var none))) ?_
  rw [layerSub]; exact .refl

theorem loopRed (e : Program) (i : Nat) :
    Red (loop e i) (pack (Factor.read e (loop e i))) := by
  apply Red.trans (Red.app (seedRed e i) .refl)
  apply Red.trans fire
  rw [cancel]; exact .refl

/-- Padding the program before encoding makes the exact term D reachable.
    The chosen reduction never contracts the redex that would erase D. -/
def pad (F D : Closed) : Closed := const F ·ₗ D

theorem seedGenerates (F D : Closed) (i : Nat) :
    Generates (seed (compile (pad F D)) i : Closed) D := by
  let e := compile (pad F D)
  apply generatesBack (seedRed e i)
  apply generatesUnder
  apply generatesRen
  apply generatesUnder
  apply generatesRight
  apply generatesRen
  apply generatesBack (Red.app (Red.app (loopRed e i) .refl) .refl)
  apply generatesBack (readPackRed (pad F D) _)
  exact ⟨_,.refl,.left (.right (partSelf _))⟩

theorem mapInj {f : A → B} (inj : ∀ x y, f x = f y → x = y)
    (a b : Option A) (h : Option.map f a = Option.map f b) : a = b := by
  cases a <;> cases b <;> simp only [Option.map,Option.some.injEq] at *
  · contradiction
  · contradiction
  · exact inj _ _ h

theorem renInj (f : A → B) (inj : ∀ x y, f x = f y → x = y) (h : ren f m = ren f n) :
    m = n := by
  induction m generalizing B with
  | var x =>
    cases n with
    | var y => exact congrArg var (inj _ _ (T.var.inj h))
    | _ => contradiction
  | app a b ih jh =>
    cases n with
    | app c d =>
      obtain ⟨u,v⟩ := T.app.inj h
      rw [ih _ inj u,jh _ inj v]
    | _ => contradiction
  | lam b ih =>
    cases n with
    | lam c =>
      apply congrArg lam
      exact ih _ (mapInj inj) (T.lam.inj h)
    | _ => contradiction

theorem lacksRen (h : Lacks e i m) (f : A → B) (inj : ∀ x y, f x = f y → x = y) :
    Lacks e i (ren f m) := by
  induction m generalizing B with
  | var => trivial
  | app l r ih jh =>
    refine ⟨fun eq => h.1 (renInj f inj (eq.trans (seedRen e i f).symm)),
      ih h.2.1 _ inj,jh h.2.2 _ inj⟩
  | lam b ih =>
    exact ih h _ (mapInj inj)

theorem lacksFromMissing (w : Generates (seed e i : Closed) D) (h : ¬ Generates m D) :
    Lacks e i m := by
  induction m with
  | var => trivial
  | lam _ ih => exact ih (fun p => h (generatesUnder p))
  | app l r ih jh =>
    refine ⟨fun eq => h ?_,ih (fun p => h (generatesLeft p)),jh (fun p => h (generatesRight p))⟩
    rw [eq,← seedRen e i (Empty.elim : Empty → _)]
    exact generatesRen w _

theorem packAvoids (w : Generates (seed e i : Closed) D) (h : ¬ Generates X D) :
    Avoids e i (pack X) := by
  intro m a
  obtain ⟨Y,r,rfl⟩ := packRed X a
  have l : Lacks e i Y := lacksFromMissing w (fun p => h (generatesBack r p))
  exact ⟨_,.refl,(fun k => by cases k),trivial,lacksRen l some (fun _ _ => Option.some.inj)⟩

theorem padFixed (D : Closed) (h : Fixed F X) : Fixed (pad F D) X :=
  (Beta.app (constApply F D) .refl).trans h

theorem unpadFixed (h : Fixed (pad F D) X) : Fixed F X :=
  (Beta.app (constApply F D).symm .refl).trans h

theorem missingPoint (h : Fixed F X) (a : ¬ Generates X D) : Unique F ∨ Infinite F := by
  let e := compile (pad F D)
  have all : ∀ i, Available e i :=
    fun i => ⟨pack X,packFixed (padFixed D h),packAvoids (seedGenerates F D i) a⟩
  cases availableSequence id (fun _ _ eq => eq) all with
  | inl u =>
    obtain ⟨Y,k,r⟩ := uniqueBack u
    exact .inl ⟨Y,unpadFixed k,fun _ g => r _ (padFixed D g)⟩
  | inr v =>
    obtain ⟨f,k,s⟩ := infiniteBack v
    exact .inr ⟨f,fun i => unpadFixed (k i),s⟩

/-- In any finite counterexample every reduct of every fixed point generates
    each closed term, with no restriction on its internal redexes. -/
theorem universalReduct (u : ¬ Unique F) (v : ¬ Infinite F)
    (h : Fixed F X) (r : Red X Y) : Universal Y := by
  have hy : Fixed F Y := (Beta.app .refl r.sound.symm).trans (h.trans r.sound)
  intro D
  exact Classical.byContradiction (fun a => (missingPoint hy a).elim u v)

theorem nonGenerator (h : Fixed F X) (a : ¬ Universal X) : Unique F ∨ Infinite F := by
  by_cases u : Unique F
  · exact .inl u
  exact .inr (Classical.byContradiction (fun v => a (universalReduct u v h .refl)))

/-! A nonrecurrent point. Its only ordinary redex adds one final I. -/
def bud : Closed := lam (var none ·ₗ var none ·ₗ I)

def grow : Nat → Closed
  | 0 => bud ·ₗ bud
  | k+1 => grow k ·ₗ I

theorem growShape (k : Nat) : ∃ l r, grow k = app l r := by
  cases k <;> exact ⟨_,_,rfl⟩

theorem growStep (k : Nat) (h : Par (grow k) Y) : Y = grow k ∨ Y = grow (k+1) := by
  induction k generalizing Y with
  | zero =>
    have u : Rigid bud := normalRigid rfl
    cases h with
    | app l r => rw [u l,u r]; exact .inl rfl
    | root l r =>
      have eq := T.lam.inj (u (.lam l))
      rw [eq,u r]
      exact .inr rfl
  | succ k ih =>
    rw [grow] at h
    obtain ⟨l,r,e⟩ := growShape k
    rw [e] at h
    cases h with
    | app a b =>
      rw [← e] at a
      rw [(show Rigid (I : Closed) from normalRigid rfl) b]
      cases ih a with
      | inl eq => rw [eq]; exact .inl rfl
      | inr eq => rw [eq]; exact .inr rfl

theorem growRed (k : Nat) (h : Red (grow k) Y) : ∃ j, k ≤ j ∧ Y = grow j := by
  generalize e : grow k = t at h
  induction h generalizing k with
  | refl => exact ⟨_,Nat.le_refl _,e.symm⟩
  | step p _ ih =>
    rw [← e] at p
    cases growStep k p with
    | inl a => exact ih _ a.symm
    | inr a =>
      obtain ⟨j,b,d⟩ := ih _ a.symm
      exact ⟨j,Nat.le_trans (Nat.le_succ _) b,d⟩

theorem growAdvance (k : Nat) : Red (grow k) (grow (k+1)) := by
  induction k with
  | zero => exact .step (.root (.refl _) (.refl _)) .refl
  | succ _ ih => exact .app ih .refl

theorem growLarger {j k : Nat} (h : k < j) : nodes (grow k) < nodes (grow j) := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ j ih =>
    have a : nodes (grow j) < nodes (grow (j+1)) :=
      Nat.lt_succ_of_le (Nat.le_add_right _ _)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl b => rw [b]; exact a
    | inr b => exact Nat.lt_trans (ih b) a

theorem growsForever (k : Nat) : ¬ Recurrent (grow k) := by
  intro a
  obtain ⟨j,b,d⟩ := growRed _ (a _ (growAdvance k))
  exact Nat.ne_of_lt (growLarger b) (congrArg nodes d)

theorem growClass (h : Beta X (grow 0)) : ¬ Recurrent X := by
  intro a
  obtain ⟨_,r,s⟩ := churchRosser.mp h
  obtain ⟨k,_,eq⟩ := growRed _ (s.trans (a _ r))
  rw [eq] at a
  exact growsForever k a

/-- No two adjacent abstractions in any subtree. -/
def separated {A : Type} : T A → Prop
  | var _ => True
  | app l r => separated l ∧ separated r
  | lam b => absHead b = false ∧ separated b

theorem noK (h : Part K m) : ¬ separated m := by
  induction h with
  | here => exact fun a => by cases a.1
  | left _ ih => exact fun a => ih a.1
  | right _ ih => exact fun a => ih a.2
  | under _ ih => exact fun a => ih a.2

theorem growSeparated (k : Nat) : separated (grow k) := by
  have b : separated bud := ⟨rfl,⟨trivial,trivial⟩,rfl,trivial⟩
  induction k with
  | zero => exact ⟨b,b⟩
  | succ _ ih => exact ⟨ih,rfl,trivial⟩

theorem growMisses : ¬ Generates (grow 0) K := by
  rintro ⟨_,r,p⟩
  obtain ⟨j,_,rfl⟩ := growRed _ r
  exact noK p (growSeparated j)

theorem growthControl :
    let X := grow 0
    let F := const X
    Fixed F X ∧ (∀ Y, Fixed F Y → ¬ Recurrent Y) ∧
      ¬ Universal X ∧ (Unique F ∨ Infinite F) := by
  have h : Fixed (const (grow 0)) (grow 0) := constApply _ _
  exact ⟨h,fun _ k => growClass (k.symm.trans (constApply _ _)),
    fun p => growMisses (p K),missingPoint h growMisses⟩

theorem divergenceControl (F : Closed) (i : Nat) :
    Generates (seed (compile (pad F omegaTerm)) i : Closed) omegaTerm :=
  seedGenerates F omegaTerm i

end FrontierResearch.Generator
