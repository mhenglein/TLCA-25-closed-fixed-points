import FrontierResearch.DeedBox.Missed

/-! One backward history against all separating observers, at all positions.
    Predicates test the original output classes even when inputs encode streams. -/
namespace FrontierResearch.StreamGap
open T Factor Histories DeedBox.Missed
open Injective (box boxCongr fst snd fstBox sndBox subBox it)
local infixl:70 " ·ₗ " => T.app
variable {F G A B H X Y : Closed} {s : Nat → Closed}

/-- A step stores the next stream intact. -/
def step (F : Closed) : Closed :=
  lam (box (ren some F ·ₗ (var none ·ₗ ren some (K : Closed))) (var none))

theorem run (F t : Closed) : Beta (step F ·ₗ t) (box (F ·ₗ fst t) t) := by
  apply Beta.trans Beta.root
  simp only [subBox,sub,cancel]
  exact .refl

def repeatOf (A : Closed) := point (lam (box (ren some A) (var none)))

theorem unroll (A : Closed) : Beta (repeatOf A) (box A (repeatOf A)) := by
  apply (pointFixed _).symm.trans
  apply Beta.trans Beta.root
  rw [subBox,cancel]
  exact .refl

theorem stable (a : Fixed F A) : Fixed (step F) (repeatOf A) := by
  have h : Beta (fst (repeatOf A)) A :=
    (Beta.app (unroll A) .refl).trans (fstBox _ _)
  exact (run _ _).trans ((boxCongr ((Beta.app .refl h).trans a) .refl).trans
    (unroll A).symm)

theorem split (b : Back (step F) s) (i : Nat) :
    Beta (s i) (box (F ·ₗ fst (s (i+1))) (s (i+1))) :=
  (b i).symm.trans (run _ _)

theorem heads (b : Back (step F) s) : Back F (fun i => fst (s i)) := by
  intro i
  exact ((Beta.app (split b i) .refl).trans (fstBox _ _)).symm

/-- The reader is syntax, so it too can be quantified over by a search. -/
def select (p : Closed) : Closed := lam (var none ·ₗ ren some p)

theorem selectRun (p t : Closed) : Beta (select p ·ₗ t) (t ·ₗ p) := by
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact .refl

def tailAt : Nat → Closed
  | 0 => ident
  | i+1 => post (select (const I)) (tailAt i)

def atIndex (i : Nat) := post (select K) (tailAt i)

theorem readAt (b : Back (step F) s) (i : Nat) :
    Beta (atIndex i ·ₗ s 0) (fst (s i)) := by
  have tailEq (k : Nat) : Beta (tailAt k ·ₗ s 0) (s k) := by
    induction k with
    | zero => exact identFixed _
    | succ k ih =>
      exact (applyPost _ _ _).trans ((Beta.app .refl ih).trans
        ((selectRun _ _).trans ((Beta.app (split b k) .refl).trans (sndBox _ _))))
  exact (applyPost _ _ _).trans ((Beta.app .refl (tailEq i)).trans (selectRun _ _))

theorem constantAt (a : Fixed F A) (i : Nat) : Beta (atIndex i ·ₗ repeatOf A) A :=
  (readAt (s := fun _ => repeatOf A) (fun _ => stable a) i).trans
    ((Beta.app (unroll A) .refl).trans (fstBox _ _))

/-! A separate certificate for each possible first output class.
    The list and its complements exist classically. No test of inequivalence
    on arbitrary input syntax is used by the searching program. -/

def AnyOf (l : List Closed) (P : Closed → Closed → Prop) (t : Closed) :=
  ∃ y ∈ l, P y t

theorem searchList (l : List Closed) {P : Closed → Closed → Prop}
    (h : ∀ y, Search (P y)) : Search (AnyOf l P) := by
  induction l with
  | nil =>
    have e : AnyOf [] P = fun _ => False := by funext x; simp [AnyOf]
    rw [e]; exact emptySearch
  | cons y l ih =>
    have e : AnyOf (y::l) P = fun x => P y x ∨ AnyOf l P x := by
      funext x
      simp only [AnyOf,List.mem_cons]
      apply propext
      constructor
      · rintro ⟨w,rfl|a,b⟩
        · exact .inl b
        · exact .inr ⟨_,a,b⟩
      · rintro (b|⟨w,a,b⟩)
        · exact ⟨_,.inl rfl,b⟩
        · exact ⟨_,.inr a,b⟩
    rw [e]; exact (h y).union ih

/-- This diagonal permits *any* pair of different F-fixed outputs.
    G supplies the history, F is the program being tested. -/
theorem finiteGap (fin : ¬ Infinite F) (a : Fixed G A) (b : Fixed G B) :
    ∃ s, Back G s ∧ ∀ H : Closed, Fixed F (H ·ₗ A) → Fixed F (H ·ₗ B) →
      ¬ Beta (H ·ₗ A) (H ·ₗ B) → ¬ Ends F (H ·ₗ s 0) := by
  obtain ⟨l,all⟩ := finiteCover fin
  let P := fun y : Closed => Listed [y]
  have parts : ∀ y : Closed, ∃ r, (∀ z ∈ r, Fixed F z ∧ ¬ P y z) ∧
      ∀ z, Fixed F z → P y z ∨ Listed r z := fun _ => partition fin (listClosed _)
  let r := fun y => Classical.choose (parts y)
  let Q := fun y => Listed (r y)
  have cover (y z : Closed) (f : Fixed F z) : P y z ∨ Q y z :=
    (Classical.choose_spec (parts y)).2 z f
  have dis (y z : Closed) (p : P y z) : ¬ Q y z := by
    rintro ⟨u,m,e⟩
    exact ((Classical.choose_spec (parts y)).1 u m).2 (listClosed _ e p)
  let left := fun y => Route A B (P y) (Q y) (Q y)
  let right := fun y => Route A B (P y) (Q y) (P y)
  have ls : Search (AnyOf l left) := searchList l fun _ =>
    routeSearch A B (listSearch _) (listSearch _) (listSearch _)
      (listClosed _) (listClosed _) (listClosed _)
  have rs : Search (AnyOf l right) := searchList l fun _ =>
    routeSearch A B (listSearch _) (listSearch _) (listSearch _)
      (listClosed _) (listClosed _) (listClosed _)
  have safeA : Safe G A (AnyOf l left) := by
    rintro n Z e ⟨y,_,H,u,_,v⟩
    exact dis y _ u (listClosed _ (Beta.app .refl (e.trans (Tail.fixedIter a n))) v)
  have safeB : Safe G B (AnyOf l right) := by
    rintro n Z e ⟨y,_,H,_,u,v⟩
    exact dis y _ (listClosed _ (Beta.app .refl (e.trans (Tail.fixedIter b n))) v) u
  obtain ⟨s,t,h,k⟩ := avoid listing ls rs safeA safeB
  refine ⟨s,t,?_⟩
  intro H u v ne endpt
  obtain ⟨n,w⟩ := (endsIff _ _).mp endpt
  obtain ⟨J,e⟩ := iterateMap F H n
  obtain ⟨y,m,g⟩ := all _ u
  have p : P y (J ·ₗ A) :=
    ⟨y,List.mem_cons_self,(e A).trans ((Tail.fixedIter u n).trans g)⟩
  have q : Q y (J ·ₗ B) := by
    apply (cover _ _ (transport (e B).symm (transport (Tail.fixedIter v n).symm v))).resolve_left
    rintro ⟨z,i,j⟩
    have d : z = y := List.mem_singleton.mp i
    subst z
    exact ne (g.trans (j.symm.trans ((e B).trans (Tail.fixedIter v n))))
  rcases cover y _ (transport (e (s 0)).symm w) with w'|w'
  · exact k ⟨y,m,J,p,q,w'⟩
  · exact h ⟨y,m,J,p,q,w'⟩

/-- One stream defeats every observer distinguishing the two constant streams
    by different fixed outputs. The observer may use the entire stream. -/
theorem stream (fin : ¬ Infinite F) (a : Fixed F A) (b : Fixed F B) :
    ∃ s, Back (step F) s ∧ ∀ H : Closed, Fixed F (H ·ₗ repeatOf A) →
      Fixed F (H ·ₗ repeatOf B) → ¬ Beta (H ·ₗ repeatOf A) (H ·ₗ repeatOf B) →
      ¬ Ends F (H ·ₗ s 0) :=
  finiteGap fin (stable a) (stable b)

/-- One ordinary history, the same for every coordinate and every test. -/
theorem everyIndex (fin : ¬ Infinite F) (a : Fixed F A) (b : Fixed F B) :
    ∃ x, Back F x ∧ ∀ i (H : Closed), Fixed F (H ·ₗ A) → Fixed F (H ·ₗ B) →
      ¬ Beta (H ·ₗ A) (H ·ₗ B) → ¬ Ends F (H ·ₗ x i) := by
  obtain ⟨s,t,g⟩ := stream fin a b
  refine ⟨_,heads t,?_⟩
  intro i H u v ne h
  have e (Y : Closed) (y : Fixed F Y) :
      Beta (post H (atIndex i) ·ₗ repeatOf Y) (H ·ₗ Y) :=
    (applyPost _ _ _).trans (.app .refl (constantAt y i))
  have ox := (applyPost H (atIndex i) (s 0)).trans (.app .refl (readAt t i))
  apply g _ (transport (e A a).symm u) (transport (e B b).symm v)
    (fun z => ne ((e A a).symm.trans (z.trans (e B b))))
  obtain ⟨n,w⟩ := (endsIff _ _).mp h
  exact (endsIff _ _).mpr ⟨n,transport (Injective.itCongr .refl n ox.symm) w⟩

/-- This test may choose a different operator and position for each history. -/
def CanReturn (F A B : Closed) :=
  ∀ x, Back F x → ∃ i, ∃ H : Closed, Fixed F (H ·ₗ A) ∧ Fixed F (H ·ₗ B) ∧
    ¬ Beta (H ·ₗ A) (H ·ₗ B) ∧ Ends F (H ·ₗ x i)

theorem infinite (a : Fixed F A) (b : Fixed F B) (r : CanReturn F A B) :
    Infinite F := by
  apply Classical.byContradiction
  intro fin
  obtain ⟨x,t,g⟩ := everyIndex fin a b
  obtain ⟨i,H,u,v,d,h⟩ := r x t
  exact g i H u v d h

/-- At a hit and a miss, a successful observer may use the whole stream.
    It must preserve the two anchors after decoding the constant streams. -/
def StreamReturn (F A B : Closed) :=
  ∀ s, Back (step F) s → ∃ H : Closed, Beta (H ·ₗ repeatOf A) A ∧
    Beta (H ·ₗ repeatOf B) B ∧ Ends F (H ·ₗ s 0)

theorem more (a : Hit F A) (b : Fixed F B) (m : ¬ Hit F B)
    (r : StreamReturn F A B) :
    ∃ u : Nat → Closed, (∀ i, Fixed F (u i) ∧ ¬ Hit F (u i)) ∧
      ∀ i j, Beta (u i) (u j) → i = j := by
  apply growMisses b m
  rintro ⟨l,c,v⟩
  obtain ⟨s,t,g⟩ := DeedBox.Missed.diagonal (stable (hitFixed a)) (stable b)
    (hitSearch F) (listSearch l) (hitClosed F) (listClosed l) (disjoint c)
  obtain ⟨H,h,k,w⟩ := r s t
  obtain ⟨n,f⟩ := (endsIff _ _).mp w
  obtain ⟨J,e⟩ := iterateMap F H n
  have y : Beta (J ·ₗ repeatOf A) A :=
    (e _).trans ((Injective.itCongr .refl n h).trans (Tail.fixedIter (hitFixed a) n))
  have z : Beta (J ·ₗ repeatOf B) B :=
    (e _).trans ((Injective.itCongr .refl n k).trans (Tail.fixedIter b n))
  have both := g J (hitClosed F y.symm a) ⟨_,v,z⟩
  exact ⟨_,transport (e _).symm f,both⟩

theorem identityControl (A B : Closed) : StreamReturn ident A B := by
  intro s t
  exact ⟨atIndex 0,constantAt (identFixed _) 0,constantAt (identFixed _) 0,
    (endsIff _ _).mpr ⟨0,identFixed _⟩⟩

theorem constantControl (D A B : Closed) : ¬ CanReturn (const D) A B := by
  intro r
  obtain ⟨_,_,a,b,d,_⟩ := r (fun _ => D) (fun _ => constApply _ _)
  exact d (a.symm.trans ((constApply _ _).trans ((constApply _ _).symm.trans b)))

end FrontierResearch.StreamGap
