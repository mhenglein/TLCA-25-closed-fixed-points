import FrontierResearch.RowSeeds.Call

/-! A trace records just the surviving recursive calls in one reduction.
    The switched copy has a fixed replacement at each of those sites. -/
namespace FrontierResearch.RowSeeds.Trace
open T Factor BohmSeed Bohm Spectrum Forests Three Call
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {X Y Z : Type} {A B Q U V W : Closed} {i j : Nat}
variable {m l r n p q : T X}

variable {e : Program}

inductive Edit (e : Program) (i : Nat) (A B : Closed) :
    {X : Type} → T X → T X → Prop where
  | mark {X : Type} {a b : Closed} (u : Beta a A) (v : Beta b A) :
      Edit e i A B (both e i (closedIn a) (closedIn b)) (shell (closedIn B : T X))
  | sym {X : Type} (x : X) : Edit e i A B (var x) (var x)
  | ap {X : Type} {m n u v : T X} : Edit e i A B m u → Edit e i A B n v →
      Edit e i A B (m ·ₗ n) (u ·ₗ v)
  | bind {X : Type} {m n : T (Option X)} :
      Edit e i A B m n → Edit e i A B (lam m) (lam n)

theorem Edit.keep (m : T X) : Edit e i A B m m := by
  induction m with
  | var => exact .sym _
  | app _ _ l r => exact .ap l r
  | lam _ h => exact .bind h

theorem Edit.renamed (h : Edit e i A B m n) (f : X → Y) :
    Edit e i A B (ren f m) (ren f n) := by
  induction h generalizing Y with
  | mark u v =>
    rw [renAsSub,renAsSub,bothSub,shellSub,closedSub,closedSub,closedSub]
    exact .mark u v
  | sym => exact .sym _
  | ap _ _ l r => exact .ap (l f) (r f)
  | bind _ w => exact .bind (w _)

theorem Edit.assign (h : Edit e i A B m n) {s t : X → T Y}
    (k : ∀ x, Edit e i A B (s x) (t x)) : Edit e i A B (sub s m) (sub t n) := by
  induction h generalizing Y with
  | mark u v =>
    rw [bothSub,shellSub,closedSub,closedSub,closedSub]
    exact .mark u v
  | sym x => exact k x
  | ap _ _ l r => exact .ap (l k) (r k)
  | bind _ w =>
    apply Edit.bind
    apply w
    intro x
    cases x with
    | none => exact .sym _
    | some a => exact (k a).renamed some

theorem Edit.contract {u v : T (Option X)} (h : Edit e i A B u v) (k : Edit e i A B m n) :
    Edit e i A B (sub (plug m) u) (sub (plug n) v) := by
  apply h.assign
  intro a
  cases a with
  | none => exact k
  | some => exact .sym _

theorem Edit.shell (h : Edit e i A B m n) :
    Edit e i A B (Call.shell m) (Call.shell n) :=
  .bind ((Edit.bind (.ap (.sym none) (h.renamed some))).renamed some)

theorem Edit.send (h : Edit e i A B m n) (t : T X) :
    Edit e i A B (Call.send e i t m) (Call.send e i t n) :=
  .ap (.ap (.ap (.ap h (.keep _)) (.keep _)) (.keep _)) (.keep _)

theorem mixedOpen (Q x y : Closed) (i : Nat) :
    Beta (both (prog Q) i (closedIn x : T X) (closedIn y))
      (shell (closedIn (Q ·ₗ x ·ₗ pick (prog Q) i y))) := by
  have z := weaken (mixed Q x y i) (Empty.elim : Empty → X)
  rw [renAsSub,bothSub,← renAsSub,← renAsSub,renAsSub _ (shell _),shellSub,← renAsSub] at z
  exact z

theorem markStep (f : Fixed (Q ·ₗ A) B) (a : Beta U A) (b : Beta V A)
    (h : Par (both (prog Q) i (closedIn U) (closedIn V)) m) :
    ∃ n, Edit (prog Q) i A B m n ∧ Beta (shell (closedIn B)) n := by
  cases h with
  | app left right =>
    obtain ⟨_,u,rfl⟩ := armStep left
    obtain ⟨_,v,rfl⟩ := armStep right
    exact ⟨_,.mark ((Red.step u .refl).sound.symm.trans a)
      ((Red.step v .refl).sound.symm.trans b),.refl⟩
  | root left right =>
    obtain ⟨x,u,k⟩ := armStep (Par.lam left)
    obtain ⟨y,v,rfl⟩ := armStep right
    have ex := (Red.step u .refl).sound.symm.trans a
    have ey := (Red.step v .refl).sound.symm.trans b
    rw [T.lam.inj k,expose]
    refine ⟨_,((Edit.mark ey ey).send (closedIn x)).shell,?_⟩
    apply Beta.symm
    apply shellBeta
    have z := (sendShell Q x B i).trans ((Beta.app (.app .refl ex) .refl).trans f)
    have zz := weaken z (Empty.elim : Empty → X)
    rw [renAsSub,sendSub,shellSub,← renAsSub,← renAsSub] at zz
    exact zz

theorem Edit.step (f : Fixed (Q ·ₗ A) B) (h : Edit (prog Q) i A B m l) (k : Par m n) :
    ∃ r, Edit (prog Q) i A B n r ∧ Beta l r := by
  induction h with
  | mark u v => exact markStep f u v k
  | sym => cases k; exact ⟨_,.sym _,.refl⟩
  | bind _ ih =>
    cases k with
    | lam a =>
      obtain ⟨_,p,q⟩ := ih a
      exact ⟨_,.bind p,.lam q⟩
  | ap m _ ih jh =>
    cases k with
    | app a b =>
      obtain ⟨_,p,q⟩ := ih a
      obtain ⟨_,u,v⟩ := jh b
      exact ⟨_,.ap p u,.app q v⟩
    | root a b =>
      cases m with
      | bind m =>
        obtain ⟨_,p,q⟩ := ih (.lam a)
        obtain ⟨_,u,v⟩ := jh b
        cases p with
        | bind p => exact ⟨_,p.contract u,(Beta.app q v).trans Beta.root⟩

theorem Edit.red (f : Fixed (Q ·ₗ A) B) (h : Edit (prog Q) i A B m l) (k : Red m n) :
    ∃ r, Edit (prog Q) i A B n r ∧ Beta l r := by
  induction k generalizing l with
  | refl => exact ⟨_,h,.refl⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.step f a
    obtain ⟨_,p,q⟩ := ih u
    exact ⟨_,p,v.trans q⟩

theorem marked (f : Fixed (Q ·ₗ A) B) {t : Closed} (k : Red (pick (prog Q) i A) t) :
    ∃ b, Edit (prog Q) i A B t b ∧ Beta b B := by
  have t : Edit (prog Q) i A B (both (prog Q) i (closedIn A : Closed) (closedIn A))
      (shell (closedIn B)) := .mark .refl .refl
  rw [closedSelf,closedSelf] at t
  obtain ⟨b,u,v⟩ := (t.send A).red f k
  exact ⟨b,u,v.symm.trans ((sendShell Q A B i).trans f)⟩

/-- Editing a closed part of a term still leaves a closed part. -/
theorem Edit.support (h : Edit e i A B m l) (s t : X → T Y)
    (w : sub s m = sub t m) : sub s l = sub t l := by
  induction h generalizing Y with
  | mark => rw [shellSub,shellSub,closedSub,closedSub]
  | sym => exact w
  | ap _ _ ih jh =>
    rw [sub,sub,ih _ _ (T.app.inj w).1,jh _ _ (T.app.inj w).2]
  | bind _ ih => exact congrArg T.lam (ih _ _ (T.lam.inj w))

theorem Edit.closed (h : Edit e i A B (closedIn U) n) :
    ∃ v, Edit e i A B U v ∧ n = closedIn v := by
  let s : X → Closed := fun _ => I
  have k := h.assign (s := s) (t := s) (fun _ => .keep _)
  rw [closedSub,closedSelf] at k
  refine ⟨_,k,?_⟩
  rw [closedIn,renSub]
  apply (subId n).symm.trans
  exact h.support _ _ (by simp only [closedSub])

theorem Edit.normalEq (h : Edit e i A B m n) (k : normal m = true) : n = m := by
  induction h with
  | mark => simp [both,arm,normal,absHead] at k
  | sym => rfl
  | bind _ ih => exact congrArg T.lam (ih k)
  | ap _ _ ih jh =>
    simp only [normal,Bool.and_eq_true] at k
    rw [ih k.1.2,jh k.2]

theorem Edit.inside (h : Edit e i A B (arm e j (closedIn U)) n) :
    ∃ v, Edit e i A B U v ∧ n = arm e j (closedIn v) := by
  rw [armShape] at h
  cases h with | bind a =>
   cases a with | bind a =>
    cases a with | bind a =>
     cases a with | ap m k =>
      cases m
      cases k with | ap left right =>
       obtain ⟨v,u,rfl⟩ := right.closed
       have f : normal (stem e j : T (Above X)) = true := stemNormal _ _ _
       rw [left.normalEq f]
       exact ⟨v,u,(armShape _ _ _).symm⟩

theorem Edit.across (h : Edit e j A B (both e i (closedIn U) (closedIn V)) n)
    (d : i ≠ j) :
    ∃ u v, Edit e j A B U u ∧ Edit e j A B V v ∧
      n = both e i (closedIn u) (closedIn v) := by
  generalize hs : both e i (closedIn U : T X) (closedIn V) = w at h
  cases h with
  | mark => exact (d (tagEq (T.app.inj hs).1)).elim
  | ap a b =>
    have g := T.app.inj hs
    rw [←g.1] at a
    rw [←g.2] at b
    obtain ⟨u,p,rfl⟩ := a.inside
    obtain ⟨v,q,rfl⟩ := b.inside
    exact ⟨_,_,p,q,rfl⟩
  | sym | bind => contradiction

end FrontierResearch.RowSeeds.Trace
