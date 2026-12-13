import FrontierResearch.Rigid

/-! A positive test on the syntax of two terms can choose an arbitrary
    second input. The first successful certificate supplies its code. -/
namespace FrontierResearch.Flexible
open T Data D E Histories DeedBox.Missed
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
variable {F G H X Y Z : Closed} {P Q : Closed → Prop}

/-- Application is used as a syntactic pair in a search. The search need
    not respect conversions of the whole application. -/
def Split (P Q : Closed → Prop) (w : Closed) :=
  ∃ x y : Closed, w = x ·ₗ y ∧ ∃ h : Closed, P (h ·ₗ x) ∧ Q (h ·ₗ y)

theorem splitSearch (s : Search P) (t : Search Q) (a : ClosedUnder P) (b : ClosedUnder Q) :
    Search (Split P Q) := by
  obtain ⟨f,hf,u⟩ := s
  obtain ⟨g,hg,v⟩ := t
  let op := fun d => syntaxOf (Interpret.term (l d))
  let bad := p z z
  let check := fun x d => pick (l x) bad
    (pick (f (p (op d) (l x)) (l (r d))) (g (p (op d) (r x)) (r (r d))) bad)
  have k : Build (fun d => op (r d)) := Interpret.codeBuild.after (.left (.right .input))
  refine ⟨check,.casesD (.left (.left .input)) (.fixed _)
    (.casesD (hf.two (.pair k (.left (.left .input))) (.left (.right (.right .input))))
      (hg.two (.pair k (.right (.left .input))) (.right (.right (.right .input))))
      (.fixed _)),?_⟩
  intro w
  constructor
  · rintro ⟨x,y,rfl,h,m,n⟩
    obtain ⟨d,e⟩ := Interpret.covers h
    obtain ⟨i,c⟩ := (u _).mp (a (Beta.app e.symm .refl) m)
    obtain ⟨j,q⟩ := (v _).mp (b (Beta.app e.symm .refl) n)
    refine ⟨p d (p i j),?_⟩
    change pick (enc Empty.elim x) bad (pick (f (syntaxOf (Interpret.term d ·ₗ x)) i)
      (g (syntaxOf (Interpret.term d ·ₗ y)) j) bad) = z
    rw [pickEnc,c,q]; rfl
  · rintro ⟨d,e⟩
    cases w with
    | var x => nomatch x
    | lam => cases e
    | app x y =>
      let h := Interpret.term (l d)
      change pick (enc Empty.elim x) bad (pick (f (syntaxOf (h ·ₗ x)) (l (r d)))
        (g (syntaxOf (h ·ₗ y)) (r (r d))) bad) = z at e
      rw [pickEnc] at e
      cases j : f (syntaxOf (h ·ₗ x)) (l (r d)) with
      | p _ _ => rw [j] at e; cases e
      | z =>
        rw [j] at e
        exact ⟨x,y,rfl,h,(u _).mpr ⟨_,j⟩,(v _).mpr ⟨_,e⟩⟩

def loop (U V N : Closed) : E :=
  test (c U ⬝ v 0) ⬝ (c Interpret.read ⬝ (c V ⬝ v 0)) ⬝ (v 1 ⬝ (c N ⬝ v 0))

/-- A hit decodes the proposed alternative. A miss advances the search.
    The initial syntax is assembled from the code of the program. -/
theorem steps {f : D → D → D} (a : Build (pack2 f)) :
    ∃ s : Nat → Closed, ∀ i,
      let d := listing.decode (listing.word i)
      let y := Interpret.term (l d)
      let u := f (syntaxOf (s 0 ·ₗ y)) (r d)
      (u = z → Beta (s i) y) ∧ (u ≠ z → Beta (s i) (s (i+1))) := by
  let d := fun x => listing.decode (r x)
  have b : Build d := listing.decodeBuild.after (.right .input)
  obtain ⟨U,tested⟩ := buildSound
    (a.two ((initialBuild.after (.left .input)).pair (Interpret.codeBuild.after b.left)) b.right)
  obtain ⟨V,code⟩ := buildSound b.left
  obtain ⟨N,next⟩ := buildSound
    (Build.pair (.left .input) (listing.nextBuild.after (.right .input)))
  let M := point (fn2 (loop U V N))
  let state := fun i => p (syntaxOf M) (listing.word i)
  let s := fun i => M ·ₗ lit (state i)
  refine ⟨s,?_⟩
  intro i
  let x := state i
  let w := consEnv (lit x) (consEnv M base)
  let y := Interpret.term (l (d x))
  let u := f (syntaxOf (s 0 ·ₗ y)) (r (d x))
  have check : Beta (value w (c U ⬝ v 0)) (lit u) := tested x
  have go : Beta (s i) (value w (loop U V N)) := openRec _ _
  change (u = z → Beta (s i) y) ∧ (u ≠ z → Beta (s i) (s (i+1)))
  cases j : u with
  | z =>
    rw [j] at check
    refine ⟨fun _ => go.trans ((chooseZ check _ _).trans ?_),fun h => (h rfl).elim⟩
    exact (Beta.app .refl (code x)).trans (Interpret.readSound _)
  | p _ _ =>
    rw [j] at check
    refine ⟨(fun h => by cases h),fun _ => go.trans ((chooseP check _ _).trans ?_)⟩
    exact Beta.app .refl (next x)

/-- The only soundness premise is that equivalent inputs cannot be
    distinguished. Cover every second argument by an interpreted tree. -/
theorem avoidPair (p : Search P) (no : ∀ x y : Closed, Beta x y → ¬ P (x ·ₗ y)) :
    ∃ t : Closed, ∀ d, ¬ P (t ·ₗ Interpret.term d) := by
  obtain ⟨f,a,e⟩ := p
  obtain ⟨s,h⟩ := steps a
  have miss (i : Nat) (b : Beta (s 0) (s i)) :
      let d := listing.decode (listing.word i)
      f (syntaxOf (s 0 ·ₗ Interpret.term (l d))) (r d) ≠ z :=
    fun k => no _ _ (b.trans ((h i).1 k)) ((e _).mpr ⟨_,k⟩)
  have stable (i : Nat) : Beta (s 0) (s i) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.trans ((h i).2 (miss i ih))
  refine ⟨s 0,?_⟩
  intro d q
  obtain ⟨u,c⟩ := (e _).mp q
  obtain ⟨i,r⟩ := listing.covers (D.p d u)
  have j := miss i (stable i)
  simp only [r,Data.l,Data.r] at j
  exact j c

/-- Different cuts can be tested by different maps and second inputs.
    The one resulting first input works for the entire list. -/
theorem cuts (l : List Closed) {P Q : Closed → Closed → Prop}
    (ps : ∀ y, Search (P y)) (qs : ∀ y, Search (Q y))
    (pc : ∀ y, ClosedUnder (P y)) (qc : ∀ y, ClosedUnder (Q y))
    (dis : ∀ y x, P y x → ¬ Q y x) :
    ∃ z : Closed, ∀ y ∈ l, ∀ h t : Closed, P y (h ·ₗ z) → ¬ Q y (h ·ₗ t) := by
  let test := fun y => Split (P y) (Q y)
  have search : Search (StreamGap.AnyOf l test) :=
    StreamGap.searchList l fun y => splitSearch (ps y) (qs y) (pc y) (qc y)
  have no (x y : Closed) (e : Beta x y) : ¬ StreamGap.AnyOf l test (x ·ₗ y) := by
    rintro ⟨u,_,_,_,eq,h,a,b⟩
    obtain ⟨rfl,rfl⟩ := T.app.inj eq
    exact dis u _ (pc u (Beta.app .refl e) a) b
  obtain ⟨z,m⟩ := avoidPair search no
  refine ⟨z,?_⟩
  intro y b h t a c
  obtain ⟨d,e⟩ := Interpret.covers t
  exact m d ⟨y,b,_,_,rfl,h,a,qc _ (Beta.app .refl e.symm) c⟩

/-- If a closed map takes z into the fixed set, it can reach no other
    fixed class on any input. Its nonfixed values are unrestricted. -/
def OnlyOneAt (F z : Closed) :=
  ∀ h t : Closed, Fixed F (h ·ₗ z) → Fixed F (h ·ₗ t) → Beta (h ·ₗ z) (h ·ₗ t)

def FlexibleAt (F z : Closed) :=
  ∃ h t : Closed, Fixed F (h ·ₗ z) ∧ Fixed F (h ·ₗ t) ∧ ¬ Beta (h ·ₗ z) (h ·ₗ t)

/-- No prescribed pair of inputs or outputs. -/
theorem finite (fin : ¬ Infinite F) : ∃ z, OnlyOneAt F z := by
  obtain ⟨l,all⟩ := finiteCover fin
  let P := fun y : Closed => Listed [y]
  have parts (y : Closed) := partition fin (P := P y) (listClosed _)
  let rest := fun y => Classical.choose (parts y)
  let Q := fun y => Listed (rest y)
  have dis (y x : Closed) (a : P y x) : ¬ Q y x := by
    rintro ⟨v,m,e⟩
    exact ((Classical.choose_spec (parts y)).1 _ m).2 (listClosed _ e a)
  obtain ⟨z,k⟩ := cuts l (P := P) (Q := Q) (fun _ => listSearch _)
    (fun _ => listSearch _) (fun _ => listClosed _) (fun _ => listClosed _) dis
  refine ⟨z,?_⟩
  intro h t a b
  obtain ⟨y,m,e⟩ := all _ a
  have p : P y (h ·ₗ z) := (Pointwise.one _ _).mpr e
  have q := ((Classical.choose_spec (parts y)).2 _ b).resolve_right (k y m h t p)
  exact e.trans ((Pointwise.one _ _).mp q).symm

theorem infinite (h : ∀ z, FlexibleAt F z) : Infinite F := by
  apply Classical.byContradiction
  intro fin
  obtain ⟨z,k⟩ := finite fin
  obtain ⟨g,t,p,q,n⟩ := h z
  exact n (k g t p q)

open Injective (it itAdd itCongr)

/-- The two settling times may differ. -/
theorem later {i j : Nat} (a : Fixed F (it F i X)) (b : i ≤ j) :
    Beta (it F j X) (it F i X) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [itAdd]
  exact Tail.fixedIter a k

theorem settle (k : OnlyOneAt F Z) {i j : Nat}
    (a : Fixed F (it F i (H ·ₗ Z))) (b : Fixed F (it F j (H ·ₗ X))) :
    Beta (it F i (H ·ₗ Z)) (it F j (H ·ₗ X)) := by
  obtain ⟨g,r⟩ := iterateMap F H (max i j)
  have p := (r Z).trans (later a (Nat.le_max_left ..))
  have q := (r X).trans (later b (Nat.le_max_right ..))
  exact p.symm.trans ((k g X (transport p.symm a) (transport q.symm b)).trans q)

/-- A fixed-class embedding transports the very same input backwards. -/
theorem pull (k : OnlyOneAt F Z) (g : ∀ t, Fixed G t → Fixed F (H ·ₗ t))
    (sep : ∀ x y, Fixed G x → Fixed G y → Beta (H ·ₗ x) (H ·ₗ y) → Beta x y) :
    OnlyOneAt G Z := by
  intro u t a b
  have p := applyPost H u Z
  have q := applyPost H u t
  apply sep _ _ a b
  exact p.symm.trans ((k _ _ (transport p.symm (g _ a)) (transport q.symm (g _ b))).trans q)

/-- Changing the input by a surjection preserves the obstruction. -/
theorem onto (k : OnlyOneAt F Z) (g : ∀ x, ∃ y : Closed, Beta (G ·ₗ y) x) :
    OnlyOneAt F (G ·ₗ Z) := by
  intro h t a b
  obtain ⟨y,d⟩ := g t
  have p := applyPost h G Z
  have q := (applyPost h G y).trans (Beta.app .refl d)
  exact p.symm.trans ((k _ _ (transport p.symm a) (transport q.symm b)).trans q)

theorem change (k : OnlyOneAt F Z) (e : Beta Z X) : OnlyOneAt F X := by
  intro h t a b
  have p : Beta (h ·ₗ Z) (h ·ₗ X) := .app .refl e
  exact p.symm.trans (k _ _ (transport p.symm a) b)

/-- In particular any finite number of applications is allowed. -/
theorem applyInput (k : OnlyOneAt F Z) (x : Closed) : OnlyOneAt F (Z ·ₗ x) :=
  change (onto (G := StreamGap.select x) k
    (fun y => ⟨const y,(StreamGap.selectRun x _).trans (constApply y x)⟩))
    (StreamGap.selectRun _ _)

theorem outside (k : OnlyOneAt F Z) (n : ¬ Unique F) : ¬ Ends F Z := by
  intro e
  obtain ⟨i,a⟩ := (endsIff F Z).mp e
  apply n
  refine ⟨_,a,?_⟩
  intro t b
  have p := itCongr (F := F) .refl i (identFixed Z)
  have q := identFixed t
  exact q.symm.trans ((settle (H := ident) (X := t) (i := i) (j := 0)
    k (transport p.symm a) (transport q.symm b)).symm.trans p)

/-- Vary both data inputs independently, after fixing a single Z.
    The alternate input can supply any desired values to the two calls. -/
theorem twoSlots (k : OnlyOneAt F Z) (h u v : Closed)
    (a : Fixed F (h ·ₗ (Z ·ₗ Factor.K) ·ₗ (Z ·ₗ const Factor.I)))
    (b : Fixed F (h ·ₗ u ·ₗ v)) :
    Beta (h ·ₗ (Z ·ₗ Factor.K) ·ₗ (Z ·ₗ const Factor.I)) (h ·ₗ u ·ₗ v) := by
  let g := lam (ren some h ·ₗ (var none ·ₗ ren some (Factor.K : Closed)) ·ₗ
    (var none ·ₗ ren some (const Factor.I : Closed)))
  have run (x : Closed) : Beta (g ·ₗ x) (h ·ₗ Injective.fst x ·ₗ Injective.snd x) := by
    apply Beta.trans Beta.root
    simp only [sub,cancel]
    exact .refl
  have p := run Z
  have q := (run (Injective.box u v)).trans
    (Beta.app (.app .refl (Injective.fstBox u v)) (Injective.sndBox u v))
  exact p.symm.trans ((k _ _ (transport p.symm a) (transport q.symm b)).trans q)

/-- Any pair satisfying the earlier test suffices. The new test need
    not preserve either member of a specified pair. -/
theorem fromPair (a : Fixed F X) (b : Fixed F Y)
    (d : ¬ Beta X Y) (p : Pointwise.Returns F X Y) (z : Closed) : FlexibleAt F z := by
  obtain ⟨h,u,v,w⟩ := p z
  by_cases q : Beta (h ·ₗ z) (h ·ₗ X)
  · exact ⟨h,Y,w,transport v.symm b,fun r => d (u.symm.trans (q.symm.trans (r.trans v)))⟩
  · exact ⟨h,X,w,transport u.symm a,q⟩

theorem constant (D z : Closed) : ¬ FlexibleAt (const D) z := by
  rintro ⟨h,t,a,b,d⟩
  exact d ((a.symm.trans (constApply _ _)).trans ((constApply _ _).symm.trans b))

theorem identity (z : Closed) : FlexibleAt ident z :=
  fromPair (identFixed _) (identFixed _) Bohm.sameViewsNotBeta.2.2.2 (Pointwise.identity _ _) z

theorem omegaControl :
    (∀ z, FlexibleAt Factor.omegaTerm z) ∧
    ¬ Pointwise.Returns Factor.omegaTerm Contexts.first Contexts.second := by
  obtain ⟨u,f,s,r⟩ := Rigid.Return.positive
  exact ⟨fromPair (f 0) (f 1) (fun e => Nat.zero_ne_one (s 0 1 e)) (r 0 1),
    Rigid.Return.negative.2.2.2.2⟩

end FrontierResearch.Flexible
