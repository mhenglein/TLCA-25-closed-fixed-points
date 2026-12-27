# ParameterCut.lean

[Statement and scope](parameter-cut.md) and [replay script](../../experiments/dec27-constants/check_cut.py). The archived source ends at the closing fence.

```lean
import FrontierResearch.Bohm
import FrontierResearch.Order
import FrontierResearch.Recurrence
import FrontierResearch.Flexible

namespace FrontierResearch.ParameterCut
open T Factor BohmSeed Bohm Relevant
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {m : T A} {l : T B} {e : Program} {i : Nat}
    {f : A → B} {g : Nat → B}

-- After a finite trace, substitute equal tails while changing only
-- ordinary names which have disappeared.
theorem agree (h : Track e i f g m l) {s t : B → T C}
    (tokens : ∀ d, s (g d) = t (g d))
    (ordinary : ∀ a, Uses a m → s (f a) = t (f a)) :
    sub s l = sub t l := by
  induction h generalizing C with
  | token d => exact tokens d
  | sym x => exact ordinary x rfl
  | ap _ _ ih jh =>
    rw [sub, sub, ih tokens (fun a w => ordinary a (.inl w)),
      jh tokens (fun a w => ordinary a (.inr w))]
  | abs _ ih =>
    apply congrArg lam
    apply ih
    · intro d
      simp only [Function.comp_apply, up, tokens]
    · rintro (_ | a) w
      · rfl
      · rw [Option.map,up,up,ordinary a w]

def picker (F : Closed) := read (compile F) (loop (compile F) 0)

theorem pickerFixed (F : Closed) : Fixed F (picker F) :=
  readFixed (loopFixed (compile F) 0)

def tailAt (e : Program) (u : Closed) (n : Nat) :=
  read e (nest e 0 (pack u) n ·ₗ tag 0)

theorem tailZero (F u : Closed) : Beta (tailAt (compile F) u 0) (F ·ₗ u) :=
  (readCongr _ (constApply (pack u) (tag 0))).trans (readPack F u)

theorem tailNext (F u : Closed) (n : Nat) :
    Beta (tailAt (compile F) u (n+1)) (F ·ₗ tailAt (compile F) u n) :=
  (readCongr _ (constApply (pack (tailAt (compile F) u n)) (tag 0))).trans
    (readPack F _)

def fillAt (e : Program) (u : Closed) (n : Nat) (x : T Unit) :
    Option Nat → T Unit
  | none => x
  | some d => closedIn (nest e 0 (pack u) (n-d))

theorem enough (u : Closed) (n : Nat) (x : T Unit) :
    Chain e 0 some (fillAt e u n x) n := by
  intro d hd
  change Beta (closedIn (nest e 0 (pack u) (n-d)))
    (layer e 0 (closedIn (nest e 0 (pack u) (n-(d+1)))) : T Unit)
  have w : n-d = (n-(d+1))+1 := by omega
  rw [w,nest,closedIn,renAsSub,layerSub,← renAsSub]
  exact .refl

def markInput (e : Program) (a o : Closed) : T (Option Nat) :=
  closedIn o ·ₗ (var (some 0) ·ₗ closedIn (tag 0) ·ₗ closedIn run ·ₗ
    closedIn (dataTerm e) ·ₗ closedIn a) ·ₗ var none

theorem start (F a o : Closed) :
    Track (compile F) 0 (fun _ : Unit => none) some
      (closedIn (o ·ₗ (picker F ·ₗ a)) ·ₗ var ()) (markInput (compile F) a o) := by
  let e := compile F
  have h (x : Closed) : Track e 0 (fun _ : Unit => none) some
      (closedIn x) (closedIn x) := by
    have q := Track.plain (closedIn x : T Unit) (e := e) (i := 0)
      (f := fun _ => (none : Option Nat)) (g := some)
    rw [closedIn,renAsSub (fun _ : Unit => (none : Option Nat)), subRen, ← closedIn] at q
    have eq : (fun _ : Empty => (var none : T (Option Nat))) = (fun x : Empty => var (Empty.elim x)) := by funext x; cases x
    rw [eq,← renAsSub] at q
    exact q
  unfold picker loop Factor.read closedIn markInput
  simp only [ren,seedRen]
  exact .ap (.ap (h o) (.ap (.ap (.ap (.ap (.token 0) (h _)) (h _)) (h _)) (h _))) (.sym ())

theorem decode (u a o : Closed) (n : Nat) (x : T Unit) :
    sub (fillAt e u n x) (markInput e a o) =
      closedIn (o ·ₗ (tailAt e u n ·ₗ a)) ·ₗ x := by
  simp only [markInput,sub,closedSub,fillAt,Nat.sub_zero]
  rfl

theorem finiteCut (F a o : Closed)
    (loss : ∃ t, Red (closedIn (o ·ₗ (picker F ·ₗ a)) ·ₗ var ()) t ∧ ¬Uses () t) :
    ∃ n, ∀ (u : Closed) (x y : T Unit),
      Beta (closedIn (o ·ₗ (tailAt (compile F) u n ·ₗ a)) ·ₗ x)
           (closedIn (o ·ₗ (tailAt (compile F) u n ·ₗ a)) ·ₗ y) := by
  obtain ⟨_,r,h⟩ := loss
  obtain ⟨_,t,k,w⟩ := (start F a o).red r
  refine ⟨k,?_⟩
  intro u x y
  have p := w _ (enough (e := compile F) u k x)
  have q := w _ (enough (e := compile F) u k y)
  rw [decode] at p q
  exact p.trans ((agree t (s := fillAt (compile F) u k x)
    (t := fillAt (compile F) u k y) (fun _ => rfl)
    (fun a z => False.elim (h (by cases a; exact z)))) ▸ q.symm)

theorem atParameter (F a v o : Closed)
    (keep : ∀ t : Closed, Beta (t ·ₗ a) v → Beta (F ·ₗ t ·ₗ a) v)
    (loss : ∃ t, Red (closedIn (o ·ₗ (picker F ·ₗ a)) ·ₗ var ()) t ∧ ¬Uses () t)
    (x y : T Unit) : Beta (closedIn (o ·ₗ v) ·ₗ x) (closedIn (o ·ₗ v) ·ₗ y) := by
  obtain ⟨n,h⟩ := finiteCut F a o loss
  have hn : Beta (tailAt (compile F) (const v) n ·ₗ a) v := by
    clear h
    induction n with
    | zero => exact (Beta.app (tailZero _ _) .refl).trans (keep _ (constApply _ _))
    | succ n ih => exact (Beta.app (tailNext _ _ n) .refl).trans (keep _ ih)
  have t := weaken (Beta.app (Beta.refl (m := o)) hn) (Empty.elim : Empty → Unit)
  exact (Beta.app t.symm .refl).trans ((h (const v) x y).trans (.app t .refl))


-- A closed right hand side ensures actual loss in a reduct.
theorem fresh (m : T A) (f : A → B) (b : B) (h : ∀ a, b ≠ f a) :
    ¬Uses b (ren f m) := by
  induction m generalizing B with
  | var a => exact h a
  | app _ _ ih jh => exact fun u => Or.elim u (ih _ _ h) (jh _ _ h)
  | lam _ ih =>
    apply ih (Option.map f) (some b)
    rintro (_|a) eq
    · contradiction
    · exact h a (Option.some.inj eq)

theorem lossOfClosed {m : T Unit} {c : Closed} (h : Beta m (closedIn c)) :
    ∃ t, Red m t ∧ ¬Uses () t := by
  obtain ⟨_,r,s⟩ := churchRosser.mp h
  obtain ⟨u,_,rfl⟩ := Recurrence.unrename c s
  exact ⟨_,r,fresh u _ _ (fun x => nomatch x)⟩

def mul (p a b : Closed) := p ·ₗ a ·ₗ b
def square (p : Closed) : Closed :=
  lam (closedIn p ·ₗ var none ·ₗ var none)
def engine (p : Closed) : Closed :=
  lam (lam (closedIn p ·ₗ (closedIn p ·ₗ (var (some none) ·ₗ var none) ·ₗ var none)
    ·ₗ (var (some none) ·ₗ var none)))
def test (p : Closed) : Closed :=
  lam (closedIn p ·ₗ (closedIn (picker (engine p)) ·ₗ var none) ·ₗ var none)

theorem sq (p x : Closed) : Beta (square p ·ₗ x) (mul p x x) := by
  apply Beta.trans Beta.root
  simp only [sub,closedSub,closedSelf,plug]
  exact .refl

theorem step (p t s : Closed) :
    Beta (engine p ·ₗ t ·ₗ s) (mul p (mul p (t ·ₗ s) s) (t ·ₗ s)) := by
  apply Beta.trans (.app Beta.root .refl)
  simp only [sub,closedSub,up,plug]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,closedSelf,cancel,plug]
  exact .refl

theorem seeTest (p s : Closed) :
    Beta (test p ·ₗ s) (mul p (picker (engine p) ·ₗ s) s) := by
  apply Beta.trans Beta.root
  simp only [sub,closedSub,closedSelf,plug]
  exact .refl

variable {p a z : Closed}

def Assoc (p : Closed) : Prop :=
  ∀ x y w, Beta (mul p (mul p x y) w) (mul p x (mul p y w))

theorem cong {x y u v : Closed} (h : Beta x y) (k : Beta u v) :
    Beta (mul p x u) (mul p y v) := .app (.app .refl h) k

theorem solve (p s : Closed) :
    let u := picker (engine p) ·ₗ s
    Beta (mul p (mul p u s) u) u :=
  (step p (picker (engine p)) s).symm.trans (.app (pickerFixed _) .refl)

theorem isPoint (ass : Assoc p) (s : Closed) : Fixed (square p) (test p ·ₗ s) := by
  let u := picker (engine p) ·ₗ s
  let q := mul p u s
  have t : Beta (test p ·ₗ s) q := seeTest p s
  have j : Beta (mul p q q) q :=
    (ass q u s).symm.trans (cong (solve p s) .refl)
  exact (sq _ _).trans ((cong t t).trans (j.trans t.symm))

theorem selected (ass : Assoc p)
    (left : ∀ x, Beta (mul p z x) z) (right : ∀ x, Beta (mul p x z) z)
    (fin : ¬Infinite (square p)) (s : Closed) :
    Beta (picker (engine p) ·ₗ s) z := by
  obtain ⟨k,h⟩ := Flexible.finite fin
  have r (v : Closed) := h (test p) v (isPoint ass k) (isPoint ass v)
  have f := (seeTest p s).symm.trans
    ((r s).symm.trans ((r z).trans ((seeTest p z).trans (right _))))
  exact (solve p s).symm.trans ((cong f .refl).trans (left _))

-- One arbitrary closed context o observes both elements at the same
-- free state. The conclusion compares open terms, not just closed instances.
theorem transfer (ass : Assoc p)
    (left : ∀ x, Beta (mul p z x) z) (right : ∀ x, Beta (mul p x z) z)
    (idem : Beta (mul p a a) a) (fin : ¬Infinite (square p))
    (o c : Closed)
    (loss : Beta (closedIn (o ·ₗ z) ·ₗ var ()) (closedIn c))
    (x y : T Unit) :
    Beta (closedIn (o ·ₗ a) ·ₗ x) (closedIn (o ·ₗ a) ·ₗ y) := by
  apply atParameter (engine p) a a o
  · intro t h
    exact (step p t a).trans ((cong ((cong h .refl).trans idem) h).trans idem)
  · have eq := selected ass left right fin a
    have ob := weaken (Beta.app (Beta.refl (m := o)) eq) (Empty.elim : Empty → Unit)
    exact lossOfClosed ((Beta.app ob .refl).trans loss)

theorem infiniteSquare (ass : Assoc p)
    (left : ∀ x, Beta (mul p z x) z) (right : ∀ x, Beta (mul p x z) z)
    (idem : Beta (mul p a a) a) (o c : Closed)
    (loss : Beta (closedIn (o ·ₗ z) ·ₗ var ()) (closedIn c))
    (x y : T Unit)
    (difference : ¬Beta (closedIn (o ·ₗ a) ·ₗ x) (closedIn (o ·ₗ a) ·ₗ y)) :
    Infinite (square p) := by
  apply Classical.byContradiction
  intro fin
  exact difference (transfer ass left right idem fin o c loss x y)

def compose (a v : Closed) : Closed :=
  lam (ren some a ·ₗ (ren some v ·ₗ var none))

theorem forget (v : Closed) :
    ren (fun _ : Unit => (none : Option Empty)) (closedIn v) = ren some v := by
  rw [closedIn,renAsSub (fun _ : Unit => (none : Option Empty)),subRen]
  have h : (fun _ : Empty => (var none : T (Option Empty))) = (fun x => var (some x)) := by
    funext x; cases x
  rw [h,← renAsSub]

theorem openCompose (a v w : Closed)
    (h : Beta (closedIn a ·ₗ (closedIn v ·ₗ var ()))
              (closedIn a ·ₗ (closedIn w ·ₗ var ()))) :
    Beta (compose a v) (compose a w) := by
  have h' := weaken h (fun _ : Unit => (none : Option Empty))
  simp only [ren,forget] at h'
  exact .lam h'

-- Only these two products must agree with actual composition.
theorem constantAbsorber (ass : Assoc p)
    (left : ∀ x, Beta (mul p z x) z) (right : ∀ x, Beta (mul p x z) z)
    (idem : Beta (mul p a a) a) (distinct : ¬Beta a z)
    (aa : Beta (mul p a a) (compose a a))
    (az : Beta (mul p a z) (compose a z))
    (c : Closed) (absorber : Beta z (const c)) :
    Infinite (square p) := by
  apply Classical.byContradiction
  intro fin
  have unit (v : Closed) : Beta (closedIn (ident ·ₗ v) : T Unit) (closedIn v) :=
    weaken (identFixed v) Empty.elim
  have loss : Beta (closedIn (ident ·ₗ z) ·ₗ var ()) (closedIn c) := by
    apply Beta.trans (Beta.app ((unit z).trans (weaken absorber Empty.elim)) .refl)
    rw [closedIn,renAsSub,const,sub,shift,← renAsSub]
    exact constApply _ _
  have hx := transfer ass left right idem fin ident c loss
    (closedIn a ·ₗ var ()) (closedIn z ·ₗ var ())
  have eq := openCompose a a z
    ((Beta.app (unit a).symm .refl).trans (hx.trans (.app (unit a) .refl)))
  exact distinct (idem.symm.trans (aa.trans (eq.trans (az.symm.trans (right a)))))

def column (p z : Closed) : Closed :=
  lam (closedIn p ·ₗ var none ·ₗ closedIn z)

theorem atColumn (p z x : Closed) : Beta (column p z ·ₗ x) (mul p x z) := by
  apply Beta.trans Beta.root
  simp only [sub,closedSub,closedSelf,plug]
  exact .refl

-- The image of this column consists entirely of idempotents.
theorem rightOfLeft (ass : Assoc p)
    (left : ∀ x, Beta (mul p z x) z) (fin : ¬Infinite (square p)) :
    ∀ x, Beta (mul p x z) z := by
  have fixed (v : Closed) : Fixed (square p) (column p z ·ₗ v) := by
    have j := atColumn p z v
    exact (sq _ _).trans ((cong j j).trans ((ass v z (mul p v z)).trans
      ((cong .refl (left _)).trans j.symm)))
  obtain ⟨k,h⟩ := Flexible.finite fin
  have r (v : Closed) := h (column p z) v (fixed k) (fixed v)
  intro x
  exact (atColumn p z x).symm.trans ((r x).symm.trans
    ((r z).trans ((atColumn _ _ _).trans (left _))))

theorem constantLeft (ass : Assoc p)
    (left : ∀ x, Beta (mul p z x) z)
    (idem : Beta (mul p a a) a) (distinct : ¬Beta a z)
    (aa : Beta (mul p a a) (compose a a))
    (az : Beta (mul p a z) (compose a z))
    (c : Closed) (absorber : Beta z (const c)) :
    Infinite (square p) := by
  apply Classical.byContradiction
  intro fin
  exact fin (constantAbsorber ass left (rightOfLeft ass left fin)
    idem distinct aa az c absorber)

-- Discharge the representation assumptions for a specific closed product.
def projected (R : Closed) : Closed :=
  lam (lam (lam (closedIn R ·ₗ var (some (some none)) ·ₗ
    (closedIn R ·ₗ var (some none) ·ₗ var none))))

theorem emptyRen (v : Closed) (r : Empty → A) : ren r v = closedIn v := by
  have h : r = Empty.elim := by funext x; cases x
  rw [h]; rfl

theorem projectAt (R x y : Closed) :
    Beta (mul (projected R) x y) (compose (R ·ₗ x) (R ·ₗ y)) := by
  apply Beta.trans (.app Beta.root .refl)
  simp only [sub,closedSub,up,plug]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,up,plug,shift,cancel,compose,ren]
  simp only [emptyRen]
  exact .refl

theorem cc {u v w d : Closed} (f : Beta u v) (g : Beta w d) :
    Beta (compose u w) (compose v d) :=
  .lam (.app (weaken f some) (.app (weaken g some) .refl))

theorem composeAt (a b : Closed) (x : T Unit) :
    Beta (closedIn (compose a b) ·ₗ x) (closedIn a ·ₗ (closedIn b ·ₗ x)) := by
  unfold closedIn compose
  simp only [ren,renRen]
  apply Beta.trans Beta.root
  simp only [sub,subRen,plug,Option.map_none,Option.map_some]
  rw [← renAsSub,← renAsSub]
  exact .refl

theorem compAssoc (a b d : Closed) :
    Beta (compose (compose a b) d) (compose a (compose b d)) := by
  have q := (composeAt a b (closedIn d ·ₗ var ())).trans
    (Beta.app (Beta.refl (m := (closedIn a : T Unit))) (composeAt b d (var ())).symm)
  have w := weaken q (fun _ : Unit => (none : Option Empty))
  simp only [ren,forget] at w
  exact .lam w

theorem constComp (c d : Closed) : Beta (compose (const c) d) (const c) := by
  have r : Beta (closedIn (const c) ·ₗ (closedIn d ·ₗ var ())) (closedIn c) := by
    rw [closedIn,renAsSub,const,sub,shift,← renAsSub]
    exact constApply _ _
  have w := weaken r (fun _ : Unit => (none : Option Empty))
  simp only [ren,forget] at w
  exact .lam w

def ClosedProducts (R : Closed) : Prop :=
  ∀ x y, Fixed R (compose (R ·ₗ x) (R ·ₗ y))

theorem imageAssoc {R : Closed} (cl : ClosedProducts R) : Assoc (projected R) := by
  have fix (x y : Closed) : Beta (R ·ₗ mul (projected R) x y) (compose (R ·ₗ x) (R ·ₗ y)) :=
    (Beta.app .refl (projectAt R x y)).trans (cl x y)
  intro x y w
  exact (projectAt _ _ _).trans ((cc (fix x y) .refl).trans
    ((compAssoc _ _ _).trans ((cc .refl (fix y w).symm).trans (projectAt _ _ _).symm)))

theorem exactFixed {R : Closed} (cl : ClosedProducts R) (t : Closed) :
    Fixed (square (projected R)) t ↔ Fixed R t ∧ Beta (compose t t) t := by
  have q := (sq (projected R) t).trans (projectAt _ _ _)
  constructor
  · intro h
    have d := q.symm.trans h
    have r := (Beta.app (Beta.refl (m := R)) d.symm).trans ((cl t t).trans d)
    exact ⟨r,(cc r.symm r.symm).trans d⟩
  · rintro ⟨r,j⟩
    exact q.trans ((cc r r).trans j)

theorem compositionCase {R : Closed} (cl : ClosedProducts R)
    (c : Closed) (hit : Fixed R (const c)) (ha : Fixed R a)
    (idem : Beta (compose a a) a) (distinct : ¬Beta a (const c)) :
    Infinite (square (projected R)) := by
  have left (x : Closed) : Beta (mul (projected R) (const c) x) (const c) :=
    (projectAt R _ x).trans ((cc hit .refl).trans (constComp c _))
  have aa := (projectAt R a a).trans (cc ha ha)
  exact constantLeft (imageAssoc cl) left (aa.trans idem) distinct aa
    ((projectAt R a _).trans (cc ha hit)) c .refl

-- Count the actual idempotents, with every closed input allowed.
theorem manyIdempotents {R : Closed} (cl : ClosedProducts R)
    (c : Closed) (hit : Fixed R (const c)) (ha : Fixed R a)
    (idem : Beta (compose a a) a) (distinct : ¬Beta a (const c)) :
    ∃ t : Nat → Closed, (∀ n, Fixed R (t n) ∧ Beta (compose (t n) (t n)) (t n)) ∧
      ∀ i j, Beta (t i) (t j) → i = j := by
  obtain ⟨t,h,d⟩ := compositionCase cl c hit ha idem distinct
  exact ⟨t,fun n => (exactFixed cl _).mp (h n),d⟩

-- The obvious selector for a finite set with two answers cannot be used.
theorem noFixedSelector {F S x y : Closed} (fin : ¬Infinite F)
    (into : ∀ t, Fixed F (S ·ₗ t))
    (sx : Fixed S x) (sy : Fixed S y) : Beta x y := by
  obtain ⟨k,h⟩ := Flexible.finite fin
  have r (v : Closed) := h S v (into k) (into v)
  exact (Beta.symm sx).trans (((r x).symm.trans (r y)).trans sy)

-- Identity is an example of a retraction satisfying the hypotheses.
theorem control : Infinite (square (projected ident)) := by
  have diag : Beta (compose ident ident) ident := by
    apply Beta.lam
    have idAt (t : T (Option Empty)) : Beta (ren some ident ·ₗ t) t := Beta.root
    exact (idAt _).trans (idAt _)
  have different : ¬Beta ident (const ident) := by
    intro eq
    have d := rigidBeta (normalRigid (m := ident) rfl)
      (normalRigid (m := const ident) rfl) eq
    cases T.lam.inj d
  exact compositionCase (R := ident) (fun _ _ => identFixed _)
    ident (identFixed _) (identFixed ident) diag different

-- One distinguished parameter for all families and all observers. Only the
-- two indicated results need be F-fixed. No product or retraction is involved.
theorem finiteTest {F : Closed} (fin : ¬Infinite F) :
    ∃ k : Closed, ∀ G a d o c : Closed,
      Fixed F (d ·ₗ (picker G ·ₗ k)) →
      Fixed F (d ·ₗ (picker G ·ₗ a)) →
      Beta (closedIn (o ·ₗ (d ·ₗ (picker G ·ₗ k))) ·ₗ var ()) (closedIn c) →
      ∃ n, ∀ (u : Closed) (x y : T Unit),
        Beta (closedIn (o ·ₗ (d ·ₗ (tailAt (compile G) u n ·ₗ a))) ·ₗ x)
             (closedIn (o ·ₗ (d ·ₗ (tailAt (compile G) u n ·ₗ a))) ·ₗ y) := by
  obtain ⟨k,h⟩ := Flexible.finite fin
  refine ⟨k,?_⟩
  intro G a d o c fk fa loss
  have act (p q : Closed) (x : Closed) :
      Beta (compose p q ·ₗ x) (p ·ₗ (q ·ₗ x)) := by
    apply Beta.trans Beta.root
    simp only [sub,subRen,plug]
    rw [← renAsSub,← renAsSub,emptyRen p,emptyRen q,closedSelf,closedSelf]
    exact .refl
  have fix (x : Closed) (f : Fixed F (d ·ₗ (picker G ·ₗ x))) :
      Fixed F (compose d (picker G) ·ₗ x) :=
    (Beta.app .refl (act _ _ _)).trans (f.trans (act _ _ _).symm)
  have w := (act d (picker G) a).symm.trans
    ((h _ a (fix k fk) (fix a fa)).symm.trans (act _ _ _))
  have b (v : Closed) (x : T Unit) :
      Beta (closedIn (compose o d ·ₗ v) ·ₗ x) (closedIn (o ·ₗ (d ·ₗ v)) ·ₗ x) :=
    .app (weaken (act _ _ _) Empty.elim) .refl
  have r := (b (picker G ·ₗ a) (var ())).trans
    ((Beta.app (weaken (Beta.app (Beta.refl (m := o)) w) Empty.elim) .refl).trans loss)
  obtain ⟨n,j⟩ := finiteCut G a (compose o d) (lossOfClosed r)
  exact ⟨n,fun u x y => (b _ x).symm.trans ((j u x y).trans (b _ y))⟩

-- A closed fixed point with a uniform finite bound for each lost argument.
def liftOp (F : Closed) : Closed :=
  lam (lam (closedIn F ·ₗ (var (some none) ·ₗ var none)))

theorem liftAt (F w s : Closed) :
    Beta (liftOp F ·ₗ w ·ₗ s) (F ·ₗ (w ·ₗ s)) := by
  apply Beta.trans (.app Beta.root .refl)
  simp only [sub,closedSub,up,plug]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,closedSelf,cancel,plug]
  exact .refl

def iter (F v : Closed) : Nat → Closed
  | 0 => v
  | n+1 => F ·ₗ iter F v n

theorem uniformPower (F : Closed) :
    ∃ m : Closed, Fixed F m ∧ ∀ o c : Closed,
      Beta (closedIn (o ·ₗ m) ·ₗ var ()) (closedIn c) →
      ∃ n, ∀ (v : Closed) (x y : T Unit),
        Beta (closedIn (o ·ₗ iter F v (n+1)) ·ₗ x)
             (closedIn (o ·ₗ iter F v (n+1)) ·ₗ y) := by
  let G := liftOp F
  refine ⟨picker G ·ₗ ident, (liftAt F _ _).symm.trans (.app (pickerFixed G) .refl),?_⟩
  intro o c loss
  obtain ⟨n,j⟩ := finiteCut G ident o (lossOfClosed loss)
  refine ⟨n,?_⟩
  intro v x y
  have hn : Beta (tailAt (compile G) (const v) n ·ₗ ident) (iter F v (n+1)) := by
    clear j
    induction n with
    | zero =>
      exact (Beta.app (tailZero _ _) .refl).trans ((liftAt F _ _).trans (.app .refl (constApply _ _)))
    | succ n ih =>
      exact (Beta.app (tailNext _ _ n) .refl).trans ((liftAt F _ _).trans (.app .refl ih))
  have t := weaken (Beta.app (Beta.refl (m := o)) hn) (Empty.elim : Empty → Unit)
  exact (Beta.app t.symm .refl).trans ((j (const v) x y).trans (.app t .refl))

#print axioms finiteTest
#print axioms uniformPower

#print axioms manyIdempotents
#print axioms noFixedSelector
#print axioms control
#print axioms exactFixed
#print axioms compositionCase
#print axioms rightOfLeft
#print axioms constantLeft
#print axioms constantAbsorber
#print axioms pickerFixed
#print axioms finiteCut
#print axioms atParameter
#print axioms selected
#print axioms transfer
#print axioms infiniteSquare
end FrontierResearch.ParameterCut
```
