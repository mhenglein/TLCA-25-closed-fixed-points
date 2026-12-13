import FrontierResearch.Flexible
import FrontierResearch.RawChange.Single

/-! A single equation may be used many times, backwards and under arbitrary
    closed contexts. The intermediate terms need not be fixed. -/
namespace FrontierResearch.Equations
open T Data D Histories DeedBox.Missed RawChange.Ground
open RawChange.Single (Equation)
local infixl:70 " ·ₗ " => T.app
variable {x y a b c d F : Closed}

/-- Equality in the least closed applicative congruence adding x = y. -/
abbrev Extend (x y : Closed) := Gen (Equation x y)

theorem collapse (e : Beta x y) (p : Extend x y a b) : Beta a b := by
  refine least betaTheory ?_ p
  rintro _ _ ⟨rfl,rfl⟩
  exact e

/-- Evaluate a leaf. The first field of q holds the proposed equation,
    the second is a schedule supplying witnesses for the tree. -/
def leaf (q : D) :=
  let v := syntaxOf (Interpret.term (l (r q)))
  pick (r q) (l q) (p v v)

/-- A branch reverses, applies, or chains its two computed pairs.
    An invalid middle comparison keeps an already justified pair. -/
def combine (tag u v : D) :=
  pick tag (p (r u) (l u))
    (pick (l tag) (p (p (l u) (l v)) (p (r u) (r v)))
      (pick (comparison.verify (p (p (r u) (l v)) (r tag))) (p (l u) (r v)) u))

def run : D → D → D
  | z, q => leaf q
  | p s t, q => combine (l (r q)) (run s (p (l q) (l (r (r q)))))
      (run t (p (l q) (r (r (r q)))))

theorem runBuild : Build (pack2 run) := by
  let g := fun t => combine (l (r (r (l t)))) (l (r t)) (r (r t))
  apply Build.tree _ (fun t => p (l (r t)) (l (r (r (r t)))))
    (fun t => p (l (r t)) (r (r (r (r t))))) g
  · have b := Interpret.codeBuild.after (.left (.right .input))
    exact .casesD (.right .input) (.left .input) (.pair b b)
  · exact .pair (.left (.right .input)) (.left (.right (.right (.right .input))))
  · exact .pair (.left (.right .input)) (.right (.right (.right (.right .input))))
  · have k : Build (fun t => l (r (r (l t)))) := .left (.right (.right (.left .input)))
    have u : Build (fun t => l (r t)) := .left (.right .input)
    have v : Build (fun t => r (r t)) := .right (.right .input)
    exact .casesD k (.pair u.right u.left)
      (.casesD k.left (.pair (.pair u.left v.left) (.pair u.right v.right))
        (.casesD (comparison.build.after (.pair (.pair u.right v.left) k.right))
          (.pair u.left v.right) u))
  · intro _ _ _; rfl

theorem sound (x y : Closed) (t s : D) :
    ∃ a b, run t (p (syntaxOf (x ·ₗ y)) s) = syntaxOf (a ·ₗ b) ∧ Extend x y a b := by
  induction t generalizing s with
  | z =>
    cases s with
    | z => exact ⟨x,y,rfl,.add ⟨rfl,rfl⟩⟩
    | p i _ => exact ⟨Interpret.term i,Interpret.term i,rfl,.base .refl⟩
  | p i j f h =>
    obtain ⟨a,b,u,e⟩ := f (l (r s))
    obtain ⟨c,d,v,m⟩ := h (r (r s))
    change ∃ w t, combine (l s) (run i (p (syntaxOf (x ·ₗ y)) (l (r s))))
      (run j (p (syntaxOf (x ·ₗ y)) (r (r s)))) = syntaxOf (w ·ₗ t) ∧ Extend x y w t
    rw [u,v]
    cases l s with
    | z => exact ⟨b,a,rfl,.flip e⟩
    | p k script =>
      cases k with
      | z => exact ⟨a ·ₗ c,b ·ₗ d,rfl,.apply e m⟩
      | p _ _ =>
        change ∃ w t, pick (comparison.verify (p (syntaxOf (b ·ₗ c)) script))
          (syntaxOf (a ·ₗ d)) (syntaxOf (a ·ₗ b)) = syntaxOf (w ·ₗ t) ∧ Extend x y w t
        cases r : comparison.verify (p (syntaxOf (b ·ₗ c)) script) with
        | z =>
          have q := (comparison.correct b c).mpr ⟨_,r⟩
          exact ⟨a,d,rfl,.chain (.chain e (.base q)) m⟩
        | p _ _ => exact ⟨a,b,rfl,e⟩

/-- Completeness is up to conversion at each endpoint. The terms on the
    two sides of a concatenation therefore need not be literally equal. -/
def Seen (x y a b : Closed) :=
  ∃ t s u v, run t (p (syntaxOf (x ·ₗ y)) s) = syntaxOf (u ·ₗ v) ∧ Beta u a ∧ Beta v b

theorem complete (e : Extend x y a b) : Seen x y a b := by
  induction e with
  | base eq =>
    obtain ⟨i,h⟩ := Interpret.covers _
    exact ⟨z,p i z,_,_,rfl,h,h.trans eq⟩
  | add h =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨z,z,_,_,rfl,.refl,.refl⟩
  | flip _ ih =>
    obtain ⟨i,s,a,b,e,u,v⟩ := ih
    refine ⟨p i z,p z (p s z),b,a,?_,v,u⟩
    simp only [run,l,r,e]; rfl
  | chain _ _ ih jh =>
    obtain ⟨i,s,a,b,e,u,v⟩ := ih
    obtain ⟨j,t,c,d,f,g,h⟩ := jh
    obtain ⟨script,m⟩ := (comparison.correct b c).mp (v.trans g.symm)
    refine ⟨p i j,p (p (p z z) script) (p s t),a,d,?_,u,h⟩
    simp only [run,l,r,e,f]
    change pick (comparison.verify (p (p (syntaxOf b) (syntaxOf c)) script)) _ _ = _
    rw [m]; rfl
  | apply _ _ ih jh =>
    obtain ⟨i,s,a,b,e,u,v⟩ := ih
    obtain ⟨j,t,c,d,f,g,h⟩ := jh
    refine ⟨p i j,p (p z z) (p s t),a ·ₗ c,b ·ₗ d,?_,.app u g,.app v h⟩
    simp only [run,l,r,e,f]; rfl

/-- A search may accept one representative and reject another. Only its
    action on equal inputs and on the pairs to be protected will matter. -/
def Checked (f : D → D → D) (w : Closed) :=
  ∃ i s j, f (run i (p (syntaxOf w) s)) j = z

theorem checkedSearch {f : D → D → D} (g : Build (pack2 f)) :
    Search (Checked f) := by
  let test := fun x d => f (run (l d) (p x (l (r d)))) (r (r d))
  refine ⟨test, g.two (runBuild.two (.left (.right .input))
    (.pair (.left .input) (.left (.right (.right .input))))) (.right (.right (.right .input))),?_⟩
  intro X
  constructor
  · rintro ⟨i,s,j,h⟩
    exact ⟨p i (p s j),h⟩
  · rintro ⟨d,h⟩
    exact ⟨l d,l (r d),r (r d),h⟩

/-- No hypothesis on computability of the *negative* answers. -/
def Separated (F : Closed) :=
  ∃ P : Closed → Prop, Search P ∧
    (∀ a b : Closed, Beta a b → ¬ P (a ·ₗ b)) ∧
    ∀ a b : Closed, Fixed F a → Fixed F b → ¬ Beta a b → P (a ·ₗ b)

def Keeps (F x : Closed) :=
  ∀ y a b : Closed, Fixed F a → Fixed F b → Extend x y a b → Beta a b

theorem replace (e : Beta y c) (h : Extend x y a b) : Extend x c a b := by
  refine least (generated _) ?_ h
  rintro _ _ ⟨rfl,rfl⟩
  exact .chain (.add ⟨rfl,rfl⟩) (.base e.symm)

/-- An accepted certificate would force its own equation in pure β.
    Completeness supplies representatives of the two endpoints. -/
theorem protect {P : Closed → Prop} (s : Search P)
    (dis : ∀ a b : Closed, Beta a b → ¬ P (a ·ₗ b)) :
    ∃ x, ∀ y a b : Closed, Extend x y a b →
      ∃ u v, Beta u a ∧ Beta v b ∧ ¬ P (u ·ₗ v) := by
  obtain ⟨f,g,test⟩ := s
  have no (x y : Closed) (e : Beta x y) : ¬ Checked f (x ·ₗ y) := by
    rintro ⟨i,s,j,h⟩
    obtain ⟨a,b,u,v⟩ := sound x y i s
    rw [u] at h
    exact dis a b (collapse e v) ((test _).mpr ⟨_,h⟩)
  obtain ⟨x,m⟩ := Flexible.avoidPair (checkedSearch g) no
  refine ⟨x,?_⟩
  intro y a b e
  obtain ⟨d,w⟩ := Interpret.covers y
  obtain ⟨i,s,u,v,q,h,l⟩ := complete (replace w.symm e)
  refine ⟨u,v,h,l,?_⟩
  intro bad
  obtain ⟨j,t⟩ := (test _).mp bad
  exact m d ⟨i,s,j,by rw [q]; exact t⟩

/-- Protect all original fixed classes simultaneously, for every assignment. -/
theorem keep (k : Separated F) : ∃ x, Keeps F x := by
  obtain ⟨P,s,dis,all⟩ := k
  obtain ⟨x,m⟩ := protect s dis
  refine ⟨x,?_⟩
  intro y a b fa fb e
  obtain ⟨u,v,h,l,avoid⟩ := m y a b e
  exact Classical.byContradiction fun n =>
    avoid (all u v (transport h.symm fa) (transport l.symm fb)
      (fun uv => n (h.symm.trans (uv.trans l))))

def Shields (x a b : Closed) := ∀ y : Closed, ¬ Extend x y a b

/-- Stability refers to the two children of the syntax tree separately. -/
def Stable (P : Closed → Prop) :=
  ∀ {a b u v : Closed}, Beta a u → Beta b v → P (a ·ₗ b) → P (u ·ₗ v)

theorem stableSplit (l r : List Closed) : Stable (Flexible.Split (Listed l) (Listed r)) := by
  rintro a b u v e f ⟨w,t,g,h,p,q⟩
  obtain ⟨rfl,rfl⟩ := T.app.inj g
  exact ⟨u,v,rfl,h,listClosed _ (.app .refl e) p,listClosed _ (.app .refl f) q⟩

def Detects (R : Rel) := ∃ P : Closed → Prop, Search P ∧ Stable P ∧
  (∀ a b : Closed, Beta a b → ¬ P (a ·ₗ b)) ∧ ∀ a b, R a b → P (a ·ₗ b)

theorem pairsTest (pairs : List (Closed × Closed))
    (diff : ∀ ab ∈ pairs, ¬ Beta ab.1 ab.2) :
    Detects (fun a b => (a,b) ∈ pairs) := by
  let test := fun ab : Closed × Closed => Flexible.Split (Listed [ab.1]) (Listed [ab.2])
  let many := fun l : List (Closed × Closed) => fun w => ∃ ab ∈ l, test ab w
  have search (l) : Search (many l) := by
    induction l with
    | nil => simp only [many,List.not_mem_nil,false_and,exists_false]; exact emptySearch
    | cons ab l ih =>
      have e : many (ab :: l) = fun w => test ab w ∨ many l w := by
        funext w
        simp only [many,List.mem_cons,or_and_right,exists_or,exists_eq_left]
      rw [e]
      exact (Flexible.splitSearch (listSearch _) (listSearch _) (listClosed _)
        (listClosed _)).union ih
  have dis (a b : Closed) (e : Beta a b) : ¬ many pairs (a ·ₗ b) := by
    rintro ⟨ab,f,u,v,h,t,p,q⟩
    obtain ⟨rfl,rfl⟩ := T.app.inj h
    exact diff ab f (((Pointwise.one _ _).mp p).symm.trans
      ((Beta.app .refl e).trans ((Pointwise.one _ _).mp q)))
  refine ⟨many pairs,search pairs,?_,dis,?_⟩
  · rintro a b u v e f ⟨ab,h,p⟩
    exact ⟨ab,h,stableSplit _ _ e f p⟩
  · intro a b h
    exact ⟨(a,b),h,a,b,rfl,ident,(Pointwise.one _ _).mpr (identFixed _),
      (Pointwise.one _ _).mpr (identFixed _)⟩

/-- An arbitrary finite list of inequations can be protected, with no
    hypothesis on the number of fixed points of any program. -/
theorem shield (pairs : List (Closed × Closed))
    (diff : ∀ ab ∈ pairs, ¬ Beta ab.1 ab.2) :
    ∃ x, ∀ ab ∈ pairs, Shields x ab.1 ab.2 := by
  obtain ⟨P,s,t,dis,all⟩ := pairsTest pairs diff
  obtain ⟨x,m⟩ := protect s dis
  refine ⟨x,?_⟩
  intro ab f y e
  obtain ⟨u,v,h,l,avoid⟩ := m y _ _ e
  exact avoid (t h.symm l.symm (all _ _ f))

def Different (F : Closed) : Rel := fun a b => Fixed F a ∧ Fixed F b ∧ ¬ Beta a b

/-- The finite cover supplies the positive test without deciding β.
    It is harmless to accept some unequal pairs outside the fixed set. -/
theorem finiteTest (fin : ¬ Infinite F) : Detects (Different F) := by
  obtain ⟨l,all⟩ := finiteCover fin
  let P := fun y : Closed => Listed [y]
  have parts (y : Closed) := partition fin (P := P y) (listClosed _)
  let rest := fun y => Classical.choose (parts y)
  let Q := fun y => Listed (rest y)
  let test := fun y => Flexible.Split (P y) (Q y)
  refine ⟨StreamGap.AnyOf l test, StreamGap.searchList l (fun y =>
    Flexible.splitSearch (listSearch _) (listSearch _) (listClosed _) (listClosed _)),?_,?_,?_⟩
  · rintro a b u v e f ⟨y,h,p⟩
    exact ⟨y,h,stableSplit _ _ e f p⟩
  · rintro a b e ⟨y,_,u,v,h,t,p,w,i,q⟩
    obtain ⟨rfl,rfl⟩ := T.app.inj h
    exact ((Classical.choose_spec (parts y)).1 _ i).2
      (listClosed _ ((Beta.app (m := t) .refl e).trans q) p)
  · rintro a b ⟨fa,fb,n⟩
    obtain ⟨y,i,u⟩ := all _ fa
    have r : P y a := (Pointwise.one _ _).mpr u
    have v : Q y b := ((Classical.choose_spec (parts y)).2 b fb).resolve_left
      (fun h => n (u.trans ((Pointwise.one _ _).mp h).symm))
    exact ⟨y,i,a,b,rfl,ident,listClosed _ (identFixed a).symm r,
      listClosed _ (identFixed b).symm v⟩

theorem separated (fin : ¬ Infinite F) : Separated F := by
  obtain ⟨P,s,_,dis,all⟩ := finiteTest fin
  exact ⟨P,s,dis,fun a b p q n => all a b ⟨p,q,n⟩⟩

theorem finite (fin : ¬ Infinite F) : ∃ x, Keeps F x := keep (separated fin)

theorem infinite (h : ∀ x, ¬ Keeps F x) : Infinite F := by
  apply Classical.byContradiction
  intro fin
  obtain ⟨x,k⟩ := finite fin
  exact h x k

theorem oneInput (k : Keeps F x) : Flexible.OnlyOneAt F x := by
  intro h y u v
  exact k y _ _ u v (.apply (.base .refl) (.add ⟨rfl,rfl⟩))

theorem constant (a x : Closed) : Keeps (const a) x := by
  intro y b c u v _
  exact (u.symm.trans (constApply _ _)).trans ((constApply _ _).symm.trans v)

theorem identity (x : Closed) : ¬ Keeps ident x := by
  obtain ⟨h,y,u,v,n⟩ := Flexible.identity x
  exact fun k => n (oneInput k h y u v)

theorem omega (x : Closed) : ¬ Keeps Factor.omegaTerm x := by
  obtain ⟨h,y,u,v,n⟩ := Flexible.omegaControl.1 x
  exact fun k => n (oneInput k h y u v)

end FrontierResearch.Equations
