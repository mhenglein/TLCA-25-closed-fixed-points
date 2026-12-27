# Separate.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Links

/- Does the unary guard D D x with D := λd t.d d t carry an injective
   payload while the result is root-active?  No assumptions of closure,
   normalization or class decidability.  No fixed-count claim here. -/
namespace Geometry.Guard
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
set_option autoImplicit false
variable {A : Type} {x y u v : T A}
local infixl:70 " ◇ " => T.app

def D : T A := lam (lam (var (some none) ◇ var (some none) ◇ var none))
def D' : T A := lam (D ◇ D ◇ var none)
def guard (x : T A) := D ◇ D ◇ x

theorem unfoldD : Head (D ◇ D : T A) D' := .root

theorem back (x : T A) : Head (D' ◇ x) (guard x) := .root

inductive Phase (x : T A) : T A → Prop where
  | start : Phase x (guard x)
  | half : Phase x (D' ◇ x)

theorem keep (e : Phase x u) (h : Head u v) : Phase x v := by
  cases e with
  | start => cases h.det (.left unfoldD); exact .half
  | half => cases h.det (back _); exact .start

theorem ready (e : Phase x u) (h : Path u v) : Phase x v := by
  induction h with
  | refl => exact e
  | step h _ ih => exact ih (keep e h)

theorem operand (e : Red (guard x) v) :
    ∃ a b, v = a ◇ b ∧ Red x b ∧ ∃ c, Red a (lam c) := by
  obtain ⟨t,p,q⟩ := factor e
  cases ready (Phase.start : Phase x _) p with
  | start =>
    cases q with
    | app f g =>
      obtain ⟨_,r,s⟩ := f.red.confluent (Path.red (.step unfoldD .refl))
      obtain ⟨_,pp,qq⟩ := factor s
      cases pp with
      | step hh => cases hh
      | refl =>
        cases qq with
        | lam => exact ⟨_,_,rfl,g,_,r⟩
  | half =>
    cases q with
    | app f g =>
      cases f with
      | lam => exact ⟨_,_,rfl,g,_,.refl⟩

def Active (x : T A) := ∀ v, Red x v → ∃ a b, v = a ◇ b ∧ ∃ c, Red a (lam c)
theorem hidden (x : T A) : Active (guard x) := by
  intro v e
  obtain ⟨a,b,rfl,_,h⟩ := operand e
  exact ⟨a,b,rfl,h⟩

theorem injective (e : Beta (guard x) (guard y)) : Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨a,b,rfl,f,_⟩ := operand l
  obtain ⟨u,v,g,h,_⟩ := operand r
  cases g
  exact churchRosser.mpr ⟨_,f,h⟩

end Geometry.Guard
/- Question. Does changing arbitrary tag payloads preserve even permanent application
   observations after using the call as a subterm under substitution?
   The term type, weak head steps and beta reductions below are from the project.
   No claim here about coverage, comparison graphs, or equality of beta classes. -/
namespace Geometry.Tags
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
set_option autoImplicit false
variable {A B : Type} {m n p q z v u w : T A} {Q : Closed}
local infixl:70 " ◇ " => T.app

def I : T A := lam (var none)
def erase4 (m : T A) := const (const (const (const m)))
def D : T A := lam (lam (erase4 (var none ◇ I)))
def code (Q : Closed) : T A := ren Empty.elim Q
def P (Q : Closed) (a : T A) :=
  lam (var none ◇ D ◇ ren some (code Q : T A) ◇ ren some a ◇ (var none ◇ var none))
def U (Q : Closed) (a b : T A) := P Q a ◇ P Q b
def K (Q : Closed) (a b : T A) := P Q b ◇ D ◇ code Q ◇ a

theorem codeSub (Q : Closed) (s : A → T B) :
    sub s (code Q) = code Q := by
  have eq : (fun x : Empty => s (Empty.elim x)) =
      (fun x : Empty => var (Empty.elim x : B)) := by funext x; cases x
  rw [code,subRen,eq,code,← subRen Q Empty.elim T.var,subId]

theorem codeRen (Q : Closed) (r : A → B) :
    ren r (code Q) = code Q := by
  rw [code,renRen,code]
  congr 1
  funext x; cases x

theorem USub (Q : Closed) (a b : T A) (s : A → T B) :
    sub s (U Q a b) = U Q (sub s a) (sub s b) := by
  have e (x : T A) : sub (up s) (ren some x) = ren some (sub s x) := by
    rw [subRen,renSub]; rfl
  simp only [U,P,sub,e,codeSub]
  rfl

theorem URen (Q : Closed) (a b : T A) (r : A → B) :
    ren r (U Q a b) = U Q (ren r a) (ren r b) := by
  have e (x : T A) : ren (Option.map r) (ren some x) = ren some (ren r x) := by
    rw [renRen,renRen]; rfl
  simp only [U,P,ren,e,codeRen]
  rfl

theorem Pstep (Q : Closed) (a b : T A) :
    Head (P Q a ◇ b) (b ◇ D ◇ code Q ◇ a ◇ (b ◇ b)) := by
  unfold P
  have h (c : T (Option A)) : Head (lam c ◇ b) (sub (plug b) c) := .root
  have d := h (var none ◇ D ◇ ren some (code Q : T A) ◇ ren some a ◇ (var none ◇ var none))
  simp only [sub,plug,cancel] at d
  exact d

theorem openU (Q : Closed) (a b : T A) : Head (U Q a b) (K Q a b ◇ U Q b b) :=
  Pstep Q a (P Q b)

theorem constSub (x : T A) (s : A → T B) :
    sub s (const x) = const (sub s x) := by
  rw [const,sub,subRen,const,renSub]; rfl

theorem drop (x y : T A) : Head (const x ◇ y) x := by
  have h : Head (lam (ren some x) ◇ y) (sub (plug y) (ren some x)) := .root
  rwa [cancel] at h

/- The two applications take equally many left-spine steps up to
   the next root contraction, then the displayed root contraction. -/
inductive Spike : T A → T A → T A → T A → Prop where
  | root {a b : T (Option A)} {x y : T A} :
      Spike (lam a ◇ x) (lam b ◇ y) (sub (plug x) a) (sub (plug y) b)
  | left {l r j k x y t u : T A} :
      Head l j → Head r k → Spike (j ◇ x) (k ◇ y) t u →
      Spike (l ◇ x) (r ◇ y) t u

theorem last4 (a b : T A) (l r : T A) : Spike (const a ◇ l) (const b ◇ r) a b := by
  have h : Spike (lam (ren some a) ◇ l) (lam (ren some b) ◇ r)
      (sub (plug l) (ren some a)) (sub (plug r) (ren some b)) := .root
  rwa [cancel,cancel] at h

theorem prepare (Q : Closed) (a b c d : T A) :
    Spike (K Q a b) (K Q c d) (code Q ◇ I) (code Q ◇ I) := by
  have h₀ (r : T A) : Head (D ◇ D ◇ r) (lam (erase4 (var none ◇ I)) ◇ r) :=
    .left .root
  have h₁ (r : T A) : Head (lam (erase4 (var none ◇ I)) ◇ r) (erase4 (r ◇ I)) := by
    have h : Head (lam (erase4 (var none ◇ I)) ◇ r)
        (sub (plug r) (erase4 (var none ◇ I))) := .root
    simp only [erase4,constSub,sub,plug] at h
    exact h
  refine .left (.left (Pstep Q b D)) (.left (Pstep Q d D)) ?_
  refine .left (.left (.left (.left (h₀ _)))) (.left (.left (.left (h₀ _)))) ?_
  refine .left (.left (.left (.left (h₁ _)))) (.left (.left (.left (h₁ _)))) ?_
  refine .left (.left (.left (drop _ _))) (.left (.left (drop _ _))) ?_
  refine .left (.left (drop _ _)) (.left (drop _ _)) ?_
  refine .left (drop _ _) (drop _ _) ?_
  exact last4 _ _ _ _
end Geometry.Tags

/- If the printed applications first carry a two-binder index and then
   deliver the literal tagged U, does a different self-application
   with a rigid final tag really avoid all U solutions in the guarded
   list? Numeric enumeration and construction of the normal closed
   parameterized template are not part of this test. -/
namespace Geometry.Scalar
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Stages FrontierResearch.Recurrence
open Geometry.Guard (guard)
open Geometry.Tags (P U)
set_option autoImplicit false
local infixl:70 " ◇ " => T.app
variable {c : Data} {b : Body} {Q x y z u v t p l : Closed} {i j : Nat}

def tag (i : Nat) := witness (i+1)
def solution (b : Body) (i : Nat) := Head.tagged b (tag i)
abbrev call (Q t : Closed) := U Q t t
abbrev raw (c : Data) (x : Closed) := Shorten.out (body c) x

theorem pairRed (h : Red (Payload.pair x y) z) :
    ∃ r s, z = Payload.pair r s ∧ Red x r ∧ Red y s := by
  obtain ⟨_,rfl,u⟩ := Shorten.binder h
  obtain ⟨_,_,rfl,k,j⟩ := Payload.aRed u
  obtain ⟨r,e,rfl⟩ := unrename x k
  obtain ⟨s,f,rfl⟩ := unrename y j
  exact ⟨r,s,rfl,e,f⟩

theorem pairInj (h : Payload.pair x u = Payload.pair y v) : u = v := by
  have a := congrArg (sub (plug ident)) (app.inj (lam.inj h)).2
  unfold w at a
  rwa [cancel, cancel] at a

def Delivered (c : Data) (x z : Closed) :=
  ∃ l p m, z = l ◇ Payload.pair p m ∧ Red (raw c x) m

def Output (c : Data) (b : Body) :=
  ∀ x, ∃ p m, sub (plug x) b = guard (Payload.pair p m) ∧ Red (raw c x) m

theorem output (s : Output c b) (h : Red (sub (plug x) b) z) :
    Delivered c x z := by
  obtain ⟨p,m,e,q⟩ := s x
  rw [e] at h
  obtain ⟨f,r,rfl,g,_⟩ := Guard.operand h
  obtain ⟨v,u,rfl,_,a⟩ := pairRed g
  exact ⟨f,v,u,rfl,q.trans a⟩

theorem deliveredSmall (d : Delivered c x z) (e : Delivered c y z) :
    ∃ m, Red (raw c x) m ∧ Red (raw c y) m ∧ nodes m < nodes z := by
  obtain ⟨f,p,m,rfl,r⟩ := d
  obtain ⟨g,q,n,h,u⟩ := e
  cases pairInj (app.inj h).2
  refine ⟨m,r,u,?_⟩
  simp only [nodes,Payload.pair,w,nodesRen]
  omega

theorem tagRigid (i : Nat) : Rigid (tag i) := rigidLam (rigidSpine _ _)
theorem pairNe : Payload.pair x y ≠ tag i := by
  intro h
  cases (app.inj (lam.inj h)).1

theorem pendingNot (d : Delivered c x z) (h : z = l ◇ tag i) : False := by
  obtain ⟨_,_,_,rfl,_⟩ := d
  exact pairNe (app.inj h).2

theorem solutionCases (s : Output c b) (h : Red (solution b i) z) :
    (∃ l, z = l ◇ tag i) ∨ Delivered c (solution b i) z := by
  let d := Head.loop b
  let a := sub Head.insert b
  let t := tag i
  have u : WeakHead.Head (solution b i) (lam (sub (up (plug d)) a) ◇ t) :=
    .left .root
  rcases Shorten.expose u h with p | n
  · exact .inl (Shorten.lastArg _ (tagRigid _) p)
  have v : WeakHead.Head (lam (sub (up (plug d)) a) ◇ t)
      (sub (plug (solution b i)) b) := by
    unfold solution Head.tagged
    rw [←Head.compose]
    exact .root
  rcases Shorten.expose v n with p | k
  · exact .inl (Shorten.lastArg _ (tagRigid _) p)
  · exact .inr (output s k)

def Neither (v : Closed) :=
  (∀ i, v ≠ tag i) ∧ (∀ p m, v ≠ Payload.pair p m)

theorem halfNe (h : Red (P Q t) v) : Neither v := by
  obtain ⟨_,rfl,k⟩ := Shorten.binder h
  obtain ⟨_,r,u⟩ := factor k
  cases r with
  | step g =>
    cases g with | left g => cases g with | left g =>
      cases g with | left g => cases g with | left g => cases g
  | refl =>
    cases u with | app u _ =>
      cases u with | app u _ =>
        cases u with | app u _ =>
          cases u with | app u _ =>
            cases u
            constructor
            · intro i e; cases (app.inj (lam.inj e)).1
            · intro p m e; cases (app.inj (app.inj (lam.inj e)).1).1

def Double (t : Closed) := ∃ a, Red t (lam (lam a))

theorem doubleNe (g : Double t) (h : Red t v) : Neither v := by
  obtain ⟨_,u⟩ := g
  obtain ⟨_,r,l⟩ := h.confluent u
  obtain ⟨_,rfl,s⟩ := Shorten.binder l
  obtain ⟨_,rfl,_⟩ := Shorten.binder s
  constructor
  · intro i e
    rw [e] at r
    cases Rigid.eq (tagRigid i) r
  · intro p m e
    rw [e] at r
    obtain ⟨_,_,eq,_⟩ := pairRed r
    cases eq

theorem consume {f : Closed} (pref : Path f (lam b)) (h : Red (f ◇ t) z) :
    (∃ u v, z = u ◇ v ∧ Red t v) ∨ Red (sub (plug t) b) z := by
  obtain ⟨_,p,s⟩ := factor h
  obtain ⟨_,r⟩ := count p
  rcases cut pref r with ⟨_,rfl,_,_⟩ | ⟨_,_,g⟩
  · cases s with | app _ a => exact .inl ⟨_,_,rfl,a⟩
  · right
    suffices ∀ {i a b}, Trace i a b → Red (A := Empty) a b from (this g).trans s.red
    intro i a b d
    induction d with
    | refl => exact .refl
    | step e _ ih => exact .step e.par ih


theorem stepPath {A : Type} {a b d e : T A} (h : Tags.Spike a b d e) :
    Path a d := by
  induction h with
  | root => exact .step .root .refl
  | left g _ _ ih => exact .step (.left g) ih

def Decode (Q : Closed) (b : Body) :=
  Path (Tags.code Q ◇ Tags.I) (lam b)

theorem preK (s : Decode Q b) (t : Closed) : Path (Tags.K Q t t) (lam b) :=
  (stepPath (Tags.prepare Q t t t t)).trans s

theorem callRed (s : Decode Q b) (t : Closed) :
    Red (call Q t) (sub (plug (call Q t)) b) :=
  Path.red (.step (Tags.openU Q t t) ((left (preK s t) _).trans (.step .root .refl)))

theorem noLambda (d : Output c b) (s : Decode Q b) (h : Red (call Q t) v) :
    Neither v := by
  obtain ⟨_,r,l⟩ := h.confluent (callRed s t)
  obtain ⟨_,_,_,rfl,_⟩ := output d l
  have n : ∀ a, v ≠ lam a := by
    intro a e
    rw [e] at r
    obtain ⟨_,eq,_⟩ := Shorten.binder r
    cases eq
  exact ⟨fun _ => n _,fun _ _ => n _⟩

def Miss (z : Closed) := ∃ l v, z = l ◇ v ∧ Neither v

theorem callCases (d : Output c b) (s : Decode Q b) (h : Red (call Q t) z) :
    Miss z ∨ Delivered c (call Q t) z := by
  rcases Shorten.expose (Tags.openU Q t t) h with p | k
  · cases p with | app _ a => exact .inl ⟨_,_,rfl,halfNe a⟩
  rcases consume (preK s t) k with ⟨_,_,rfl,g⟩ | a
  · exact .inl ⟨_,_,rfl,noLambda d s g⟩
  · exact .inr (output d a)

structure Setup (c : Data) (b : Body) (Q : Closed) : Prop where
  shape : Output c b
  decode : Decode Q b
  indices : ∀ k, Double (index c k) ∧ Double (c.d ◇ index c k)
  print : ∃ f, Path c.e (lam f) ∧
    ∀ x, ∃ t, sub (plug x) f = (ident ◇ P Q t ◇ P Q t)

variable (s : Setup c b Q)

theorem printCases (d : Setup c b Q) (g : Double x) (h : Red (c.e ◇ x) z) :
    Miss z ∨ ∃ t, Delivered c (call Q t) z := by
  obtain ⟨f,r,p⟩ := d.print
  rcases consume r h with ⟨_,_,rfl,e⟩ | k
  · exact .inl ⟨_,_,rfl,doubleNe g e⟩
  obtain ⟨t,e⟩ := p x
  rw [e] at k
  have first : WeakHead.Head (ident ◇ P Q t ◇ P Q t) (call Q t) := .left .root
  rcases Shorten.expose first k with a | l
  · cases a with | app _ u => exact .inl ⟨_,_,rfl,halfNe u⟩
  rcases callCases d.shape d.decode l with m | y
  · exact .inl m
  · exact .inr ⟨t,y⟩

inductive Rival (c : Data) (b : Body) (Q : Closed) (i : Nat) : Closed → Prop where
  | other {j : Nat} : i ≠ j → Rival c b Q i (solution b j)
  | literal (t : Closed) : Rival c b Q i (call Q t)
  | first (k : Nat) : Rival c b Q i (entry c k)
  | second (k : Nat) : Rival c b Q i (twice c k)

include s in
theorem rivalCases (a : Rival c b Q i x) (h : Red x z) :
    Miss z ∨ (∃ j l, i ≠ j ∧ z = l ◇ tag j) ∨ ∃ u, Rival c b Q i u ∧ Delivered c u z := by
  cases a with
  | other e =>
    rcases solutionCases s.shape h with ⟨l,rfl⟩ | d
    · exact .inr (.inl ⟨_,_,e,rfl⟩)
    · exact .inr (.inr ⟨_,.other e,d⟩)
  | literal t =>
    rcases callCases s.shape s.decode h with m | d
    · exact .inl m
    · exact .inr (.inr ⟨_,.literal t,d⟩)
  | first k =>
    rcases printCases s (s.indices k).1 h with m | ⟨t,d⟩
    · exact .inl m
    · exact .inr (.inr ⟨_,.literal t,d⟩)
  | second k =>
    rcases printCases s (s.indices k).2 h with m | ⟨t,d⟩
    · exact .inl m
    · exact .inr (.inr ⟨_,.literal t,d⟩)

theorem noTag (d : Delivered c x z) (m : Miss z) : False := by
  obtain ⟨_,_,_,rfl,_⟩ := d
  obtain ⟨_,_,eq,_,n⟩ := m
  exact n _ _ (app.inj eq).2.symm

include s in
theorem noSelf (a : Rival c b Q i x) (h : Red x z) (eq : z = l ◇ tag i) : False := by
  rcases rivalCases s a h with ⟨_,_,e,m,_⟩ | ⟨j,_,ne,e⟩ | ⟨_,_,d⟩
  · exact m _ (app.inj (e.symm.trans eq)).2
  · have g := witnessDistinct (i+1) (j+1) (by
      have q : tag i = tag j := (app.inj (eq.symm.trans e)).2
      change Beta (tag i) (tag j)
      rw [q]
      exact .refl)
    exact ne (by omega)
  · exact pendingNot d eq

include s in
theorem firstCut (a : Rival c b Q i x) (h : Red x z) (l : Red (solution b i) z) :
    ∃ u m, Rival c b Q i u ∧ Red (raw c (solution b i)) m ∧ Red (raw c u) m ∧
      nodes m < nodes z := by
  rcases solutionCases s.shape l with ⟨_,e⟩ | d
  · exact False.elim (noSelf s a h e)
  rcases rivalCases s a h with m | ⟨_,_,_,e⟩ | ⟨u,r,k⟩
  · exact False.elim (noTag d m)
  · exact False.elim (pendingNot d e)
  obtain ⟨_,p,q,g⟩ := deliveredSmall d k
  exact ⟨u,_,r,p,q,g⟩


include s in
theorem disjoint (a : Rival c b Q i x) : x ≠ solution b i := by
  intro e
  exact noSelf s a .refl (show x = _ ◇ tag i from e)

include s in
theorem separate {x z : Closed} (a : Rival c b Q i x) (h : Red x z) (l : Red (solution b i) z) : False := by
  classical
  obtain ⟨u,m,r,p,q,g⟩ := firstCut s a h l
  let val (t : Closed) : Int := if t = solution b i then 1 else 0
  have zero {t} (w : Rival c b Q i t) : val t = 0 := if_neg (disjoint s w)
  have ok : ∀ {M N P : Closed}, (M = solution b i ∨ Rival c b Q i M) →
      (N = solution b i ∨ Rival c b Q i N) → Red M P → Red N P →
      nodes P < nodes z → val M = val N := by
    intro M N P l₁ l₂ t v lt
    rcases l₁ with rfl | d <;> rcases l₂ with rfl | e
    · rfl
    · exact False.elim (separate e v t)
    · exact False.elim (separate d t v)
    · exact (zero d).trans (zero e).symm
  let w : Links.Weights c := {
    limit := nodes z
    ok := fun t => t = solution b i ∨ Rival c b Q i t
    val := val
    first := fun k => .inr (.first k)
    second := fun k => .inr (.second k)
    pair := fun k => (zero (.second k)).trans (zero (.first k)).symm
    agree := ok
  }
  have eq : val (solution b i) = val u :=
    Links.read (f := w) (.inl rfl) (.inr r) p q (Nat.le_of_lt g)
  rw [zero r] at eq
  simp [val] at eq
termination_by nodes z

include s in
theorem avoided (i : Nat) (t : Closed) :
    ¬ Beta (solution b i) (call Q t) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact separate s (.literal t) r l

include s in
theorem infinite : Infinite (lam b) := by
  refine ⟨solution b,fun i => Head.taggedFixed b _,?_⟩
  intro i j e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  by_cases d : i = j
  · exact d
  · exact False.elim (separate s (.other d) r l)

#print axioms firstCut
#print axioms separate
#print axioms avoided
#print axioms infinite
end Geometry.Scalar

```
