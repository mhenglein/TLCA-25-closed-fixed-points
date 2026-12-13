import FrontierResearch.DuplicationGroups.Mixed
import FrontierResearch.DuplicationGroups.Transfer

/-! The actual C022 function, an ordinary escape and the image's actual
    padded solutions. The classifier rows and the generic exposure property
    are separate hypotheses. -/
namespace FrontierResearch.DuplicationGroups.Exclusion
open T Bohm BohmSeed Factor Stages Recurrence Views
open FrontierResearch.Canonical (box outer inner escape dual escapeFixed dualOut expose)
open Jump (Many Rule)
open Mixed (Rows Lists)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {p q u : T A} {i k : Nat} {c : Stages.Data}
variable {X Y Z P Q : Closed} {good : Closed → Prop} {r : Rule}

theorem advance (h : WeakHead.Path p q) (w : Trace i p u) :
    (∃ v, WeakHead.Head u v) ∨ ∃ j, j ≤ i ∧ Trace j q u := by
  induction h generalizing i with
  | refl => exact .inr ⟨_,Nat.le_refl _,w⟩
  | step e _ ih =>
    cases w with
    | refl => exact .inl ⟨_,e⟩
    | step a k =>
      cases e.det a
      rcases ih k with l | ⟨_,d,t⟩
      · exact .inl l
      exact .inr ⟨_,Nat.le.step d,t⟩

theorem continues {i : Nat} (s : Option Empty → T A) (M : Closed) (R : Body)
    (h : Trace i (sub s (stage c k M R)) u) : ∃ v, WeakHead.Head u v := by
  have p := FrontierResearch.Canonical.pathSub (left (reachRow c k M) R) s
  rcases advance p h with l | ⟨j,d,w⟩
  · exact l
  have t := FrontierResearch.Canonical.headSub (fire (fill c k M R)) s
  cases w with
  | refl => exact ⟨_,t⟩
  | step a b =>
    cases t.det a
    exact continues s _ _ b
termination_by i
decreasing_by omega

theorem pending (h : WeakHead.Head p q) (d : WeakHead.Below p u) :
    (∀ b, u ≠ lam b) ∧ (∀ x, ¬ BohmView.Head x u) := by
  induction h generalizing u with
  | root =>
    cases d with
    | app l _ =>
      cases l
      constructor
      · intro b e; cases e
      · intro x v; cases v with | app f => cases f
  | left _ ih =>
    cases d with
    | app l _ =>
      constructor
      · intro b e; cases e
      · intro x v; cases v with | app f => exact (ih l).2 _ f

theorem hidden (c : Stages.Data) (k : Nat) (M : Closed) (R : Body) :
    Dark (stage c k M R) := by
  intro A s z h
  obtain ⟨_,p,d⟩ := WeakHead.factor h
  obtain ⟨_,t⟩ := count p
  obtain ⟨_,w⟩ := continues s _ _ t
  exact pending w d

theorem fixedAgree (x : Fixed (outer c) X) (y : Fixed (outer c) Y) : Agree X Y := by
  apply Agree.trans (.beta (x.symm.trans (expose c X).par.sound))
  apply Agree.trans _ (.beta ((expose c Y).par.sound.symm.trans y))
  simp only [inner,outBody]
  apply Agree.pair
  exact .lam (.app (.var _) (renamed (.lam (.hide (hidden _ _ _ _) (hidden _ _ _ _))) some))

theorem observe {F : Closed} (iso : Transfer.Maps (outer c) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (x : Fixed F X) (y : Fixed F Y) : Agree X Y :=
  .trans (.beta (iso.right X x).symm)
    ((Views.apply (.beta (.refl (m := Q))) (fixedAgree (iso.down X x) (iso.down Y y))).trans
      (.beta (iso.right Y y)))

theorem painted (h : Agree X Y) : Agree (Width.paint X) (Width.paint Y) := by
  have w := Views.subst h (fun x => var (some x))
  rw [←renAsSub,←renAsSub] at w
  have v := Views.bind (Views.apply (.beta (.refl (m := var none))) w)
  have e := Views.subst v (fun x => var (some x))
  rw [←renAsSub,←renAsSub] at e
  exact Views.bind e

open FiniteIterates AllPoints Generator
def rule (F Y : Closed) (i : Nat) (h : Agree (candidate F i) Y) : Rule where
  half := BohmSeed.half (compile (pad F U)) i
  value := Width.paint Y
  nf := halfNormal _ _
  eq := .trans (.beta (Width.original F i).symm) (painted h)

theorem changed {F : Closed} (h : Agree (candidate F i) Y)
    (d : FixedDescent.Bridge.Change (pad F U) i Y p q) : ∃ j, Jump.One (rule F Y i h) p q j := by
  induction d with
  | @site A =>
    have v : Jump.Fits (rule F Y i h) (BohmSeed.half (compile (pad F U)) i : T A) := by
      have e := (T.app.inj (seedRen (compile (pad F U)) i (Empty.elim : Empty → A))).1
      exact .beta (by rw [←e]; exact .refl)
    exact ⟨_,.jump v v⟩
  | sym => exact ⟨_,.var _⟩
  | ap _ _ l a =>
    obtain ⟨_,w⟩ := l
    obtain ⟨_,u⟩ := a
    exact ⟨_,.app w u⟩
  | abs _ g =>
    obtain ⟨_,w⟩ := g
    exact ⟨_,.lam w⟩

/-- The witness is the reduct of the observed point itself. The edit
    need not give an equation or a reduction on the original fixed class. -/
theorem comparison {F : Closed} (h : Agree (candidate F i) Y) (y : Fixed F Y)
    (a : Beta X (P ·ₗ candidate F i)) (b : Beta (P ·ₗ Y) Z) :
    ∃ D, Red Z D ∧ Many (rule F Y i h) X D := by
  obtain ⟨_,l,u⟩ := churchRosser.mp a
  have k := FixedDescent.Live.advance (FixedDescent.Live.padded F P i) u
  obtain ⟨_,change,e⟩ := FixedDescent.Live.simple k y
  obtain ⟨_,g,t⟩ := churchRosser.mp (e.trans b)
  obtain ⟨_,v⟩ := changed h change
  exact ⟨_,t,Jump.trans (Jump.beta _ l) (.step v (Jump.beta _ g))⟩

/-- Unmodified escape on the left and an edited comparison on the right. -/
theorem boxes (l : Red (box X) Z) (s : Many r (box Y) Z) :
    ∃ D, Red X D ∧ Many r Y D ∧ nodes D < nodes Z := by
  obtain ⟨_,k,rfl⟩ := Shorten.readBox (X := X) l
  obtain ⟨_,e,q⟩ := Mixed.binder s
  cases T.lam.inj e
  obtain ⟨_,e,b⟩ := Mixed.variableHead q
  cases (T.app.inj e).2
  have h := Mixed.applySub b (plug ident)
  unfold w at h
  rw [cancel,cancel] at h
  exact ⟨_,k,h,by simp only [nodes,nodesRen]; omega⟩

def Exposes (r : Rule) (c : Stages.Data) (good : Closed → Prop) :=
  ∀ {M : Closed} {b : Body}, good M → Many r M (lam b) →
    ∃ N, good N ∧ Many r (box (inner c N)) (lam b)

theorem smaller (rows : Rows r c) (list : Lists c good) (openCall : Exposes r c good)
    (g : good X) (l : Red (escape c k) Z) (s : Many r X Z) :
    ∃ N D, good N ∧ Red (escape c k) D ∧ Many r N D ∧ nodes D < nodes Z := by
  obtain ⟨_,rfl,_⟩ := Shorten.binder l
  obtain ⟨_,v,u⟩ := openCall g s
  obtain ⟨_,j,p,lt⟩ := boxes l u
  rcases Shorten.casesState j with ⟨_,e⟩ | d
  · obtain ⟨_,f,_⟩ := Mixed.binder p
    cases e.symm.trans f
  · rw [dualOut] at d
    obtain ⟨_,_,a,b,h,t⟩ := Mixed.shorten rows list v d p
    exact ⟨_,_,a,b,h,Nat.lt_trans t lt⟩

theorem disjoint (rows : Rows r c) (list : Lists c good) (openCall : Exposes r c good)
    {X Z : Closed} (g : good X) (l : Red (escape c k) Z) (s : Many r X Z) : False := by
  obtain ⟨_,_,a,b,h,t⟩ := smaller rows list openCall g l s
  exact disjoint rows list openCall a b h
termination_by nodes Z

def redirected {F : Closed} (iso : Transfer.Maps (outer c) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i k : Nat) : Rule :=
  rule F (Q ·ₗ escape c k) i (observe iso (fixedCandidate F i) (iso.up _ (escapeFixed c k)))

theorem outside {F : Closed} (iso : Transfer.Maps (outer c) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (i k : Nat) (rows : Rows (redirected iso i k) c)
    (list : Lists c good) (openCall : Exposes (redirected iso i k) c good)
    (g : good X) : ¬ Beta (P ·ₗ candidate F i) X := by
  intro e
  have d := escapeFixed c k
  obtain ⟨_,l,s⟩ := comparison (observe iso (fixedCandidate F i) (iso.up _ d))
    (iso.up _ d) e.symm (iso.left _ d)
  exact disjoint rows list openCall g l s

end FrontierResearch.DuplicationGroups.Exclusion
