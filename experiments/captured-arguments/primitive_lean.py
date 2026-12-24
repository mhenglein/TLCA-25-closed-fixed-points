"""Test the open two-group cut, arbitrary pending payloads and cone minima."""
print(r"""import FrontierResearch.Order
import FrontierResearch.FiniteSections.Live
import FrontierResearch.JoinCost.Expose
open FrontierResearch FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.BohmView FrontierResearch.BohmSeed FrontierResearch.Bohm
open FrontierResearch.Recurrence FrontierResearch.Tail
open FrontierResearch.Injective (it itCongr itSub itAdd)
open FrontierResearch.FiniteSections.Live (weakenIt splitIt)
set_option autoImplicit false
namespace Square
local infixl:70 " ·ₗ " => T.app
variable {A B C D : Type} {F H X : Closed} {m : T (A ⊕ B)}
    {l : A → Nat} {r : B → Nat} {p : Nat}

def fill2 (m : T (A ⊕ B)) (a : A → T C) (b : B → T C) :=
  sub (Sum.elim a b) m

theorem change {a c : A → T C} {b d : B → T C}
    (e : ∀ i, Beta (a i) (c i)) (h : ∀ i, Beta (b i) (d i)) :
    Beta (fill2 m a b) (fill2 m c d) := by
  apply betaSub
  rintro (x|y)
  · exact e x
  · exact h y

theorem under (s : C → T D) (a : A → T C) (b : B → T C) :
    sub s (fill2 m a b) = fill2 m (fun x => sub s (a x)) (fun y => sub s (b y)) := by
  rw [fill2,subSub,fill2]
  congr 1
  funext z
  cases z <;> rfl

theorem masks {z : C} {f g : A → T C} (m : T A) (p : ∀ i, Mask z (f i) (g i)) :
    Mask z (sub f m) (sub g m) := by
  induction m generalizing C with
  | var x => exact p x
  | lam _ ih =>
    rw [sub,sub]
    apply Mask.lam
    apply ih
    rintro (_|x)
    · exact .var
    · exact (p x).rename some
  | app _ _ ih jh => exact .app (ih p) (jh p)

theorem mapp {x : C} {v w : T C} (h : Mask x v w) (G : T C) (k : Nat) :
    Mask x (it G k v) (it G k w) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact .app (Mask.id _ _) ih

-- A single fresh head can hide separately chosen fillings at different sites.
abbrev Z := Option Bool

def gate (x : Bool) (t : T Unit) : T Z :=
  var (some x) ·ₗ ren (fun _ => none) t

def branch (F : Closed) (k : Nat) (x : Bool) (a : A → T Unit) (i : A) :=
  it (closedIn F) k (gate x (a i))

def pow (F : Closed) (e : A → Nat) (x : Closed) (i : A) := it F (e i) x

def liveL (F X : Closed) (l : A → Nat) (m : T (A ⊕ B)) :=
  ∀ k (W : Closed), ¬Beta (fill2 m (fun i => closedIn (pow F l X i))
    (fun j => it (closedIn F) k (var j))) (closedIn W)

def liveR (F X : Closed) (r : B → Nat) (m : T (A ⊕ B)) :=
  ∀ k (W : Closed), ¬Beta (fill2 m (fun i => it (closedIn F) k (var i))
    (fun j => closedIn (pow F r X j))) (closedIn W)

theorem lostL (dead : ¬ liveL F X l m) :
    ∃ n, ∃ W : Closed, ∀ k ≥ n, ∀ u : B → T Z,
      Beta (fill2 m (fun i => closedIn (pow F l X i))
        (fun j => it (closedIn F) k (u j))) (closedIn W) := by
  unfold liveL at dead
  obtain ⟨n,d⟩ := Classical.not_forall.mp dead
  obtain ⟨W,h⟩ := Classical.not_forall.mp d
  refine ⟨n,W,?_⟩
  intro k v u
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le v
  have b := Slots.instantiate (Classical.byContradiction h)
    (fun j => it (closedIn F) q (u j))
  simp only [under,closedSub,itSub,sub] at b
  rw [Nat.add_comm]
  simp only [splitIt _ q n]
  exact b

theorem lostR (dead : ¬ liveR F X r m) :
    ∃ n, ∃ W : Closed, ∀ k ≥ n, ∀ u : A → T Z,
      Beta (fill2 m (fun i => it (closedIn F) k (u i))
        (fun j => closedIn (pow F r X j))) (closedIn W) := by
  unfold liveR at dead
  obtain ⟨n,d⟩ := Classical.not_forall.mp dead
  obtain ⟨W,h⟩ := Classical.not_forall.mp d
  refine ⟨n,W,?_⟩
  intro k v u
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le v
  have b := Slots.instantiate (Classical.byContradiction h)
    (fun i => it (closedIn F) q (u i))
  simp only [under,closedSub,itSub,sub] at b
  rw [Nat.add_comm]
  simp only [splitIt _ q n]
  exact b

theorem reach {b : Closed} {k : Nat} (w : Beta (it F k b) X) (l : A → Nat) (i : A) :
    Beta (it (closedIn F : T Z) k (closedIn (pow F l b i)))
      (closedIn (pow F l X i)) := by
  rw [weakenIt,pow,pow,← itAdd,Nat.add_comm,itAdd]
  exact weaken (itCongr .refl _ w) Empty.elim


-- The third name can appear in both payloads. Closed witnesses for the
-- two different masks force independence of *all* names at the joint reduct.
theorem openPerp {n v w : T Z} {U V : Closed}
    (left : Mask (some false) n v) (right : Mask (some true) n w)
    (a : Beta v (closedIn U)) (b : Beta w (closedIn V))
    (s : Z → T Unit) : ∃ T₀ : Closed, Beta (sub s n) (closedIn T₀) := by
  obtain ⟨_,r,_,u⟩ := pullClosed left a
  obtain ⟨_,d,_,w⟩ := pullClosed right b
  obtain ⟨J,v,z⟩ := r.confluent d
  obtain ⟨P,h⟩ := pushClosed u v
  obtain ⟨Q,k⟩ := pushClosed w z
  let t : Z → Closed := fun _ => I
  have eq := fillUnique (s := s) (t := fun i => closedIn (t i)) P Q h k (by decide)
    (fun x => nomatch x) (fun x => nomatch x) (fun x => nomatch x)
  refine ⟨sub t J,(Probes.subRed s (r.trans v)).sound.trans ?_⟩
  rw [eq]
  change Beta _ (ren Empty.elim (sub t J))
  rw [renSub]
  exact .refl

def choose : Z → T Unit
  | none => var ()
  | some _ => I

theorem read (F : Closed) (k : Nat) (x : Bool) (a : A → T Unit) (i : A) :
    Beta (sub choose (branch F k x a i)) (it (closedIn F) k (a i)) := by
  rw [branch,itSub,closedSub,gate,sub,subRen]
  have d : (fun _ : Unit => choose none) = @var Unit := by funext x; cases x; rfl
  rw [d,subId]
  induction k with
  | zero => exact Beta.root
  | succ _ ih => exact .app .refl ih

def available (F : Closed) (m : T (A ⊕ B)) : Prop :=
  ∀ k, ∃ (a : A → T Unit) (b : B → T Unit), ∀ W : Closed,
    ¬ Beta (fill2 m (fun i => it (closedIn F) k (a i))
      (fun j => it (closedIn F) k (b j))) (closedIn W)

theorem either (deepX : deep F X) (h : available F m) (l : A → Nat) (r : B → Nat) :
    liveL F X l m ∨ liveR F X r m := by
  apply Classical.or_iff_not_imp_left.mpr
  intro d
  apply Classical.byContradiction
  intro e
  obtain ⟨i,U,L⟩ := lostL d
  obtain ⟨j,V,R⟩ := lostR e
  let k := max i j
  obtain ⟨t,g⟩ := deepX k
  obtain ⟨a,b,no⟩ := h k
  let n := fill2 m (branch F k false a) (branch F k true b)
  let corner (z : Nat) := it (closedIn F : T Z) k (closedIn (it F z t))
  have left : Mask (some false) n (fill2 m (fun u => corner (l u)) (branch F k true b)) := by
    apply masks
    rintro (x|y)
    · exact mapp (Mask.hide (.app .var)) _ k
    · exact Mask.id _ _
  have right : Mask (some true) n (fill2 m (branch F k false a) (fun u => corner (r u))) := by
    apply masks
    rintro (x|y)
    · exact Mask.id _ _
    · exact mapp (Mask.hide (.app .var)) _ k
  have u := L k (Nat.le_max_left ..) (fun y => gate true (b y))
  have v := R k (Nat.le_max_right ..) (fun x => gate false (a x))
  have q : Beta (fill2 m (fun i => corner (l i)) (branch F k true b)) (closedIn U) :=
    (change (reach g l) (fun _ => .refl)).trans u
  have w : Beta (fill2 m (branch F k false a) (fun j => corner (r j))) (closedIn V) :=
    (change (fun _ => .refl) (reach g r)).trans v
  obtain ⟨t₀,z⟩ := openPerp left right q w choose
  unfold n at z
  rw [under] at z
  exact no t₀ ((change (read F k false a) (read F k true b)).symm.trans z)

def persistent (F H : Closed) :=
  ∀ j (W : Closed), ¬Beta (closedIn H ·ₗ it (closedIn F) j (var ())) (closedIn W)

theorem variesEnough (h : FiniteIterates.varies F H) : persistent F H := by
  intro j W e
  obtain ⟨x,y,d⟩ := h j
  have w (t : Closed) : Beta (H ·ₗ it F j t) W := by
    have u := Slots.instantiate e (fun _ => t)
    simp only [sub,itSub,closedSub,closedSelf] at u
    exact u
  exact d ((w x).trans (w y).symm)

theorem keepOpen (f v : T Unit) (eq : Beta (f ·ₗ v) v) (k : Nat) :
    Beta (it f k v) v := by
  induction k with
  | zero => exact .refl
  | succ _ ih => exact (Beta.app .refl ih).trans eq

-- W is *allowed to vary with x* even across the same group.
def reading (F H : Closed) (p : Nat) (l : A → Nat) (m : T (A ⊕ B)) :=
  ∀ x : T Unit, ∃ w : B → T Unit, (∀ j, Beta (closedIn F ·ₗ w j) (w j)) ∧
    Beta (fill2 m (fun i => it (closedIn F) (l i) x) w) (closedIn H ·ₗ it (closedIn F) p x)

theorem richness (h : persistent F H) (u : reading F H p l m) : available F m := by
  intro k
  obtain ⟨w,g,e⟩ := u (it (closedIn F) k (var ()))
  refine ⟨fun i => it (closedIn F) (l i) (var ()),w,?_⟩
  intro W d
  have t (i : A) : it (closedIn F) k (it (closedIn F) (l i) (var ())) =
      it (closedIn F) (l i) (it (closedIn F) k (var ())) := by
    rw [← splitIt,Nat.add_comm,splitIt]
  simp only [t] at d
  apply h (k+p) W
  rw [splitIt]
  exact e.symm.trans ((change (fun _ => .refl) (fun j => keepOpen _ _ (g j) k)).symm.trans d)

theorem forDeep (h : persistent F H) (u : reading F H p l m) (d : deep F X) (r : B → Nat) :
    liveL F X l m ∨ liveR F X r m :=
  either d (richness h u) l r

theorem forPeriodic (h : persistent F H) (u : reading F H p l m)
    (d : Injective.Periodic F X) (r : B → Nat) :
    ∃ Y, Beta (it F p Y) X ∧ (liveL F Y l m ∨ liveR F Y r m) := by
  obtain ⟨Y,e,a⟩ := periodDeep d p
  exact ⟨Y,e,forDeep h u a r⟩
end Square

namespace Marker
open Relevant Directed.Budget FastestPoint.Development
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {F Q : Closed} {m : T A}

def half (Q : Closed) : T A :=
  lam (lam (lam (var none ·ₗ closedIn Q ·ₗ I ·ₗ
    (var none ·ₗ var (some (some none)) ·ₗ var (some (some none)) ·ₗ
      var (some none) ·ₗ var none))))

def raw (Q : Closed) (t : T A) := I ·ₗ half Q ·ₗ half Q ·ₗ t ·ₗ I

def row (Q : Closed) (t : T A) := half Q ·ₗ half Q ·ₗ t ·ₗ I

theorem unfoldRow (q : Red (Q ·ₗ I) F) (t : T A) :
    Red (row Q t) (closedIn F ·ₗ raw Q t) := by
  apply Red.trans (Red.app (Red.app Generator.fire .refl) .refl)
  apply Red.trans (Red.app Generator.fire .refl)
  apply Red.trans Generator.fire
  have e : Red (closedIn Q ·ₗ (I : T A)) (closedIn F) :=
    Red.map (f:=ren Empty.elim) (fun p => p.rename _) q
  simp only [sub,closedSub,plug,up,BohmSeed.shift,cancel]
  exact .app ((Red.app Generator.fire .refl).trans e) .refl

theorem openRestart (q : Red (Q ·ₗ I) F) (t : T A) :
    Red (raw Q t) (closedIn F ·ₗ raw Q t) :=
  (Red.app (Red.app (Red.app Generator.fire .refl) .refl) .refl).trans (unfoldRow q t)

theorem halfNormal (o : normal Q = true) : normal (half Q : T A) = true := by
  simp only [half,normal,closedIn,BohmSeed.normalRen,o]
  rfl

theorem restart (o : normal Q = true) (q : Red (Q ·ₗ I) F) (t : T A) :
    Red (dev (raw Q t)) (closedIn F ·ₗ raw Q (dev t)) := by
  have h := normalRigid (m := (half Q : T A)) (halfNormal o) (all _)
  change Red (sub (plug (dev (half Q))) (var none) ·ₗ dev (half Q) ·ₗ dev t ·ₗ I) _
  rw [h]
  exact unfoldRow q _

theorem absent (u : T A) (r : A → B) (y : B) (e : ∀ x, y ≠ r x) :
    ¬Uses y (ren r u) := by
  induction u generalizing B with
  | var x => exact e x
  | app _ _ l k => exact fun d => Or.elim d (l r y e) (k r y e)
  | lam _ ih =>
    apply ih (Option.map r) (some y)
    rintro (_|x)
    · simp
    · exact fun h => e x (Option.some.inj h)

theorem hasName (h : ∀ W : Closed, ¬Beta m (closedIn W)) : ∃ x, Uses x m := by
  apply Classical.byContradiction
  intro d
  apply h (sub (fun _ => I) m)
  rw [closedIn,renSub]
  have e := Order.subAgree (s:=var) (t:=fun _ => ren Empty.elim (I : Closed))
    (m:=m) (fun x w => False.elim (d ⟨x,w⟩))
  rw [subId] at e
  exact e ▸ Beta.refl

theorem reductions (x : T A) {f g : A → T B} (p : ∀ i, Red (f i) (g i)) :
    Red (sub f x) (sub g x) := by
  induction x generalizing B with
  | var => exact p _
  | app _ _ a b => exact .app (a p) (b p)
  | lam _ ih =>
    apply Red.lam
    apply ih
    rintro (_|i)
    · exact .refl
    · exact Red.map (f:=ren some) (fun h => h.rename _) (p i)

def kept (F : Closed) (m : T A) :=
  ∀ i (W : Closed), ¬Beta (sub (fun x => it (closedIn F) i (var x)) m) (closedIn W)

def next (F : Closed) (m : T A) := sub (fun i => closedIn F ·ₗ var i) (dev m)

theorem remains (k : kept F m) : kept F (next F m) := by
  intro i W b
  apply k (i+1) W
  unfold next at b
  simp only [subSub,sub,closedSub] at b
  exact (Probes.subRed _ (Red.step (all m) Red.refl)).sound.trans b

def insert (Q : Closed) (v : A → T Unit) (i : A) := raw Q (var () ·ₗ v i)

theorem progress (o : normal Q = true) (q : Red (Q ·ₗ I) F) (m : T A) (v : A → T Unit) :
    Red (dev (sub (insert Q v) m)) (sub (insert Q (fun i => dev (v i))) (next F m)) := by
  rw [JoinCost.Expose.commute (s:=insert Q v) (fun _ => rfl),next,subSub]
  apply reductions
  intro i
  rw [sub,closedSub,sub]
  exact restart o q (var () ·ₗ v i)

theorem noErasure (o : normal Q = true) (q : Red (Q ·ₗ I) F)
    (k : kept F m) (v : A → T Unit) (n : Nat) (W : Closed) :
    ¬Rounds n (sub (insert Q v) m) (closedIn W) := by
  intro t
  induction n generalizing m W v with
  | zero =>
    have e : sub (insert Q v) m = closedIn W := by
      generalize h : sub (insert Q v) m = x at t
      cases t
      rfl
    obtain ⟨i,u⟩ := hasName (m:=m) (by
      intro U b
      have w := k 0 U
      change ¬Beta (sub var m) _ at w
      rw [subId] at w
      exact w b)
    have w : Uses () (insert Q v i) := .inl (.inr (.inl rfl))
    have h := u.subst (s:=insert Q v) w
    rw [e] at h
    exact absent W Empty.elim () (fun x => nomatch x) h
  | succ n ih =>
    cases t with
    | more a b =>
      obtain ⟨_,c,d⟩ := rectangle b (.step (finish a) (progress o q m v))
      obtain ⟨Y,_,rfl⟩ := unrename W d
      exact ih (remains k) _ Y c

theorem named (o : normal Q = true) (q : Red (Q ·ₗ I) F)
    (k : kept F m) (v : A → T Unit) (W : Closed) :
    ¬Beta (sub (insert Q v) m) (closedIn W) := by
  intro b
  obtain ⟨_,r,s⟩ := churchRosser.mp b
  obtain ⟨V,_,rfl⟩ := unrename W s
  obtain ⟨n,d⟩ := count r
  exact noErasure o q k v n V d

open Square

theorem onOneSide {v : T (A ⊕ B)} {H X : Closed} {p : Nat} {l : A → Nat}
    (o : normal Q = true) (q : Red (Q ·ₗ I) F)
    (h : persistent F H) (u : reading F H p l v) (d : deep F X) (r : B → Nat) :
    (∀ b : B → T Unit, ∀ W : Closed,
       ¬Beta (fill2 v (fun i => closedIn (pow F l X i)) (insert Q b)) (closedIn W)) ∨
    (∀ a : A → T Unit, ∀ W : Closed,
       ¬Beta (fill2 v (insert Q a) (fun j => closedIn (pow F r X j))) (closedIn W)) := by
  rcases forDeep h u d r with f | f
  · left
    have k : kept F (fill2 v (fun i => closedIn (pow F l X i)) (@var B)) := by
      intro i W
      simp only [under,closedSub,sub]
      exact f i W
    intro b W
    have z := named o q k b W
    simp only [under,closedSub,sub] at z
    exact z
  · right
    have k : kept F (fill2 v (@var A) (fun j => closedIn (pow F r X j))) := by
      intro i W
      simp only [under,closedSub,sub]
      exact f i W
    intro a W
    have z := named o q k a W
    simp only [under,closedSub,sub] at z
    exact z
end Marker

-- A separate question from the preceding checkpoint. The cheapest
-- certificate reachable below x may require advancing x first.
namespace Cone
open Directed.Budget
variable {A : Type} {x y : T A} {P : T A → Nat → Prop} {p q j : Nat}
def low (P : T A → Nat → Prop) (x : T A) (p : Nat) :=
  (∃ t, Red x t ∧ P t p) ∧ ∀ t k, Red x t → P t k → p ≤ k

theorem bound (travel : ∀ {x y : T A} {q j : Nat}, P x q → Rounds j x y →
      ∃ v, Red y v ∧ P v (q+j))
    (a : low P x p) (b : low P y q) (c : Compare j x y) : q ≤ p + j := by
  obtain ⟨z,u,d⟩ := a.1
  obtain ⟨_,i,r⟩ := c.left u
  obtain ⟨w,e,g⟩ := travel d i
  exact b.2 w _ (r.trans e) g
end Cone

#print axioms Square.openPerp
#print axioms Square.either
#print axioms Square.variesEnough
#print axioms Square.richness
#print axioms Square.forDeep
#print axioms Square.forPeriodic
#print axioms Marker.openRestart
#print axioms Marker.restart
#print axioms Marker.progress
#print axioms Marker.noErasure
#print axioms Marker.named
#print axioms Marker.onOneSide
#print axioms Cone.bound""")
