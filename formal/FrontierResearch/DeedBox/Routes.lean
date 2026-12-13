import FrontierResearch.DeedBox.Missed

namespace FrontierResearch.DeedBox.Routes
open T BohmSeed Histories
open Injective (it OneToOne)
local infixl:70 " •ₗ " => T.app
variable {F A B X Y Z : Closed}

def apply2 (v : T Bool) (x y : Closed) := sub (fill x y) v

structure Axes (F A : Closed) (d : Nat) (v : T Bool) : Prop where
  fixed : Fixed F A
  left : ∀ x, Beta (apply2 v x A) (it F d x)
  right : ∀ x, Beta (apply2 v A x) (it F d x)

/-- A successful mixed operation must turn at least one nonsettling
    argument into a settling result. -/
def Cross (F A : Closed) (v : T Bool) (x y : Closed) :=
  ¬ Beta x A ∧ ¬ Beta y A ∧ (¬ Ends F x ∨ ¬ Ends F y) ∧ Ends F (apply2 v x y)

theorem endsBack (h : Meet F X Y) (e : Ends F Y) : Ends F X := by
  obtain ⟨z,f,t⟩ := e
  exact ⟨z,f,h.trans t⟩

theorem anchorEnd (a : Fixed F A) (e : Beta X A) : Ends F X :=
  ⟨A,a,meets e F⟩

theorem crossing {d : Nat} {v : T Bool} (a : Axes F A d v)
    (bad : ¬ Ends F X ∨ ¬ Ends F Y) (e : Ends F (apply2 v X Y)) :
    Cross F A v X Y := by
  refine ⟨?_,?_,bad,e⟩
  · intro h
    have q := (Bohm.betaFill h (.refl (m := Y)) v).trans (a.right Y)
    exact bad.elim (fun n => n (anchorEnd a.fixed h))
      (fun n => n (endsBack ((Meet.iter F Y d).trans (meets q.symm F)) e))
  · intro h
    have q := (Bohm.betaFill (.refl (m := X)) h v).trans (a.left X)
    exact bad.elim (fun n => n (endsBack ((Meet.iter F X d).trans (meets q.symm F)) e))
      (fun n => n (anchorEnd a.fixed h))

/-- The predicate chooses the available collision contexts. Different
    nodes may have different anchors, depths and contexts. -/
inductive Expr (F : Closed) (allowed : T Bool → Prop) where
  | input
  | constant (x : Closed)
  | iterate (n : Nat) (x : Expr F allowed)
  | mix {A : Closed} {d : Nat} {v : T Bool} (use : allowed v) (law : Axes F A d v)
      (l r : Expr F allowed)

variable {allowed : T Bool → Prop}

def eval : Expr F allowed → Closed → Closed
  | .input, x => x
  | .constant a, _ => a
  | .iterate n t, x => it F n (eval t x)
  | .mix (v := v) _ _ t u, x => apply2 v (eval t x) (eval u x)

/-- Every expression represents an ordinary single closed lambda term. -/
theorem represent (t : Expr F allowed) :
    ∃ H : Closed, ∀ x, Beta (H •ₗ x) (eval t x) := by
  induction t with
  | input => exact ⟨ident,identFixed⟩
  | constant a => exact ⟨const a,constApply a⟩
  | iterate n _ ih =>
    obtain ⟨H,e⟩ := ih
    obtain ⟨K,g⟩ := Missed.iterateMap F H n
    exact ⟨K,fun x => (g x).trans (Injective.itCongr .refl n (e x))⟩
  | @mix A d v _ _ l r h k =>
    obtain ⟨L,a⟩ := h
    obtain ⟨R,b⟩ := k
    refine ⟨lam (sub (fill (ren some L •ₗ var none) (ren some R •ₗ var none)) v),?_⟩
    intro x
    apply Beta.trans Beta.root
    rw [Bohm.subFill,sub,cancel,sub,sub,cancel]
    exact Bohm.betaFill (a x) (b x) v

/-- Record an actual node and its two values at the test input. -/
inductive Found (z : Closed) : Expr F allowed → Prop where
  | under {n t} : Found z t → Found z (.iterate n t)
  | here {a d v} {u : allowed v} {w : Axes F a d v} {l r} :
      Cross F a v (eval l z) (eval r z) → Found z (.mix u w l r)
  | left {a d v} {u : allowed v} {w : Axes F a d v} {l r} :
      Found z l → Found z (.mix u w l r)
  | right {a d v} {u : allowed v} {w : Axes F a d v} {l r} :
      Found z r → Found z (.mix u w l r)

theorem extract (t : Expr F allowed) (n : ¬ Ends F Z) (e : Ends F (eval t Z)) :
    (∀ x y, Beta (eval t x) (eval t y)) ∨ Found Z t := by
  induction t with
  | input => exact (n e).elim
  | constant _ => exact .inl (fun _ _ => .refl)
  | iterate k t ih =>
    rcases ih (endsBack (Meet.iter F (eval t Z) k) e) with c|p
    · exact .inl (fun x y => Injective.itCongr .refl k (c x y))
    · exact .inr (.under p)
  | @mix a d v u w l r hl hr =>
    by_cases p : Ends F (eval l Z)
    · by_cases q : Ends F (eval r Z)
      · rcases hl p with cl|f
        · rcases hr q with cr|g
          · exact .inl (fun x y => Bohm.betaFill (cl x y) (cr x y) v)
          · exact .inr (.right g)
        · exact .inr (.left f)
      · exact .inr (.here (crossing w (.inr q) e))
    · exact .inr (.here (crossing w (.inl p) e))

def Preserves (t : Expr F allowed) (a b : Closed) :=
  Beta (eval t a) a ∧ Beta (eval t b) b

theorem required (t : Expr F allowed) (p : Preserves t A B) (ne : ¬ Beta A B)
    (n : ¬ Ends F Z) (e : Ends F (eval t Z)) : Found Z t :=
  (extract t n e).resolve_left (fun c => ne (p.1.symm.trans ((c A B).trans p.2)))

/-- Quantify over arbitrary choices of expression, even ones made
    after inspecting the whole history. -/
theorem blocked (bar : ∀ {a d v}, allowed v → Axes F a d v →
    ∀ x y, ¬ Cross F a v x y) (n : ¬ Ends F Z) (ne : ¬ Beta A B)
    (t : Expr F allowed) (p : Preserves t A B) : ¬ Ends F (eval t Z) := by
  intro e
  have none (u : Expr F allowed) (h : Found Z u) : False := by
    induction h with
    | here q => exact bar (by assumption) (by assumption) _ _ q
    | under _ ih | left _ ih | right _ ih => exact ih
  exact none t (required t p ne n e)

/-- An injective nonsurjection supplies an actual backward history
    with no eventually fixed start. -/
theorem witnessHistory (inj : OneToOne F) (out : ∀ x, ¬ Beta (F •ₗ x) Y) :
    ∃ x, Back F x ∧ ¬ Ends F (x 0) := by
  obtain ⟨s,g,m,_⟩ := properInjection inj out
  refine ⟨s 0,g 0,?_⟩
  rintro ⟨_,a,h⟩
  exact m 0 (repeatsOfMeet a h)

def Image (F : Closed) (n : Nat) (Z : Closed) := ∃ y, Beta (it F n y) Z

theorem cancel (inj : OneToOne F) (k : Nat)
    (h : Beta (it F k X) (it F k Y)) : Beta X Y := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih (inj _ _ h)

theorem endFixed (inj : OneToOne F) (e : Ends F Z) : Fixed F Z := by
  obtain ⟨Y,f,i,j,h⟩ := e
  have a := cancel inj i ((h.trans (Tail.fixedIter f j)).trans (Tail.fixedIter f i).symm)
  exact Missed.transport a.symm f

theorem endDeep (inj : OneToOne F) (e : Ends F Z) (k : Nat) : Image F k Z :=
  ⟨Z,Tail.fixedIter (endFixed inj e) k⟩

/-- An off-axis finite image-depth bound is enough to block every
    finite composition, with no shared bound on gates or on constants. -/
theorem noRoute (inj : OneToOne F) (out : ∀ x, ¬ Beta (F •ₗ x) Y)
    (depth : ∀ {a d v}, allowed v → Axes F a d v → ∀ x y,
      ¬ Beta x a → ¬ Beta y a → ∃ k, ¬ Image F k (apply2 v x y))
    (ne : ¬ Beta A B) :
    ∃ x, Back F x ∧ ∀ t : Expr F allowed, Preserves t A B → ¬ Ends F (eval t (x 0)) := by
  obtain ⟨x,g,n⟩ := witnessHistory inj out
  refine ⟨x,g,blocked ?_ n ne⟩
  intro a d v u w r s c
  obtain ⟨k,p⟩ := depth u w r s c.1 c.2.1
  exact p (endDeep inj c.2.2.2 k)

open Probes (Slot joint layers onSide nestIter)
open Factor (pack read compile packCongr readCongr readPack)

/-- A marked seed at depth d has N-d layers left. No fixedness
    assumption on the filling. -/
theorem remaining (G x : Closed) (i N d : Nat) :
    Beta (layers G i N x d) (const (pack (it G (N-d) x))) := by
  unfold layers
  cases N-d with
  | zero => exact .refl
  | succ k =>
    exact constCongr (packCongr ((readCongr _ (nestIter G x i k)).trans (readPack _ _)))

def Within (N : Nat) (t : T Slot) :=
  ∀ s r : Slot → Closed, (∀ k, k.2 ≤ N → Beta (s k) (r k)) → Beta (sub s t) (sub r t)

theorem shiftLayer (G x : Closed) (i N d m : Nat) (h : d ≤ N) :
    Beta (layers G i N (it G m x) d) (layers G i (N+m) x d) := by
  apply (remaining _ _ _ _ _).trans
  apply Beta.trans _ (remaining _ _ _ _ _).symm
  rw [← Injective.itAdd,show m+(N-d) = N+m-d by omega]
  exact .refl

theorem shiftJoint (G x y : Closed) (i j N m : Nat) (t : T Slot) (h : Within N t) :
    Beta (apply2 (joint G i j N t) (it G m x) (it G m y))
      (apply2 (joint G i j (N+m) t) x y) := by
  unfold apply2
  rw [Probes.jointSub,Probes.jointSub]
  apply readCongr
  apply h
  rintro ⟨b,d⟩ a
  cases b <;> exact shiftLayer _ _ _ _ _ _ a

/-- If later cuts exclude settlement off the axes, a shallow cut
    cannot evade the test on two sufficiently deep arguments. -/
theorem shallow {G : Closed} (a : Fixed G A) (i j N m : Nat) (t : T Slot)
    (h : Within N t)
    (late : ∀ x y, ¬ Beta x A → ¬ Beta y A →
      ¬ Ends G (apply2 (joint G i j (N+m) t) x y))
    (u : ¬ Beta X A) (v : ¬ Beta Y A)
    (e : Ends G (apply2 (joint G i j N t) X Y)) :
    ¬ (Image G m X ∧ Image G m Y) := by
  rintro ⟨⟨x,p⟩,⟨y,q⟩⟩
  have away {z w : Closed} (r : Beta (it G m z) w) (s : ¬ Beta w A) : ¬ Beta z A :=
    fun b => s (r.symm.trans ((Injective.itCongr .refl m b).trans (Tail.fixedIter a m)))
  apply late x y (away p u) (away q v)
  exact endsBack (meets ((shiftJoint _ _ _ i j N m t h).symm.trans
    (Bohm.betaFill p q _)) G) e

end FrontierResearch.DeedBox.Routes
