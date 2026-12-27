# Fields.lean

Historical Lean input for coordinator/actual-charge. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Budget

/- Can arbitrary changes of spelling evade the marked occurrence?
   Check both the count and the necessary loss at an actual minimum.
   Explicit hypotheses below isolate syntax of the numerical list,
   open fields and the administrative paths. -/
namespace Actual
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
set_option autoImplicit false

abbrev Field := Closed → Closed

inductive Chain (field : Field → Prop) (bottom : Closed → Prop) : Nat → Closed → Prop where
  | start {x : Closed} : bottom x → Chain field bottom 0 x
  | nest {k : Field} {x : Closed} {i : Nat} :
      field k → Chain field bottom i x → Chain field bottom (i+1) (k x)

variable {first outer : Field → Prop} {bottom : Closed → Prop} {Z : Field}
  {i j : Nat} {t u s v y x z q l : Closed} {k : Field} {r : Closed → Closed → Prop}

structure Preserve (field : Field → Prop) (bottom : Closed → Prop)
    (r : Closed → Closed → Prop) : Prop where
  stop : ∀ {x y}, bottom x → r x y → bottom y
  layer : ∀ {k : Field} {x y}, field k → r (k x) y →
    ∃ k' z, field k' ∧ r x z ∧ y = k' z

theorem Preserve.all (a : Preserve outer bottom r)
    (h : Chain outer bottom i x) (g : r x y) : Chain outer bottom i y := by
  induction h generalizing y with
  | start q => exact .start (a.stop q g)
  | nest f _ ih =>
    obtain ⟨_,_,p,e,rfl⟩ := a.layer f g
    exact .nest p (ih e)

/-- Only the ubiquitous old frame uses these data. Special front
    frames are not required to be images of ordinary fields. -/
structure Transport (Z : Field) (first : Field → Prop) : Prop where
  expose : ∀ {t y}, Par (Z t) y → ∃ k b, first k ∧ Beta t b ∧ Red y (k (Z b))
  inside : ∀ {k : Field} {x y}, first k → Par (k x) y →
    ∃ k' z, first k' ∧ Par x z ∧ y = k' z
  lift : ∀ {k : Field} {x y}, first k → Red x y → Red (k x) (k y)

theorem Transport.project (a : Transport Z first) (f : first k)
    (h : Rounds i (k x) y) :
    ∃ k' z, first k' ∧ Rounds i x z ∧ y = k' z := by
  induction i generalizing k x with
  | zero => cases h; exact ⟨_,_,f,.done,rfl⟩
  | succ i ih =>
    cases h with
    | more u w =>
      obtain ⟨_,_,p,e,rfl⟩ := a.inside f u
      obtain ⟨_,_,g,v,rfl⟩ := ih p w
      exact ⟨_,_,g,.more e v,rfl⟩

/-- The version with an exact number of rounds is slightly sharper
    than invoking cofinality of complete development. -/
theorem Transport.pull (a : Transport Z first)
    (inc : ∀ {k}, first k → outer k)
    (base : ∀ b, Beta b t → ∃ w, Red (Z b) w ∧ Chain outer bottom j w)
    (h : Rounds i (Z s) y) (e : Beta s t) :
    ∃ w, Red y w ∧ Chain outer bottom (j+i) w := by
  induction i generalizing s y with
  | zero =>
    cases h
    exact base s e
  | succ i ih =>
    cases h with
    | more u w =>
      obtain ⟨_,_,f,b,g⟩ := a.expose u
      obtain ⟨_,steps,l⟩ := rectangle w g
      obtain ⟨_,_,f',a',rfl⟩ := a.project f steps
      obtain ⟨_,h',q⟩ := ih a' (b.symm.trans e)
      exact ⟨_,l.trans (a.lift f' h'),.nest (inc f') q⟩

def AtDepth (W : Nat → Closed → Prop) (n : Nat) (x : Closed) :=
  ∃ w, Red x w ∧ W n w

theorem Transport.any (a : Transport Z first)
    (inc : ∀ {k}, first k → outer k)
    (base : ∀ b, Beta b t → ∃ w, Red (Z b) w ∧ Chain outer bottom j w)
    (e : Beta (Z t) y) :
    ∃ n, AtDepth (Chain outer bottom) n y := by
  obtain ⟨_,l,g⟩ := churchRosser.mp e
  obtain ⟨_,h⟩ := count l
  obtain ⟨_,u,f⟩ := a.pull inc base h .refl
  exact ⟨_,_,g.trans u,f⟩

structure ListData where
  f : Closed
  F : Field
  I : Closed
  D : Closed
  Z : Field
  E : Field
  tower : Closed → Prop
  first : Field → Prop
  outer : Field → Prop
  seen : Closed → Closed → Prop
  raw : Closed → Prop
  trial : Closed → Prop
  stable : Closed → Closed → Prop
  admin : Closed → Closed → Prop

namespace ListData
variable (d : ListData)
def P := d.F d.I
def B := d.F d.D
def stock (x : Closed) := x = d.P ∨ x = d.B ∨ d.trial x
def W := Chain d.outer d.tower
def hit (n : Nat) (x : Closed) := AtDepth d.W n x
def stop (t x : Closed) := ∃ b, Beta b t ∧ x = d.Z b
def V (t : Closed) := Chain d.first (d.stop t)
def live (n : Nat) := ∃ a, d.stock a ∧ d.hit n a

theorem earlier (h : Red x y) (g : d.hit i y) : d.hit i x := by
  obtain ⟨_,a,b⟩ := g
  exact ⟨_,h.trans a,b⟩

structure Laws : Prop where
  body : ∀ t, Beta (app d.f t) (d.F t)
  congr : ∀ {t u}, Beta t u → Beta (d.F t) (d.F u)
  congrZ : ∀ {s t}, Beta s t → Beta (d.Z s) (d.Z t)
  fixed : ∀ t, Beta (d.F (d.Z t)) (d.Z t)
  betaFirst : ∀ {k t}, d.first k → Beta (k t) (d.F t)
  fold : Transport d.Z d.first
  both : ∀ {k}, d.first k → d.outer k
  showZ : ∀ t, Red (d.Z t) (d.E (d.Z t))
  extra : ∀ t, ∃ k p, d.outer k ∧ d.tower p ∧ d.E t = k p
  visible : ∀ {k : Field} {x}, d.outer k → d.seen (k x) x
  noStack : ∀ {x u}, Red (d.F x) u → ¬d.tower u
  read : ∀ {x u v}, Red (d.F x) u → d.seen u v →
    Red x v ∨ ∃ e, d.raw e ∧ Red e v
  ends : ∀ {i}, (¬d.hit i d.I) ∧ (¬d.hit i d.D)
  -- A delivered endpoint is below the marker, an approval, I or D
  -- after a projection. For A S one can append the root on the
  -- single AS residual, since no W term can stop before it.
  deliver : ∀ {a w}, d.raw a → Red a w →
    ∃ c v, (d.stock c ∨ c = d.I ∨ c = d.D) ∧ Red c v ∧ d.stable w v
  free : Preserve d.outer d.tower d.stable
  -- These data are used only for the tag part.
  exposeAdmin : ∀ {s k u}, d.first k → Red (d.Z s) (k u) →
    ∃ w, Red (d.E (d.Z s)) w ∧ d.admin (k u) w
  keepAdmin : ∀ t, Preserve d.first (d.stop t) d.admin
  pre : ∀ {s t}, Red (d.Z s) (d.Z t) → Beta s t
  readE : ∀ {s w v}, Red (d.E (d.Z s)) w → d.seen w v →
    Red (d.Z s) v ∨ d.stock v ∨ (∃ e, d.raw e ∧ Red e v) ∨ Beta d.P v
  noI : ∀ t, ¬Beta (d.Z t) d.I
  noD : ∀ t, ¬Beta (d.Z t) d.D

variable {d} (a : d.Laws)
include a

theorem rawHit {e : Closed} (h : d.raw e) (l : Red e x) (q : d.W i x) : d.live i := by
  obtain ⟨c,v,g,u,h⟩ := a.deliver h l
  have vhit : d.hit i c := ⟨v,u,a.free.all q h⟩
  rcases g with p|rfl|rfl
  · exact ⟨_,p,vhit⟩
  · exact False.elim (a.ends.1 vhit)
  · exact False.elim (a.ends.2 vhit)

theorem readHeight (h : d.hit i (d.F x)) :
    ∃ n, i = n+1 ∧ (d.hit n x ∨ d.live n) := by
  obtain ⟨_,u,f⟩ := h
  cases f with
  | start g => exact False.elim (a.noStack u g)
  | nest p b =>
    refine ⟨_,rfl,?_⟩
    rcases a.read u (a.visible p) with g|⟨_,g,l⟩
    · exact .inl ⟨_,g,b⟩
    · exact .inr (rawHit a g l b)

theorem minTrial (h : d.live i) (m : ∀ n, n < i → ¬d.live n) :
    ∃ x, d.trial x ∧ d.hit i x := by
  obtain ⟨x,e,t⟩ := h
  rcases e with rfl|rfl|g
  · obtain ⟨n,rfl,b⟩ := readHeight a t
    exact False.elim (b.elim a.ends.1 (m n (Nat.lt_succ_self _)))
  · obtain ⟨n,rfl,b⟩ := readHeight a t
    exact False.elim (b.elim a.ends.2 (m n (Nat.lt_succ_self _)))
  · exact ⟨_,g,t⟩

theorem increase (h : d.stock x) (m : ∀ n, n < i → ¬d.live n) :
    ∀ j, j ≤ i → ¬d.hit j (d.F x) := by
  intro j l r
  obtain ⟨n,rfl,b⟩ := readHeight a r
  apply m n l
  exact b.elim (fun t => ⟨_,h,t⟩) id

theorem reach (h : Beta (d.Z t) y) : ∃ n, d.hit n y := by
  refine a.fold.any a.both (j := 1) ?_ h
  intro b _
  obtain ⟨k,p,f,q,l⟩ := a.extra (d.Z b)
  refine ⟨_,a.showZ b,?_⟩
  rw [l]
  exact .nest f (.start q)

theorem tags (h : Beta (d.Z t) y) : ∃ n, AtDepth (d.V t) n y := by
  refine a.fold.any (fun {_} g => g) (j := 0) ?_ h
  intro b q
  exact ⟨_,.refl,.start ⟨b,q,rfl⟩⟩

theorem vClass (h : d.V t i x) : Beta x (d.Z t) := by
  induction h with
  | start p =>
    obtain ⟨b,q,rfl⟩ := p
    -- Congruence of the concrete template in the tag below.
    exact a.congrZ q
  | nest p _ ih =>
    exact (a.betaFirst p).trans ((a.congr ih).trans (a.fixed t))

theorem absent (g : ∀ n, ¬d.live n) (p : d.stock x) (h : Beta (d.Z t) x) : False := by
  obtain ⟨n,r⟩ := reach a h
  exact g n ⟨_,p,r⟩

theorem noRaw (g : ∀ n, ¬d.live n) (p : d.raw q) (h : Beta (d.Z t) q) : False := by
  obtain ⟨n,w,l,f⟩ := reach a h
  exact g n (rawHit a p l f)

theorem recover (g : ∀ n, ¬d.live n) (h : Red (d.Z s) v) (p : d.V t i v) :
    Beta s t := by
  induction i generalizing v with
  | zero =>
    cases p with
    | start r =>
      obtain ⟨_,b,rfl⟩ := r
      exact (a.pre h).trans b
  | succ i ih =>
    cases p with
    | nest l b =>
      obtain ⟨w,r,h'⟩ := a.exposeAdmin l h
      have j : d.V t (i+1) w := (a.keepAdmin t).all (.nest l b) h'
      cases j with
      | nest l' b' =>
        have e := (vClass a b').symm
        rcases a.readE r (a.visible (a.both l')) with u|u|⟨_,u,k⟩|u
        · exact ih u b'
        · exact False.elim (absent a g u e)
        · exact False.elim (noRaw a g u (e.trans k.sound.symm))
        · exact False.elim (absent a g (.inl rfl) (e.trans u.symm))

theorem reflect (g : ∀ n, ¬d.live n) (h : Beta (d.Z s) (d.Z t)) : Beta s t := by
  obtain ⟨_,_,u,p⟩ := tags a h.symm
  exact recover a g u p

theorem infinite (g : ∀ n, ¬d.live n) : Infinite d.f := by
  refine ⟨fun i => d.Z (witness i),fun i => ?_,fun i j h =>
    witnessDistinct i j (reflect a g h)⟩
  exact (a.body _).trans (a.fixed _)

omit a in
theorem least {P : Nat → Prop} (h : P i) : ∃ n, P n ∧ ∀ j, j < n → ¬P j := by
  classical
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases c : ∃ n, n < i ∧ P n
    · obtain ⟨_,l,q⟩ := c
      exact ih _ l q
    · exact ⟨_,h,fun j l q => c ⟨j,l,q⟩⟩

/-- This demands a possibly different hit on the other arm.
    No operator-level universal redex ban or bound is required. -/
def nonloss (d : ListData) :=
  ∀ {i x}, d.trial x → d.hit i x → ∃ j, j ≤ i ∧ d.hit j (d.F x)

theorem clean (e : d.nonloss) : ∀ i, ¬d.live i := by
  intro i r
  obtain ⟨_,q,g⟩ := least r
  obtain ⟨_,b,h⟩ := minTrial a q g
  obtain ⟨_,l,f⟩ := e b h
  exact increase a (.inr (.inr b)) g _ l f

theorem protectedCount (e : d.nonloss) : Infinite d.f := infinite a (clean a e)

theorem finiteLoss (h : ¬Infinite d.f) :
    ∃ i, (∃ x, d.trial x ∧ d.hit i x) ∧ (∀ j, j < i → ¬d.live j) ∧
    ∀ x, d.stock x → ∀ j, j ≤ i → ¬d.hit j (d.F x) := by
  classical
  by_cases e : ∃ n, d.live n
  · obtain ⟨_,w⟩ := e
    obtain ⟨_,r,g⟩ := least w
    exact ⟨_,minTrial a r g,g,fun _ p => increase a p g⟩
  · exact False.elim (h (infinite a (fun n g => e ⟨n,g⟩)))

def iter (d : ListData) : Nat → Closed → Closed
  | 0, x => x
  | i+1, x => d.F (iter d i x)

theorem lower (h : ∀ i, ¬d.live i) (q : d.hit i (d.iter j x)) :
    ∃ k, i = k+j ∧ d.hit k x := by
  induction j generalizing i with
  | zero => exact ⟨_,rfl,q⟩
  | succ j ih =>
    obtain ⟨_,rfl,c⟩ := readHeight a q
    rcases c with f|f
    · obtain ⟨_,rfl,p⟩ := ih f
      exact ⟨_,rfl,p⟩
    · exact False.elim (h _ f)

/-- Every spelling has a minimum with strict growth against all
    positive iterates under nonloss. -/
theorem everySpelling (e : d.nonloss) (h : Beta (d.Z t) x) :
    ∃ i, d.hit i x ∧ ∀ n j, j < i+n → ¬d.hit j (d.iter n x) := by
  obtain ⟨_,u⟩ := reach a h
  obtain ⟨i,p,b⟩ := least (P := fun i => d.hit i x) u
  refine ⟨i,p,?_⟩
  intro n j l q
  obtain ⟨_,rfl,f⟩ := lower a (clean a e) q
  exact b _ (Nat.lt_of_add_lt_add_right l) f

#print axioms protectedCount
#print axioms finiteLoss
#print axioms everySpelling
#print axioms reflect
end ListData
end Actual

```
