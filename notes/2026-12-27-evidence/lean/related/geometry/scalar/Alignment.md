# Alignment.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Prices.lean. Test the cost separation with arbitrarily
   expensive open reductions on the second side. The geometric
   common projection that supplies hit is an ordinary argument. -/
namespace FrontierResearch.GeometryPrices
open T Directed.Budget FastestPoint.Development
open JoinCost.Zero OpenLabels.Fill Bohm Recurrence
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F X Y V Z W : Closed} {h k i j l a b t n : Nat}

theorem smaller {u v : T A} {s : A → Option Closed}
    (p : Fills s u v) (q : ∀ i w, s i = some w → w = X) :
    u = v ∨ (∃ i, u = var i ∧ s i = some X ∧ ∃ w, Red X w ∧ v = closedIn w) ∨
      ∃ w, Red X w ∧ nodes w < nodes v := by
  induction p with
  | v => exact .inl rfl
  | atZero e _ r =>
    have w := q _ _ e
    subst w
    exact .inr (.inl ⟨_,rfl,e,_,r,rfl⟩)
  | @abs A s _ _ _ ih =>
    have q' : ∀ i w, OpenLabels.Fill.lift s i = some w → w = X := by
      rintro (_|c) w e
      · cases e
      · exact q c w e
    rcases ih q' with e|⟨_,_,_,w,d,rfl⟩|⟨w,d,l⟩
    · exact .inl (congrArg _ e)
    · exact .inr (.inr ⟨w,d,by rw [nodes,closedIn,nodesRen]; omega⟩)
    · exact .inr (.inr ⟨w,d,by rw [nodes]; omega⟩)
  | ap _ _ ih jh =>
    rcases ih q with e|⟨_,_,_,w,d,rfl⟩|⟨w,d,l⟩
    · rcases jh q with f|⟨_,_,_,w,d,rfl⟩|⟨w,d,l⟩
      · exact .inl (by rw [e,f])
      · exact .inr (.inr ⟨w,d,by rw [nodes,closedIn,nodesRen]; omega⟩)
      · exact .inr (.inr ⟨w,d,by rw [nodes]; omega⟩)
    · exact .inr (.inr ⟨w,d,by rw [nodes,closedIn,nodesRen]; omega⟩)
    · exact .inr (.inr ⟨w,d,by rw [nodes]; omega⟩)

theorem shrink (g : Genuine F) (x : Zero X) (r : Red (F ·ₗ X) Y) :
    ∃ W, Red X W ∧ nodes W < nodes Y := by
  have z : Fills (fun _ : Unit => some X) (closedIn F ·ₗ var ())
      (closedIn (F ·ₗ X)) :=
    .ap (plain F Empty.elim (fun i => nomatch i)) (.atZero rfl x .refl)
  obtain ⟨_,a,p⟩ := pull z (Generator.renameRed r Empty.elim)
  change Fills _ _ (closedIn Y) at p
  rcases smaller p (X := X) (fun _ _ d => (Option.some.inj d).symm)
    with rfl|⟨_,rfl,_⟩|⟨_,d,l⟩
  · have u (A : Closed) : Red (F ·ₗ A) Y := by
      have m := Probes.subRed (fun _ => A) a
      simp only [sub,closedSub,closedSelf] at m
      exact m
    obtain ⟨y,v,k⟩ := g.1
    exact (k ((u y).sound.trans (u v).sound.symm)).elim
  · obtain ⟨y,k⟩ := g.2
    have m := Probes.subRed (fun _ => y) a
    simp only [sub,closedSub,closedSelf] at m
    exact (k m.sound).elim
  · rw [closedIn,nodesRen] at l
    exact ⟨_,d,l⟩

theorem notRecurrent {X : Closed} (g : Genuine F) (x : Zero X) (a : Fixed F X) :
    ¬ Recurrent X := by
  intro r
  obtain ⟨_,u,v⟩ := churchRosser.mp a
  obtain ⟨W,d,l⟩ := shrink g x (u.trans (r _ v))
  have w : Fixed F W := ((Beta.app .refl d.sound.symm).trans a).trans d.sound
  exact notRecurrent (X := W) g (fun _ b => x _ (d.trans b)) w
    (fun _ b => (r _ (d.trans b)).trans d)
termination_by nodes X

theorem parDev {m n : T A} (r : Par m n) : Par (dev m) (dev n) :=
  finish (finish r)

theorem translated {m n : T A} (r : Rounds b m n) (k : Nat) :
    Rounds b (power k m) (power k n) := by
  induction k generalizing m n with
  | zero => exact r
  | succ k ih => exact ih (Directed.Budget.map dev parDev r)

theorem tailRed {m n : T A} (r : Red m n) (k : Nat) :
    Red (power k m) (power k n) := by
  obtain ⟨_,d⟩ := count r
  exact erase (translated d k)

theorem tailCompare {m n : T A} (r : Compare b m n) (k : Nat) :
    Compare b (power k m) (power k n) := by
  obtain ⟨_,a,c⟩ := r
  exact ⟨_,translated a k,tailRed c k⟩

theorem powerAdd (t n : Nat) (m : T A) :
    power (t+n) m = power n (power t m) := by
  induction t generalizing m with
  | zero => simp [power]
  | succ t ih => rw [Nat.succ_add,power,power,ih]

theorem morePower (a : i ≤ j) (m : T A) : Red (power i m) (power j m) := by
  obtain ⟨_,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [powerAdd]
  exact erase (steps _ _)

theorem cycles (p : Red (power (n+1) X) X) : Recurrent X := by
  intro V r
  obtain ⟨i,d⟩ := count r
  have u : Red V (power i X) := complete.mp ⟨_,d,.refl⟩
  apply u.trans
  clear u d
  induction i with
  | zero => exact .refl
  | succ i ih =>
    have v := tailRed p i
    rw [← powerAdd] at v
    exact (morePower (by omega) _).trans (v.trans ih)

theorem costSelf (g : Genuine F) (z : Zero Z) (f : Fixed F Z)
    (r : Compare i Z (power j Z)) : j ≤ i := by
  by_cases a : j ≤ i
  · exact a
  · obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    rw [show j = i+(n+1) by omega,powerAdd] at r
    have d := erase (steps i Z)
    have w : Fixed F (power i Z) := ((Beta.app .refl d.sound.symm).trans f).trans d.sound
    exact (notRecurrent g (fun _ b => z _ (d.trans b)) w (cycles (complete.mp r))).elim


theorem low (P : Nat → Prop) {n : Nat} (h : P n) : ∃ k, P k ∧ ∀ l, P l → k ≤ l := by
  by_cases q : ∃ j, j < n ∧ P j
  · obtain ⟨_,u,w⟩ := q
    exact low P w
  · exact ⟨n,h,fun l p => Nat.le_of_not_lt (fun d => q ⟨l,d,p⟩)⟩
termination_by n

def Chosen (X Z : Closed) (t l : Nat) :=
  Compare l X (power t Z) ∧ ∀ n i, Compare i X (power (t+n) Z) → l+n ≤ i

theorem stabilize (g : Genuine F) (z : Zero Z) (f : Fixed F Z) (c : Beta X Z) :
    ∃ t l, Chosen X Z t l := by
  obtain ⟨b,w⟩ := compareIff.mp c.symm
  obtain ⟨i,u⟩ := compareIff.mp c
  let P (m : Nat) := ∃ s r, Compare r X (power s Z) ∧ m+s = b+r
  have a : P (b+i) := ⟨0,i,u,rfl⟩
  obtain ⟨m,⟨t,l,v,e⟩,lo⟩ := low P a
  refine ⟨t,l,v,?_⟩
  intro n j r
  have h := costSelf g z f (w.right r)
  have := lo (b+j-(t+n)) ⟨t+n,j,r,by omega⟩
  omega

abbrev Tm (F : Closed) (h : Nat) := Directed.Delay.point h F

theorem bound (q : ¬ Red Z (P h F)) (a : Chosen (F ·ₗ Tm F h) Z t l)
    (r : Compare i (Tm F h) (power (t+n) Z)) : h+l+n ≤ i := by
  have p := erase (steps (t+n) Z)
  obtain ⟨j,e,c⟩ := shorter (h := h) (fun d => q (p.trans d)) r
  have := a.2 n j c
  omega

theorem openReached {D : T Unit} (r : Red D (var ())) : ∃ n, power n D = var () := by
  obtain ⟨n,d⟩ := count r
  have h : Red (var ()) (power n D) := complete.mp ⟨_,d,.refl⟩
  exact ⟨_,Rigid.eq (Factor.normalRigid (m := var ()) rfl) h⟩

/- Geometric input. The first path is charged inside a single returned
   copy. The second just reaches the same literal term after an
   arbitrarily slow context around its zero. -/
def Hit (X Y : Closed) (m t : Nat) :=
  ∃ (D : T Unit) (U : Closed), Red D (var ()) ∧
    Rounds m X U ∧ Red (sub (fun _ => power t Y) D) U

theorem shiftHit (y : Zero Y) (e : Hit X Y i t) :
    ∃ n, Compare (i+n) X (power (t+n) Y) := by
  obtain ⟨D,U,r,l,u⟩ := e
  obtain ⟨n,d⟩ := openReached r
  have p := tailRed u n
  have f := erase (steps t Y)
  rw [powered (X := power t Y) (fun _ b => y _ (f.trans b)),d,sub,← powerAdd] at p
  exact ⟨n,_,append l (steps n U),p⟩

theorem incompatible (q : ¬ Red Z (P h F)) (a : Chosen (F ·ₗ Tm F h) Z t l)
    (y : Zero Y) (c : Compare j Y Z) (e : Hit (Tm F h) Y (l+b) t) :
    h ≤ b+j := by
  obtain ⟨n,u⟩ := shiftHit y e
  have := bound q a (u.right (tailCompare c (t+n)))
  omega

#print axioms notRecurrent
#print axioms stabilize
#print axioms incompatible
end FrontierResearch.GeometryPrices

```
