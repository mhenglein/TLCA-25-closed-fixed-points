import FrontierResearch.Forests

/-! The three values of a binary expression at (A,A), (B,A), (A,B).
    A fourth value is never prescribed. -/
namespace FrontierResearch.RowSeeds.Three
open T Factor BohmSeed Bohm Spectrum Forests
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {X Y Z : Type} {A B Q U V W : Closed} {i j : Nat}
variable {m l r n p q : T X}

theorem substBeta (e : Beta m n) (s : X → T Y) : Beta (sub s m) (sub s n) := by
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  exact churchRosser.mpr ⟨_,a.map (fun k => k.subst (fun _ => .refl _)),
    b.map (fun k => k.subst (fun _ => .refl _))⟩

theorem renClosed (a : Closed) (f : X → Y) : ren f (closedIn a) = closedIn a := by
  rw [closedIn,renRen,closedIn]
  congr 1
  funext x
  cases x

/-- The ambient variables can be placed in any larger context. The two
    extra names are shifted under binders by the same rule as those variables. -/
def Triple (A B : Closed) (m l r : T X) : Prop :=
  ∀ ⦃Y : Type⦄ (f : X → Y) (x y : Y), ∃ t : T Y, ∀ {Z : Type} (s : Y → T Z),
    (s x = closedIn A → s y = closedIn A → Beta (sub s t) (sub (s ∘ f) m)) ∧
    (s x = closedIn B → s y = closedIn A → Beta (sub s t) (sub (s ∘ f) l)) ∧
    (s x = closedIn A → s y = closedIn B → Beta (sub s t) (sub (s ∘ f) r))

theorem same (m : T X) : Triple A B m m m := by
  intro Y f _ _
  refine ⟨ren f m, ?_⟩
  intro Z s
  rw [subRen]
  exact ⟨fun _ _ => .refl,fun _ _ => .refl,fun _ _ => .refl⟩

theorem second : Triple A B (closedIn A : T X) (closedIn A) (closedIn B) := by
  intro Y f x y
  refine ⟨var y, ?_⟩
  intro Z s
  rw [sub,closedSub,closedSub]
  exact ⟨fun _ e => e ▸ Beta.refl,fun _ e => e ▸ Beta.refl,fun _ e => e ▸ Beta.refl⟩

theorem Triple.turn (h : Triple A B m l r) : Triple A B m r l := by
  intro Y f x y
  obtain ⟨t,d⟩ := h f y x
  exact ⟨t,fun s => ⟨fun a b => (d s).1 b a,fun a b => (d s).2.2 b a,
    fun a b => (d s).2.1 b a⟩⟩

theorem Triple.along (h : Triple A B m l r) (a : Beta m n) (b : Beta l p) (c : Beta r q) :
    Triple A B n p q := by
  intro Y f x y
  obtain ⟨t,d⟩ := h f x y
  exact ⟨t,fun s => ⟨fun i j => ((d s).1 i j).trans (substBeta a _),
    fun i j => ((d s).2.1 i j).trans (substBeta b _),
    fun i j => ((d s).2.2 i j).trans (substBeta c _)⟩⟩

theorem Triple.ap (h : Triple A B m l r) (k : Triple A B n p q) :
    Triple A B (m ·ₗ n) (l ·ₗ p) (r ·ₗ q) := by
  intro Y f x y
  obtain ⟨t,d⟩ := h f x y
  obtain ⟨u,e⟩ := k f x y
  exact ⟨t ·ₗ u, fun s => ⟨fun a b => .app ((d s).1 a b) ((e s).1 a b),
    fun a b => .app ((d s).2.1 a b) ((e s).2.1 a b),
    fun a b => .app ((d s).2.2 a b) ((e s).2.2 a b)⟩⟩

theorem Triple.bind {m l r : T (Option X)} (h : Triple A B m l r) :
    Triple A B (lam m) (lam l) (lam r) := by
  intro Y f x y
  obtain ⟨t,d⟩ := h (Option.map f) (some x) (some y)
  refine ⟨lam t, ?_⟩
  intro Z s
  have eq : up s ∘ Option.map f = up (s ∘ f) := by funext i; cases i <;> rfl
  have w := d (up s)
  rw [eq] at w
  have lift {u : Y} {a : Closed} (e : s u = closedIn a) :
      up s (some u) = closedIn a := by rw [up,e,renClosed]
  exact ⟨fun a b => .lam (w.1 (lift a) (lift b)),
    fun a b => .lam (w.2.1 (lift a) (lift b)),fun a b => .lam (w.2.2 (lift a) (lift b))⟩

theorem Triple.renamed (h : Triple A B m l r) (g : X → Y) :
    Triple A B (ren g m) (ren g l) (ren g r) := by
  intro D f x y
  obtain ⟨t,d⟩ := h (f ∘ g) x y
  refine ⟨t, ?_⟩
  intro E s
  simp only [subRen]
  exact d s

theorem Triple.ctx (h : Triple A B U V W) :
    ∃ t : T Bool, Beta (runAt t A A) U ∧ Beta (runAt t B A) V ∧ Beta (runAt t A B) W := by
  obtain ⟨t,d⟩ := h Empty.elim false true
  have z (s : Bool → Closed) (x : Closed) : sub (s ∘ Empty.elim) x = x := by
    have w : s ∘ Empty.elim = @var Empty := by funext i; cases i
    rw [w,subId]
  have e (x : Closed) := (closedSelf x).symm
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa only [z,runAt] using (d (fill A A)).1 (e A) (e A)
  · simpa only [z,runAt] using (d (fill B A)).2.1 (e B) (e A)
  · simpa only [z,runAt] using (d (fill A B)).2.2 (e A) (e B)

/-- C is the set reachable from B by a closed map fixing A. -/
def Reach (A B W : Closed) := ∃ H : Closed, Beta (H ·ₗ A) A ∧ Beta (H ·ₗ B) W

/-- D is the set of third outputs compatible with the first two. -/
def Room (A B W : Closed) := ∃ t : T Bool,
  Beta (runAt t A A) A ∧ Beta (runAt t B A) B ∧ Beta (runAt t A B) W

theorem reach (h : Triple A B A A W) : Reach A B W := by
  obtain ⟨t,a,_,b⟩ := h.ctx
  let H := lam (sub (fill (ren some A) (var none)) t)
  have k (x : Closed) : Beta (H ·ₗ x) (runAt t A x) := by
    apply Beta.trans Beta.root
    rw [subFill,cancel]
    exact .refl
  exact ⟨H,(k A).trans a,(k B).trans b⟩

theorem room (h : Room A B W) : Triple A B A B W := by
  obtain ⟨t,u,v,w⟩ := h
  have e (p q r : Closed) (h : Beta (runAt t p q) r) {D : Type}
      (s : Bool → T D) (a : s false = closedIn p) (b : s true = closedIn q) :
      Beta (sub s t) (closedIn r) := by
    have o := weaken h (Empty.elim : Empty → D)
    have es : s = fun i => ren (Empty.elim : Empty → D) (fill p q i) := by
      funext i; cases i; exact a; exact b
    rw [es,← renSub]
    exact o
  intro Y f x y
  refine ⟨ren (fun b : Bool => if b then y else x) t, ?_⟩
  intro Z s
  simp only [subRen]
  have z (a : Closed) : sub (s ∘ f) a = closedIn a := by
    rw [← closedSelf a,closedSub,closedSelf]
  rw [z,z,z]
  let z' : Bool → T Z := fun b => s (if b then y else x)
  exact ⟨e _ _ _ u z',e _ _ _ v z',e _ _ _ w z'⟩

theorem count (r : Reverse Q A B) (h : Triple A B A B B) : AllCounts := by
  obtain ⟨t,a,b,c⟩ := h.ctx
  apply fromA (t := t) r
  intro x k
  rcases (r.1.2 _).mp k with e|e
  · exact ⟨(betaFill e .refl t).trans (a.trans e.symm),
           (betaFill .refl e t).trans (a.trans e.symm)⟩
  · exact ⟨(betaFill e .refl t).trans (b.trans e.symm),
           (betaFill .refl e t).trans (c.trans e.symm)⟩

end FrontierResearch.RowSeeds.Three
