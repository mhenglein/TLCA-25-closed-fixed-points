import FrontierResearch.Links

/-! The integer argument of Links with one change. Each nested item in
    the tail may already have a nonempty tail of its own. -/
namespace FrontierResearch.AxisWeight.Nested
open T Stages Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

structure Score (c : Data) where
  val : Closed → Int
  same : ∀ k, val (twice c k) = val (entry c k)
  respects : ∀ {X Y}, Beta X Y → val X = val Y

variable {c : Data} {f : Score c} {k : Nat} {M N : Closed}
  {R S U V Z : Body} {i j : Int}

def simple (f : Score c) (n : Nat) : Links.Weights c where
  limit := n
  ok _ := True
  val := f.val
  first _ := trivial
  second _ := trivial
  pair := f.same
  agree _ _ l r _ := f.respects (l.sound.trans r.sound.symm)

/-- Pending binders are unchanged by the new kind of tail. -/
theorem operator (f : Score c) (l : View c k M V) (r : View c k N V) :
    f.val M = f.val N := by
  let w := simple f (nodes (V ·ₗ a) + 1)
  have lt : nodes (V ·ₗ a) < w.limit := Nat.lt_succ_self _
  exact Links.readOp lt (fun z t => Links.compare w z (Nat.lt_trans t lt))
    trivial trivial l r

inductive Tail (f : Score c) : Nat → Body → Int → Prop where
  | nil {k : Nat} : Tail f k (gAt c k) 0
  | cons {k : Nat} {M : Closed} {R S : Body} {i j : Int} :
      Tail f (k+1) R i → Tail f k S j →
      Tail f k (stage c (k+1) M R ·ₗ S) (f.val M + i - f.val (entry c k) + j)

theorem travel (h : Travel c k M R N S) (d : Tail f k R i) :
    ∃ j, Tail f k S j ∧ f.val M + i = f.val N + j := by
  induction h generalizing i with
  | refl => exact ⟨_,d,rfl⟩
  | more _ ih =>
    obtain ⟨_,t,e⟩ := ih (.cons .nil d)
    exact ⟨_,t,by omega⟩

/-- The argument of Stages.nonempty with any stage in operator position. -/
theorem inert (h : Red (stage c k M S ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Red (stage c k M S) v ∧ Red R t := by
  generalize e : stage c k M S = u at h
  have zero : ∀ b, ¬ Red u (lam b) := by
    rw [←e]
    exact fun _ g => noLam g
  clear e
  generalize eq : u ·ₗ R = x at h
  induction h generalizing u R with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | step g _ ih =>
    cases eq
    cases g with
    | root => exact (zero _ .refl).elim
    | app l r =>
      obtain ⟨_,_,w,j,k⟩ := ih _ (fun _ t => zero _ (.step l t)) rfl
      exact ⟨_,_,w,.step l j,.step r k⟩

def Early (Z : Body) := ∃ v u b, Z = v ·ₗ u ∧ Red v (lam b)

theorem split (d : Tail f k R i) (l : Red R Z) :
    (i = 0 ∧ Early Z) ∨
    ∃ M D E x y v u, Tail f (k+1) D x ∧ Tail f k E y ∧
      i = f.val M + x - f.val (entry c k) + y ∧
      Z = v ·ₗ u ∧ Red (stage c (k+1) M D) v ∧ Red E u := by
  cases d with
  | nil =>
    rcases gCases l with a | h
    · exact .inl ⟨rfl,a⟩
    obtain ⟨_,_,e,p,q⟩ := nonempty h
    exact .inr ⟨_,_,_,_,_,_,_,.nil,.nil,by rw [f.same]; omega,e,p,q⟩
  | cons h s =>
    obtain ⟨_,_,e,p,q⟩ := inert l
    exact .inr ⟨_,_,_,_,_,_,_,h,s,rfl,e,p,q⟩

theorem late (h : Red (stage c k M R) V) (e : Early (V ·ₗ U)) : False := by
  obtain ⟨_,_,_,w,t⟩ := e
  obtain ⟨rfl,rfl⟩ := app.inj w
  exact noLam (h.trans t)

def StageEq (f : Score c) (Z : Body) :=
  ∀ {k M N R S i j}, Tail f k R i → Tail f k S j →
    Red (stage c k M R) Z → Red (stage c k N S) Z → f.val M + i = f.val N + j
def TailEq (f : Score c) (Z : Body) :=
  ∀ {k R S i j}, Tail f k R i → Tail f k S j → Red R Z → Red S Z → i = j

theorem compare (f : Score c) (Z : Body) : StageEq f Z ∧ TailEq f Z := by
  have ih (z : Body) (lt : nodes z < nodes Z) : StageEq f z ∧ TailEq f z := compare f z
  constructor
  · intro k M N R S i j d e l r
    obtain ⟨_,_,v,u,h,rfl,w,g⟩ := stageCases l
    obtain ⟨_,_,_,_,h',eq,w',g'⟩ := stageCases r
    obtain ⟨rfl,rfl⟩ := app.inj eq
    obtain ⟨_,a,b⟩ := travel h d
    obtain ⟨_,x,y⟩ := travel h' e
    have p := operator f w w'
    have q := (ih u (by rw [nodes]; omega)).2 a x g g'
    omega
  · intro k R S i j d e l r
    rcases split d l with ⟨rfl,a⟩|⟨_,_,_,_,_,v,u,x,y,h,rfl,w,g⟩
    · rcases split e r with ⟨rfl,_⟩|⟨_,_,_,_,_,_,_,_,_,_,rfl,p,_⟩
      · rfl
      · exact (late p a).elim
    rcases split e r with ⟨_,a⟩|⟨_,_,_,_,_,_,_,x',y',h',eq,w',g'⟩
    · exact (late w a).elim
    obtain ⟨rfl,rfl⟩ := app.inj eq
    have p := (ih v (by rw [nodes]; omega)).1 x x' w w'
    have q := (ih u (by rw [nodes]; omega)).2 y y' g g'
    omega
termination_by nodes Z

end FrontierResearch.AxisWeight.Nested
