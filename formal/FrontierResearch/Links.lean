import FrontierResearch.Payload

/-! The equality relation of the explicit classifier. A finite path
    extracted from a given comparison uses smaller common reducts and
    individual list links. No enumeration theorem is assumed. -/
namespace FrontierResearch.Links
open T Stages Recurrence
local infixl:70 " ·ₗ " => T.app

variable {c : Data} {k : Nat} {M N X Y P : Closed} {R S V U Z : Body}

/-- Only source expressions receive a weight. The final condition
    only compares common reducts strictly below a given bound. -/
structure Weights (c : Data) where
  limit : Nat
  ok : Closed → Prop
  val : Closed → Int
  first : ∀ k, ok (entry c k)
  second : ∀ k, ok (twice c k)
  pair : ∀ k, val (twice c k) = val (entry c k)
  agree : ∀ {M N P}, ok M → ok N → Red M P → Red N P →
    nodes P < limit → val M = val N

variable {f : Weights c} {i j : Int}

/-- Subtract the offset of an item when adding it to its tail. -/
inductive Tail (f : Weights c) (k : Nat) : Body → Int → Prop where
  | nil : Tail f k (gAt c k) 0
  | name : Tail f k a 0
  | cons {M : Closed} {R : Body} {i : Int} :
      f.ok M → Tail f k R i →
      Tail f k (item c (k+1) M ·ₗ R) (f.val M - f.val (entry c k) + i)

theorem travel (h : Travel c k M R N S) (p : f.ok M) (d : Tail f k R i) :
    ∃ j, f.ok N ∧ Tail f k S j ∧ f.val M + i = f.val N + j := by
  induction h generalizing i with
  | refl => exact ⟨_,p,d,rfl⟩
  | more _ ih =>
    obtain ⟨_,b,t,e⟩ := ih (f.first k) (.cons p d)
    exact ⟨_,b,t,by omega⟩

/-- Stages compared here are at the same level. Their own common
    offset cancels, so it is omitted from both sides. -/
def StagesAgree (f : Weights c) (Z : Body) : Prop :=
  ∀ {k M N R S i j}, f.ok M → f.ok N → Tail f k R i → Tail f k S j →
    Red (stage c k M R) Z → Red (stage c k N S) Z → f.val M + i = f.val N + j

def TailsAgree (f : Weights c) (Z : Body) : Prop :=
  ∀ {k R S i j}, Tail f k R i → Tail f k S j → Red R Z → Red S Z → i = j

def Smaller (f : Weights c) (Z : Body) : Prop :=
  ∀ z, nodes z < nodes Z → StagesAgree f z ∧ TailsAgree f z

theorem readOp (lt : nodes (V ·ₗ U) < f.limit) (ih : Smaller f (V ·ₗ U))
    (p : f.ok M) (q : f.ok N) (l : View c k M V) (r : View c k N V) :
    f.val M = f.val N := by
  generalize e : V = v at r
  cases l with
  | @visible g m t =>
    cases r with
    | @visible h n u =>
      have a1 := (app.inj (app.inj e).2).2
      have a2 := congrArg (sub (plug ident)) a1
      unfold w at a2
      rw [cancel,cancel] at a2
      cases a2
      apply f.agree p q t u
      simp only [nodes,w,nodesRen] at lt
      omega
    | pending => cases e
  | @pending b t =>
    cases r with
    | visible => cases e
    | pending u =>
      cases lam.inj e
      have ltb : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      have g := (ih _ ltb).1 (f.first k) (f.first k) (.cons p .name) (.cons q .name) t u
      omega

theorem stages (lt : nodes Z < f.limit) (ih : Smaller f Z) : StagesAgree f Z := by
  intro k m n s t a b p q d e l r
  obtain ⟨_,_,v,u,h,rfl,w,g⟩ := stageCases l
  obtain ⟨_,_,_,_,h',eq,w',g'⟩ := stageCases r
  obtain ⟨rfl,rfl⟩ := app.inj eq
  obtain ⟨_,pm,ds,x⟩ := travel h p d
  obtain ⟨_,pn,es,y⟩ := travel h' q e
  have t1 := readOp lt ih pm pn w w'
  have t2 := (ih u (by rw [nodes]; omega)).2 ds es g g'
  omega

/-- An empty tail may expose its first item. At any earlier stop
    it remains distinguishable from every nonempty tail. -/
theorem split (t : Tail f k R i) (r : Red R Z) :
    (i = 0 ∧ (Z = a ∨ ∃ v u b, Z = v ·ₗ u ∧ Red v (lam b))) ∨
    ∃ M S j v u, f.ok M ∧ Tail f k S j ∧ i = f.val M - f.val (entry c k) + j ∧
      Z = v ·ₗ u ∧ Red (item c (k+1) M) v ∧ Red S u := by
  cases t with
  | name =>
    have e : Rigid a := by intro _ g; cases g; rfl
    cases e.eq r
    exact .inl ⟨rfl,.inl rfl⟩
  | nil =>
    rcases gCases r with d | h
    · exact .inl ⟨rfl,.inr d⟩
    · obtain ⟨_,_,e,l,g⟩ := nonempty h
      exact .inr ⟨_,_,_,_,_,f.second k,.nil,by rw [f.pair]; omega,e,l,g⟩
  | cons p d =>
    obtain ⟨_,_,e,l,g⟩ := nonempty r
    exact .inr ⟨_,_,_,_,_,p,d,rfl,e,l,g⟩

theorem incompatible (r : Red (item c k M) V)
    (h : V ·ₗ U = a ∨ ∃ v u b, V ·ₗ U = v ·ₗ u ∧ Red v (lam b)) : False := by
  rcases h with e | ⟨_,_,_,e,g⟩
  · cases e
  · obtain ⟨rfl,rfl⟩ := app.inj e
    exact noLam (r.trans g)

theorem tails (ih : Smaller f Z) : TailsAgree f Z := by
  intro k s t a b d e l r
  rcases split d l with ⟨rfl,h⟩ | ⟨m,_,_,v,u,p,s1,ex,rfl,t1,g⟩
  · rcases split e r with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,rfl,t2,_⟩
    · rfl
    · exact (incompatible t2 h).elim
  · rcases split e r with ⟨_,h⟩ | ⟨n,_,_,_,_,q,s2,ey,eq,t2,g'⟩
    · exact (incompatible t1 h).elim
    · obtain ⟨rfl,rfl⟩ := app.inj eq
      have x := (ih v (by rw [nodes]; omega)).1 p q .nil .nil t1 t2
      have y := (ih u (by rw [nodes]; omega)).2 s1 s2 g g'
      omega

theorem compare (f : Weights c) (Z : Body) (lt : nodes Z < f.limit) :
    StagesAgree f Z ∧ TailsAgree f Z := by
  have ih : Smaller f Z := by
    intro z g
    exact compare f z (Nat.lt_trans g lt)
  exact ⟨stages lt ih,tails ih⟩
termination_by nodes Z

theorem read (p : f.ok X) (q : f.ok Y)
    (l : Red (Shorten.out (body c) X) P) (r : Red (Shorten.out (body c) Y) P)
    (lt : nodes P ≤ f.limit) : f.val X = f.val Y := by
  rw [outBody] at l r
  obtain ⟨u,rfl,a1⟩ := Shorten.binder l
  obtain ⟨_,eq,b1⟩ := Shorten.binder r
  cases lam.inj eq
  have g := (compare f u (by rw [nodes] at lt; omega)).1 p q .nil .nil a1 b1
  omega

/-- The intermediate vertices are *literal* list programs, together
    with the endpoints. No arbitrary representative is admitted. -/
inductive Vertex (c : Data) (X Y : Closed) : Closed → Prop where
  | start : Vertex c X Y X
  | stop : Vertex c X Y Y
  | first (k : Nat) : Vertex c X Y (entry c k)
  | second (k : Nat) : Vertex c X Y (twice c k)

/-- The only two kinds of nontrivial edge are an elementary link
    and a join of size strictly less than b. -/
inductive Chain (c : Data) (X Y : Closed) (b : Nat) : Closed → Closed → Prop where
  | refl {M : Closed} : Vertex c X Y M → Chain c X Y b M M
  | link (k : Nat) : Chain c X Y b (entry c k) (twice c k)
  | join {M N P : Closed} : Vertex c X Y M → Vertex c X Y N → Red M P → Red N P →
      nodes P < b → Chain c X Y b M N
  | symm {M N : Closed} : Chain c X Y b M N → Chain c X Y b N M
  | trans {M N L : Closed} : Chain c X Y b M N → Chain c X Y b N L → Chain c X Y b M L

variable {b : Nat}

open scoped Classical in
noncomputable def mark (p : Prop) : Int := if p then 1 else 0

theorem sameMark (h : Chain c X Y b M N) :
    mark (Chain c X Y b X M) = mark (Chain c X Y b X N) :=
  congrArg mark (propext ⟨fun g => .trans g h, fun g => .trans g h.symm⟩)

noncomputable def reach (c : Data) (X Y : Closed) (b : Nat) : Weights c where
  limit := b
  ok := Vertex c X Y
  val M := mark (Chain c X Y b X M)
  first := .first
  second := .second
  pair k := sameMark (.symm (.link k))
  agree p q l r lt := sameMark (.join p q l r lt)

/-- A certificate from the given endpoint. The bound applies only to
    join edges, not to the computations realizing individual links. -/
theorem extract (l : Red (Shorten.out (body c) X) P)
    (r : Red (Shorten.out (body c) Y) P) : Chain c X Y (nodes P) X Y := by
  have g := read (f := reach c X Y (nodes P)) (X := X) (Y := Y)
    Vertex.start Vertex.stop l r (Nat.le_refl _)
  have t : Chain c X Y (nodes P) X X := .refl .start
  change mark (Chain c X Y (nodes P) X X) = mark (Chain c X Y (nodes P) X Y) at g
  by_cases h : Chain c X Y (nodes P) X Y
  · exact h
  · simp [mark,t,h] at g

/-- One complete block, with the old payload as the first new item. -/
theorem advance (c : Data) (k : Nat) (M : Closed) :
    Red (item c k M) (stage c k (entry c k) (item c (k+1) M ·ₗ gAt c k)) := by
  have f := (left (reachRow c k M) (gAt c k)).red
  exact f.trans (.step (fire (fill c k _ _)).par .refl)

/-- Two ways to reach exactly the same stage, at any level. -/
theorem meet (c : Data) (k : Nat) :
    Beta (item c k (entry c k)) (item c k (twice c k)) := by
  have g := ((left (reachG c) (w (index c k))).trans (.step (finalG c k) .refl)).red
  exact (Beta.app .refl g.sound).trans (advance c k (twice c k)).sound.symm

theorem lower (h : Beta (item c (k+1) M) (item c (k+1) N)) :
    Beta (item c k M) (item c k N) :=
  (advance c k M).sound.trans
    ((Beta.app .refl (.app h .refl)).trans (advance c k N).sound.symm)

theorem initial (k : Nat) (h : Beta (item c k M) (item c k N)) :
    Beta (item c 0 M) (item c 0 N) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih (lower h)

theorem applyBody (c : Data) (M : Closed) :
    Beta (classifier c ·ₗ M) (lam (item c 0 M)) := by
  rw [← outBody]
  exact .root

theorem realize (c : Data) (k : Nat) :
    Beta (classifier c ·ₗ entry c k) (classifier c ·ₗ twice c k) :=
  (applyBody c _).trans ((Beta.lam (initial k (meet c k))).trans (applyBody c _).symm)

theorem sound (h : Chain c X Y b M N) :
    Beta (classifier c ·ₗ M) (classifier c ·ₗ N) := by
  induction h with
  | refl => exact .refl
  | link k => exact realize c k
  | join _ _ l r _ => exact .app .refl (l.sound.trans r.sound.symm)
  | symm _ ih => exact ih.symm
  | trans _ _ h g => exact h.trans g

theorem kernel (c : Data) (X Y : Closed) :
    Beta (classifier c ·ₗ X) (classifier c ·ₗ Y) ↔ ∃ b, Chain c X Y b X Y := by
  constructor
  · intro h
    have l : Beta (classifier c ·ₗ X) (Shorten.out (body c) X) := .root
    have r : Beta (classifier c ·ₗ Y) (Shorten.out (body c) Y) := .root
    obtain ⟨_,p,q⟩ := churchRosser.mp (l.symm.trans (h.trans r))
    exact ⟨_,extract p q⟩
  · rintro ⟨_,p⟩
    exact sound p

/-- Equivalently the output equality is the least equivalence containing
    beta and every elementary list pair. No congruence closure is used. -/
theorem least {D : Closed → Closed → Prop}
    (base : ∀ {M N}, Beta M N → D M N)
    (flip : ∀ {M N}, D M N → D N M)
    (step : ∀ {M N L}, D M N → D N L → D M L)
    (pairs : ∀ k, D (entry c k) (twice c k))
    (h : Beta (classifier c ·ₗ X) (classifier c ·ₗ Y)) : D X Y := by
  obtain ⟨b,p⟩ := (kernel c X Y).mp h
  suffices ∀ {M N}, Chain c X Y b M N → D M N from this p
  intro m n a
  induction a with
  | refl => exact base .refl
  | link k => exact pairs k
  | join _ _ l r _ => exact base (l.sound.trans r.sound.symm)
  | symm _ ih => exact flip ih
  | trans _ _ ih jh => exact step ih jh

theorem injectiveIff (c : Data) :
    (∀ X Y, Beta (classifier c ·ₗ X) (classifier c ·ₗ Y) → Beta X Y) ↔
    ∀ k, Beta (entry c k) (twice c k) := by
  constructor
  · exact fun h k => h _ _ (realize c k)
  · intro g _ _ h
    exact least (fun h => h) Beta.symm Beta.trans g h

/-- An infinite list of repetitions of I never identifies I and λx.x x. -/
theorem separated (s d t : Closed) :
    let f := classifier ⟨const ident,s,d,t⟩
    ¬ Beta (f ·ₗ witness 0) (f ·ₗ witness 1) := by
  let c : Data := ⟨const ident,s,d,t⟩
  have g : ∀ k, Beta (entry c k) (twice c k) := fun k =>
    (constApply ident (index c k)).trans (constApply ident (d ·ₗ index c k)).symm
  exact fun h => Nat.zero_ne_one (witnessDistinct 0 1 ((injectiveIff c).mpr g _ _ h))

def twoLinks : Data := ⟨ident,const (witness 2),const (witness 1),ident⟩

/-- The entries at 0 and 1 are inequivalent, but both are linked to
    the same class via their partners. This uses both orientations. -/
theorem connected :
    let x := entry twoLinks 0
    let y := entry twoLinks 1
    ¬ Beta x y ∧ Beta (classifier twoLinks ·ₗ x) (classifier twoLinks ·ₗ y) := by
  have t (k : Nat) : Beta (twice twoLinks k) (witness 1) :=
    Beta.root.trans (constApply _ (index twoLinks k))
  have u : Beta (entry twoLinks 0) (witness 0) := Beta.root
  have v : Beta (entry twoLinks 1) (witness 2) := Beta.root.trans (constApply _ ident)
  constructor
  · intro h
    have g := witnessDistinct 0 2 (u.symm.trans (h.trans v))
    cases g
  · exact (realize twoLinks 0).trans ((Beta.app .refl ((t 0).trans (t 1).symm)).trans
      (realize twoLinks 1).symm)

end FrontierResearch.Links
