import FrontierResearch.Links
import FrontierResearch.PairedReturn.Trace

/-! Read weights at two matched endpoints. Only the left term is charged.
    This extends Links.read using the same stage and tail descriptions.
    In particular no transitivity of Match or Meet is assumed. -/
namespace FrontierResearch.LiteralReturn.Compare
open T Stages Recurrence Links PairedReturn PairedReturn.Marks PairedReturn.Read
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {f : Weights c} {k : Nat} {M N P Q : Closed} {U V Z Z' : Body}

def Compatible (f : Weights c) : Prop :=
  ∀ {X Y P Q}, f.ok X → f.ok Y → Red X P → Red Y Q → Match P Q →
    nodes P < f.limit → f.val X = f.val Y

def StagesAgree (f : Weights c) (Z : Body) : Prop :=
  ∀ {k M N R S i j Z'}, f.ok M → f.ok N → Tail f k R i → Tail f k S j →
    Red (stage c k M R) Z → Red (stage c k N S) Z' → Match Z Z' →
    f.val M + i = f.val N + j

def TailsAgree (f : Weights c) (Z : Body) : Prop :=
  ∀ {k R S i j Z'}, Tail f k R i → Tail f k S j → Red R Z → Red S Z' →
    Match Z Z' → i = j

def Smaller (f : Weights c) (Z : Body) : Prop :=
  ∀ z, nodes z < nodes Z → StagesAgree f z ∧ TailsAgree f z

theorem readOp (ok : Compatible f) (lt : nodes (V ·ₗ U) < f.limit)
    (ih : Smaller f (V ·ₗ U)) (p : f.ok M) (q : f.ok N)
    (l : View c k M V) (r : View c k N Z') (h : Match V Z') : f.val M = f.val N := by
  cases l with
  | @visible g m t =>
    cases r with
    | visible u =>
      apply ok p q t u (Trace.visibleParts h).cancelShift
      simp only [nodes,w,nodesRen] at lt
      omega
    | pending u => cases h with | mark _ i => exact (Trace.pendingClear u i).elim
  | @pending b t =>
    cases r with
    | visible => cases h with | mark i => exact (Trace.pendingClear t i).elim
    | pending u =>
      have ltb : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      have j := (bodies h (Trace.pendingClear t)).rename closeName
      have g := (ih _ ltb).1 (f.first k) (f.first k) (.cons p .name) (.cons q .name) t u j
      omega

theorem stages (ok : Compatible f) (lt : nodes Z < f.limit) (ih : Smaller f Z) :
    StagesAgree f Z := by
  intro k m n s t a b z p q d e l r h
  have clear : Clear Z := clearNoLam (fun _ g => noLam (l.trans g))
  obtain ⟨_,_,v,u,i,rfl,w,g⟩ := stageCases l
  obtain ⟨_,_,_,_,j,rfl,w',g'⟩ := stageCases r
  obtain ⟨op,arg⟩ := parts h clear
  obtain ⟨_,pm,ds,x⟩ := travel i p d
  obtain ⟨_,pn,es,y⟩ := travel j q e
  have t1 := readOp ok lt ih pm pn w w' op
  have t2 := (ih u (by rw [nodes]; omega)).2 ds es g g' arg
  omega

theorem incompatible (r : Red (item c (k+1) M) V) (h : Match (V ·ₗ U) Z)
    (g : Z = a ∨ ∃ v u b, Z = v ·ₗ u ∧ Red v (lam b)) : False := by
  have e : Clear (V ·ₗ U) := by
    apply clearNoLam
    intro b p
    obtain ⟨_,_,eq,_⟩ := nonempty ((Red.app r .refl).trans p)
    cases eq
  rcases g with rfl | ⟨_,_,_,rfl,w⟩
  · cases h with | mark i => exact e i
  · obtain ⟨_,u,j⟩ := (parts h e).1.symm.red w
    cases j with
    | abs => exact noLam (r.trans u)
    | mark _ t => exact clearNoLam (fun _ p => noLam (r.trans (u.trans p))) t

theorem tails (ih : Smaller f Z) : TailsAgree f Z := by
  intro k s t a b z d e l r h
  rcases Links.split d l with ⟨rfl,i⟩ | ⟨m,_,_,v,u,p,s1,ex,rfl,t1,g⟩
  · rcases Links.split e r with ⟨rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,rfl,t2,_⟩
    · rfl
    · exact (incompatible t2 h.symm i).elim
  · rcases Links.split e r with ⟨_,i⟩ | ⟨n,_,_,_,_,q,s2,ey,rfl,t2,g'⟩
    · exact (incompatible t1 h i).elim
    · obtain ⟨op,arg⟩ := parts h (Trace.itemClear (Red.app t1 g))
      have x := (ih v (by rw [nodes]; omega)).1 p q .nil .nil t1 t2 op
      have y := (ih u (by rw [nodes]; omega)).2 s1 s2 g g' arg
      omega

theorem compare (ok : Compatible f) (Z : Body) (lt : nodes Z < f.limit) :
    StagesAgree f Z ∧ TailsAgree f Z := by
  have ih : Smaller f Z := by
    intro z g
    exact compare ok z (Nat.lt_trans g lt)
  exact ⟨stages ok lt ih,tails ih⟩
termination_by nodes Z

theorem read (ok : Compatible f) (p : f.ok M) (q : f.ok N)
    (l : Red (Shorten.out (body c) M) P) (r : Red (Shorten.out (body c) N) Q)
    (h : Match P Q) (lt : nodes P ≤ f.limit) : f.val M = f.val N := by
  have e : Clear P := Trace.outClear l
  rw [outBody] at l r
  obtain ⟨u,rfl,a1⟩ := Shorten.binder l
  obtain ⟨_,rfl,b1⟩ := Shorten.binder r
  have g := (compare ok u (by rw [nodes] at lt; omega)).1 p q .nil .nil a1 b1 (bodies h e)
  omega

end FrontierResearch.LiteralReturn.Compare
