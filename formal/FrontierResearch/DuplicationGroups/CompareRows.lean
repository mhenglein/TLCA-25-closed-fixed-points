import FrontierResearch.DuplicationGroups.Together

/-! Follow a selected payload at a given cost. The left and right stages
    may have different indices. With the markers disabled this also
    supplies the ordinary comparison needed to exclude a marker. -/
namespace FrontierResearch.DuplicationGroups.CompareRows
open T Stages Recurrence Directed.Budget Directed.Project Together Reader
open Payload (Has)
local infixl:70 " ·ₗ " => T.app
variable {c : Stages.Data} {i j k : Nat} {X Y L R M N : Closed}
variable {p q t s z u v : Body} {b : Prop}

def Blocked (b : Prop) (c : Stages.Data) (Y R : Closed) :=
  b → ∀ {j N s z}, Source c R N → Stored c R j s →
    Atom c Y z → Red (stage c j N s) z → False

def Found (b : Prop) (c : Stages.Data) (X Y : Closed) (i : Nat) (L R : Closed) :=
  ∃ M, Source c R M ∧ Meet b c X Y i L M

inductive Search (b : Prop) (c : Stages.Data) (X Y : Closed) (i : Nat) (L R : Closed) :
    Body → Prop where
  | atStage {k j : Nat} {M N : Closed} {p q z u : Body} :
      (M = L ∨ Has c L k p) → Source c R N → Stored c R j q →
      Rounds i (stage c k M p) z → Red (stage c j N q) u →
      Pair b c X Y z u → Search b c X Y i L R z
  | atTail {k j : Nat} {p q z u : Body} :
      Has c L k p → Stored c R j q → Rounds i p z → Red q u →
      Pair b c X Y z u → Search b c X Y i L R z

def Result (b : Prop) (c : Stages.Data) (X Y : Closed) (i : Nat) (L R : Closed) (z : Body) :=
  Found b c X Y i L R ∨ ∃ t, nodes t < nodes z ∧ Search b c X Y i L R t

theorem operands {A : Type} {l r m n : T A} (h : Pair b c X Y (l ·ₗ r) (m ·ₗ n))
    (no : Atom c X (l ·ₗ r) → False) : Pair b c X Y l m ∧ Pair b c X Y r n := by
  cases h with
  | site _ d => exact (no d).elim
  | app f g => exact ⟨f,g⟩

theorem guardOp (d : Red (stage c k M p) (u ·ₗ v)) : Atom c X u → False := by
  change Red (recF c a ·ₗ w (Stages.index c k) ·ₗ (a ·ₗ w M) ·ₗ p) _ at d
  obtain ⟨_,_,_,e,h⟩ := operator d
  cases e
  intro g
  exact (Views.current (Views.darker (dark g) h)).1 _ rfl

theorem readNow (src : Source c R N) (l : Seen c k i L u) (r : View c j N v)
    (h : Pair b c X Y u v) (no : Atom c X u → False) :
    Result b c X Y i L R (u ·ₗ t) := by
  cases l with
  | @visible g x w =>
    cases r with
    | @visible f n e =>
      have inert : ∀ {d}, Red a (lam d) → False := by
        intro d r
        cases Rigid.eq (rigidSpine none 0) r
      obtain ⟨_,_,rfl,d,k⟩ := inertApp w inert
      cases Rigid.eq (rigidSpine none 0) (erase d)
      have pair := (operands h no).2
      have u := (operands pair (fun v => (Views.current (dark v)).2 _ (.app .var))).2
      have s := Together.subst u (s := plug ident) (t := plug ident) (fun _ => self _)
      have p := map (sub (plug ident)) (fun h => h.subst (fun _ => .refl _)) k
      rw [Stages.w,cancel] at s p
      exact .inl ⟨_,src,_,_,p,e,s⟩
    | pending =>
      obtain ⟨_,eq,_⟩ := Together.abs (flip h)
      cases eq
  | @pending f o =>
    obtain ⟨_,rfl,p⟩ := Together.abs h
    cases r with
    | pending e =>
      exact .inr ⟨_,by rw [nodesRen,nodes,nodes]; omega,
        .atStage (.inr .first) (.inr ⟨_,.inl rfl⟩) (.cons src .name) o e (Together.rename p closeName)⟩

theorem storedStep (sel : M = L ∨ Has c L k p) (st : Stored c R j q)
    (l : Rounds i (item c (k+1) M ·ₗ p) z) (r : Red q u) (h : Pair b c X Y z u) :
    Result b c X Y i L R z := by
  have dest : ∃ N s, Source c R N ∧ Stored c R j s ∧ Red (item c (j+1) N ·ₗ s) u := by
    cases st with
    | cons e a => exact ⟨_,_,e,a,r⟩
    | name =>
      cases Rigid.eq (rigidSpine none 0) r
      obtain ⟨_,_,e,_,_⟩ := nonempty (erase l)
      cases e
      cases h with
      | site _ a => exact (noStack a (erase l)).elim
    | nil =>
      rcases gCases r with ⟨_,_,_,rfl,f⟩ | a
      · obtain ⟨_,_,e,k,_⟩ := nonempty (erase l)
        subst_vars
        have pair := (operands h (fun a => noStack a (erase l))).1
        obtain ⟨_,d⟩ := Together.inert pair f
        exact (noLam (k.trans d)).elim
      · exact ⟨_,_,.inr ⟨_,.inr rfl⟩,.nil,a⟩
  obtain ⟨_,_,g,a,r⟩ := dest
  obtain ⟨_,_,rfl,p',q'⟩ := inertApp l (fun t => noLam t)
  obtain ⟨_,_,rfl,t',s'⟩ := nonempty r
  obtain ⟨m,n⟩ := operands h (fun z => noStack z (erase l))
  rcases sel with rfl | x
  · exact .inr ⟨_,by rw [nodes]; omega,.atStage (.inl rfl) g .nil p' t' m⟩
  · exact .inr ⟨_,by rw [nodes]; omega,.atTail x a q' s' n⟩

theorem step (block : Blocked b c Y R) (h : Search b c X Y i L R z) :
    Result b c X Y i L R z := by
  cases h with
  | atStage sel g a l r h =>
    obtain ⟨_,_,v,t,x,rfl,d,u⟩ := stopBudget l
    obtain ⟨_,_,v',t',y,rfl,e,w⟩ := stageCases r
    have pair : Pair b c X Y v v' ∧ Pair b c X Y t t' := by
      cases h with
      | site k _ m => exact (block k g a m r).elim
      | app f j => exact ⟨f,j⟩
    obtain ⟨src,st⟩ := moved y g a
    rcases Payload.onLeft x sel with rfl | k
    · exact readNow src d e pair.1 (guardOp (erase l))
    · exact .inr ⟨_,by rw [nodes]; omega,.atTail k st u w pair.2⟩
  | atTail h a l r d =>
    cases h with
    | first => exact storedStep (.inl rfl) a l r d
    | later k => exact storedStep (.inr k) a l r d

theorem find {z : Body} (block : Blocked b c Y R) (h : Search b c X Y i L R z) :
    Found b c X Y i L R := by
  rcases step block h with g | ⟨_,lt,t⟩
  · exact g
  · exact find block t
termination_by nodes z


/-- A hidden right body meeting a stage forces its original input
    to be equivalent to one of the allowed right sources. -/
theorem contact (m : Choices.Menu) (y : Fixed (FrontierResearch.Canonical.outer
    (FrontierResearch.Canonical.data m)) Y)
    (s : Source (FrontierResearch.Canonical.data m) R N)
    (t : Stored (FrontierResearch.Canonical.data m) R j p)
    (a : Atom (FrontierResearch.Canonical.data m) Y z)
    (r : Red (stage (FrontierResearch.Canonical.data m) j N p) z) :
    ∃ M, Source (FrontierResearch.Canonical.data m) R M ∧ Beta Y M := by
  let c := FrontierResearch.Canonical.data m
  obtain ⟨_,e⟩ := ordinary m y a r
  obtain ⟨_,l,u⟩ := churchRosser.mp (e.trans r.sound.symm)
  obtain ⟨i,v⟩ := Directed.Budget.count l
  have q : Found False c Y Y i Y R :=
    find (fun f => f.elim) (.atStage (.inl rfl) s t v u (self _))
  obtain ⟨M,k,_,_,g,d,h⟩ := q
  cases plain h
  exact ⟨_,k,(erase g).sound.trans d.sound.symm⟩

theorem project (h : Blocked b c Y R)
    (k : Meet b c X Y i (FrontierResearch.Canonical.inner c L)
      (FrontierResearch.Canonical.inner c R)) : Found b c X Y i L R := by
  obtain ⟨_,_,l,r,t⟩ := k
  rw [FrontierResearch.Canonical.inner,outBody] at l r
  obtain ⟨_,rfl,x⟩ := binder l
  obtain ⟨_,rfl,y⟩ := Shorten.binder r
  obtain ⟨_,e,q⟩ := Together.abs t
  cases e
  exact find h (.atStage (.inl rfl) (.inl rfl) .nil x y q)

theorem boxes (h : Meet b c X Y i (FrontierResearch.Canonical.box L)
    (FrontierResearch.Canonical.box R)) : Meet b c X Y i L R := by
  obtain ⟨_,_,l,r,p⟩ := h
  obtain ⟨_,rfl,t⟩ := binder l
  obtain ⟨_,e,q⟩ := Together.abs p
  subst_vars
  obtain ⟨_,a,h⟩ := Shorten.readBox (X := R) r
  cases h
  have no : ∀ {s}, Red (var (none : Option Empty)) (lam s) → False := by
    intro s d
    cases Rigid.eq (rigidSpine none 0) d
  obtain ⟨_,_,rfl,v,g⟩ := inertApp t no
  cases Rigid.eq (rigidSpine none 0) (erase v)
  have z := (operands q (fun d => (Views.current (dark d)).2 _ (.app .var))).2
  have rel := Together.subst z (s := plug ident) (t := plug ident) (fun _ => self _)
  have s := map (sub (plug ident)) (fun h => h.subst (fun _ => .refl _)) g
  rw [w,cancel] at s
  rw [cancel] at rel
  exact ⟨_,_,s,a,rel⟩

end FrontierResearch.DuplicationGroups.CompareRows
