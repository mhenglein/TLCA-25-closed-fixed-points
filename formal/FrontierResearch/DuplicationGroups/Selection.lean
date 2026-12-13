import FrontierResearch.DuplicationGroups.Families

/-! A separate descent for families of hidden bodies. A right mark is
excluded at a stage if every member avoids the right output and the
canonical class. The left mark only has to remain hidden. -/
namespace FrontierResearch.DuplicationGroups.Selection
open T Stages Recurrence Directed.Budget Directed.Project Families Reader
open Payload (Has)
local infixl:70 " ·ₗ " => T.app
variable {c : Stages.Data} {i j k : Nat} {Y : Closed → Prop} {L R M N : Closed}
variable {p q t s z u v : Body}

def Blocked (c : Stages.Data) (Y : Closed → Prop) (R : Closed) :=
  ∀ Z, Y Z → CompareRows.Blocked True c Z R

theorem notStack (a : Mark c (some Y) z) (d : Red (item c (k+1) M ·ₗ q) z) : False := by
  obtain ⟨_,_,h⟩ := a
  exact noStack h d

def Found (c : Stages.Data) (Y : Closed → Prop) (i : Nat) (L R : Closed) :=
  ∃ M, Source c R M ∧ Meet c none (some Y) i L M

inductive Search (c : Stages.Data) (Y : Closed → Prop) (i : Nat) (L R : Closed) :
    Body → Prop where
  | atStage {k j : Nat} {M N : Closed} {p q z u : Body} :
      (M = L ∨ Has c L k p) → Source c R N → Stored c R j q →
      Rounds i (stage c k M p) z → Red (stage c j N q) u →
      Pair c none (some Y) z u → Search c Y i L R z
  | atTail {k j : Nat} {p q z u : Body} :
      Has c L k p → Stored c R j q → Rounds i p z → Red q u →
      Pair c none (some Y) z u → Search c Y i L R z

def Result (c : Stages.Data) (Y : Closed → Prop) (i : Nat) (L R : Closed) (z : Body) :=
  Found c Y i L R ∨ ∃ t, nodes t < nodes z ∧ Search c Y i L R t

theorem operands {A : Type} {l r m n : T A} (h : Pair c none (some Y) (l ·ₗ r) (m ·ₗ n))
    (no : Mark c none (l ·ₗ r) → False) : Pair c none (some Y) l m ∧ Pair c none (some Y) r n := by
  cases h with
  | site d => exact (no d).elim
  | app f g => exact ⟨f,g⟩

theorem guardOp (d : Red (stage c k M p) (u ·ₗ v)) : Mark c none u → False := by
  change Red (recF c a ·ₗ w (Stages.index c k) ·ₗ (a ·ₗ w M) ·ₗ p) _ at d
  obtain ⟨_,_,_,e,h⟩ := operator d
  cases e
  intro g
  exact (Views.current (Views.darker g h)).1 _ rfl

theorem readNow (src : Source c R N) (l : Seen c k i L u) (r : View c j N v)
    (h : Pair c none (some Y) u v) (no : Mark c none u → False) :
    Result c Y i L R (u ·ₗ t) := by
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
      have u := (operands pair (fun v => (Views.current v).2 _ (.app .var))).2
      have s := Families.subst u (s := plug ident) (t := plug ident) (fun _ => self _)
      have p := map (sub (plug ident)) (fun h => h.subst (fun _ => .refl _)) k
      rw [Stages.w,cancel] at s p
      exact .inl ⟨_,src,_,_,p,e,s⟩
    | pending =>
      obtain ⟨_,eq,_⟩ := Families.abs (flip h)
      cases eq
  | @pending f o =>
    obtain ⟨_,rfl,p⟩ := Families.abs h
    cases r with
    | pending e =>
      exact .inr ⟨_,by rw [nodesRen,nodes,nodes]; omega,
        .atStage (.inr .first) (.inr ⟨_,.inl rfl⟩) (.cons src .name) o e (Families.rename p closeName)⟩

theorem splitRight {m n : Body} (h : Pair c none (some Y) (p ·ₗ q) (m ·ₗ n))
    (no : Mark c (some Y) (m ·ₗ n) → False) :
    Pair c none (some Y) p m ∧ Pair c none (some Y) q n := by
  cases h with
  | site _ d => exact (no d).elim
  | app f g => exact ⟨f,g⟩

theorem notFinal (r : Red (gAt c j) u) (a : Mark c (some Y) u) : False := by
  have f := (left (reachG c) (w (Stages.index c j))).red.trans (Red.step (finalG c j).par .refl)
  obtain ⟨_,h,k⟩ := r.confluent f
  obtain ⟨x,b,⟨s,d⟩⟩ := a
  exact notStack (Y := Y) ⟨x,b,s,d.trans h⟩ k

theorem storedStep (sel : M = L ∨ Has c L k p) (st : Stored c R j q)
    (l : Rounds i (item c (k+1) M ·ₗ p) z) (r : Red q u) (h : Pair c none (some Y) z u) :
    Result c Y i L R z := by
  have dest : ∃ N s, Source c R N ∧ Stored c R j s ∧ Red (item c (j+1) N ·ₗ s) u := by
    cases st with
    | cons e a => exact ⟨_,_,e,a,r⟩
    | name =>
      cases Rigid.eq (rigidSpine none 0) r
      obtain ⟨_,_,e,_,_⟩ := nonempty (erase l)
      cases e
      cases h with
      | site _ a => exact ((Views.current (hidden a)).2 _ .var).elim
    | nil =>
      rcases gCases r with ⟨_,_,_,rfl,f⟩ | a
      · obtain ⟨_,_,e,k,_⟩ := nonempty (erase l)
        subst_vars
        have pair := (splitRight h (notFinal r)).1
        obtain ⟨_,d⟩ := Families.inert pair f
        exact (noLam (k.trans d)).elim
      · exact ⟨_,_,.inr ⟨_,.inr rfl⟩,.nil,a⟩
  obtain ⟨_,_,g,a,r⟩ := dest
  obtain ⟨_,_,rfl,p',q'⟩ := inertApp l (fun t => noLam t)
  obtain ⟨_,_,rfl,t',s'⟩ := nonempty r
  obtain ⟨m,n⟩ := splitRight h (fun z => notStack z r)
  rcases sel with rfl | x
  · exact .inr ⟨_,by rw [nodes]; omega,.atStage (.inl rfl) g .nil p' t' m⟩
  · exact .inr ⟨_,by rw [nodes]; omega,.atTail x a q' s' n⟩

theorem step (block : Blocked c Y R) (h : Search c Y i L R z) :
    Result c Y i L R z := by
  cases h with
  | atStage sel g a l r h =>
    obtain ⟨_,_,v,t,x,rfl,d,u⟩ := stopBudget l
    obtain ⟨_,_,v',t',y,rfl,e,w⟩ := stageCases r
    have pair : Pair c none (some Y) v v' ∧ Pair c none (some Y) t t' := by
      cases h with
      | site _ m =>
        obtain ⟨_,d,e⟩ := m
        exact (block _ d trivial g a e r).elim
      | app f j => exact ⟨f,j⟩
    obtain ⟨src,st⟩ := moved y g a
    rcases Payload.onLeft x sel with rfl | k
    · exact readNow src d e pair.1 (guardOp (erase l))
    · exact .inr ⟨_,by rw [nodes]; omega,.atTail k st u w pair.2⟩
  | atTail h a l r d =>
    cases h with
    | first => exact storedStep (.inl rfl) a l r d
    | later k => exact storedStep (.inr k) a l r d

theorem find {z : Body} (block : Blocked c Y R) (h : Search c Y i L R z) :
    Found c Y i L R := by
  rcases step block h with g | ⟨_,lt,t⟩
  · exact g
  · exact find block t
termination_by nodes z

theorem project (h : Blocked c Y R)
    (k : Meet c none (some Y) i (FrontierResearch.Canonical.inner c L)
      (FrontierResearch.Canonical.inner c R)) : Found c Y i L R := by
  obtain ⟨_,_,l,r,t⟩ := k
  rw [FrontierResearch.Canonical.inner,outBody] at l r
  obtain ⟨_,rfl,x⟩ := binder l
  obtain ⟨_,rfl,y⟩ := Shorten.binder r
  obtain ⟨_,e,q⟩ := Families.abs t
  cases e
  exact find h (.atStage (.inl rfl) (.inl rfl) .nil x y q)

theorem boxes (h : Meet c none (some Y) i (FrontierResearch.Canonical.box L)
    (FrontierResearch.Canonical.box R)) : Meet c none (some Y) i L R := by
  obtain ⟨_,_,l,r,p⟩ := h
  obtain ⟨_,rfl,t⟩ := binder l
  obtain ⟨_,e,q⟩ := Families.abs p
  subst_vars
  obtain ⟨_,a,h⟩ := Shorten.readBox (X := R) r
  cases h
  have no : ∀ {s}, Red (var (none : Option Empty)) (lam s) → False := by
    intro s d
    cases Rigid.eq (rigidSpine none 0) d
  obtain ⟨_,_,rfl,v,g⟩ := inertApp t no
  cases Rigid.eq (rigidSpine none 0) (erase v)
  have z := (operands q (fun d => (Views.current d).2 _ (.app .var))).2
  have rel := Families.subst z (s := plug ident) (t := plug ident) (fun _ => self _)
  have s := map (sub (plug ident)) (fun h => h.subst (fun _ => .refl _)) g
  rw [w,cancel] at s
  rw [cancel] at rel
  exact ⟨_,_,s,a,rel⟩

open Directed Slow
open FrontierResearch.Canonical (box inner data outer expose dualOut dual)
variable {m : Choices.Menu} {b : Nat} {S : Closed}

def Avoid (m : Choices.Menu) (Y : Closed → Prop) (S : Closed) :=
  ∀ Z, Y Z → Fixed (outer (data m)) Z ∧ ¬ Beta Z (entry (data m) 0) ∧ ¬ Beta Z S

theorem prepare (cost : Compare b S (box (inner c S))) (g : Other c S R)
    (p : Meet c none (some Y) i (Slow.point c b) R) :
    ∃ N, Other c S N ∧ Meet c none (some Y) (i+b) (state c b) (inner c N) := by
  rcases g with rfl | h
  · exact ⟨_,.inl rfl,boxes (onRight p cost)⟩
  obtain ⟨N,k,w⟩ := FrontierResearch.Canonical.next h
  obtain ⟨_,_,l,r,d⟩ := p
  obtain ⟨_,rfl,_⟩ := binder l
  obtain ⟨_,rfl,t⟩ := Families.abs d
  have a := FrontierResearch.Canonical.through (w.trans (.step (expose _ _) .refl)) r
  exact ⟨N,.inr k,boxes ⟨_,_,pad l (by omega),a,.lam t⟩⟩

theorem pay (p : Meet c none (some Y) (i+b) (state c b) (inner c R)) :
    ∃ j, j < i ∧ Meet c none (some Y) j (inner c (Slow.point c b)) (inner c R) := by
  obtain ⟨_,_,l,r,d⟩ := p
  have w := r
  rw [inner,outBody] at w
  obtain ⟨_,rfl,_⟩ := Shorten.binder w
  obtain ⟨_,rfl,t⟩ := Families.abs (flip d)
  obtain ⟨j,e,u⟩ := Delay.spent (h := b+1) l
  have a : Red (Delay.half (b+1) ·ₗ Delay.seed (b+1) ·ₗ Delay.code (Shorten.fn (dual c)))
      (inner c (Slow.point c b)) := by
    rw [Slow.point,←dualOut]
    exact (Delay.restart _ _).trans Generator.fire
  exact ⟨j,by omega,onLeft ⟨_,_,u,r,flip (.lam t)⟩ a⟩

theorem descend (cost : Compare b S (box (inner (data m) S)))
    (safe : Avoid m Y S) {i : Nat} {R : Closed} (g : Other (data m) S R)
    (p : Meet (data m) none (some Y) i (Slow.point (data m) b) R) : False := by
  obtain ⟨_,w,z⟩ := prepare cost g p
  obtain ⟨j,lt,t⟩ := pay z
  have h : Blocked (data m) Y _ := fun Z z =>
    Slow.blocked (safe Z z).1 (safe Z z).2.1 (safe Z z).2.2 w
  obtain ⟨N,s,e⟩ := project h t
  exact descend cost safe (keep m w s) e
termination_by i

/-- For a fixed right output S, a link to its delayed point forces
one of the right inputs to represent S or the canonical class. -/
theorem exclude (cost : Compare b S (FrontierResearch.Canonical.box (inner (data m) S)))
    (safe : Avoid m Y S) (link : Linked (data m) none (some Y) (Slow.point (data m) b) S) : False := by
  obtain ⟨_,h⟩ := meet link
  exact descend cost safe (.inl rfl) h

end FrontierResearch.DuplicationGroups.Selection
