import FrontierResearch.DuplicationGroups.Controls

/-! A family on each side, chosen separately at each site. This extends
the single-input simulation in Together without changing its proof interface. -/
namespace FrontierResearch.DuplicationGroups.Families
open T Stages Reader Directed.Budget
open FrontierResearch.Canonical (box inner outer)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n p q : T A} {i j : Nat}
variable {c : Stages.Data} {X Y : Option (Closed → Prop)}

/-- On the unrestricted side an edit inside a hidden body may destroy
its origin. On the other side record the family of possible origins. -/
def Mark (c : Stages.Data) (X : Option (Closed → Prop)) (p : T A) :=
  match X with
  | none => Views.Dark p
  | some allowed => ∃ x, allowed x ∧ Atom c x p

theorem hidden (a : Mark c X p) : Views.Dark p := by
  cases X
  · exact a
  · obtain ⟨_,_,d⟩ := a
    exact dark d

theorem applyMark (a : Mark c X p) (f : A → T B) : Mark c X (sub f p) := by
  cases X
  · exact Views.darkSub a f
  · obtain ⟨x,h,d⟩ := a
    exact ⟨x,h,applyAtom d f⟩

inductive Pair (c : Stages.Data) (X Y : Option (Closed → Prop)) :
    {A : Type} → T A → T A → Prop where
  | site {A : Type} {m n : T A} : Mark c X m → Mark c Y n → Pair c X Y m n
  | var {A : Type} (x : A) : Pair c X Y (var x) (var x)
  | app {A : Type} {m n p q : T A} : Pair c X Y m n → Pair c X Y p q →
      Pair c X Y (app m p) (app n q)
  | lam {A : Type} {m n : T (Option A)} : Pair c X Y m n → Pair c X Y (lam m) (lam n)

theorem self (m : T A) : Pair c X Y m m := by
  induction m with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ r => exact .lam r

theorem flip (d : Pair c X Y m n) : Pair c Y X n m := by
  induction d with
  | site l r => exact .site r l
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ k => exact .lam k

theorem rename (d : Pair c X Y m n) (f : A → B) :
    Pair c X Y (ren f m) (ren f n) := by
  induction d generalizing B with
  | site l r => rw [BohmSeed.renAsSub,BohmSeed.renAsSub]; exact .site (applyMark l _) (applyMark r _)
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ k => exact .lam (k _)

theorem subst (d : Pair c X Y m n) {s t : A → T B} (h : ∀ x, Pair c X Y (s x) (t x)) :
    Pair c X Y (sub s m) (sub t n) := by
  induction d generalizing B with
  | site l r => exact .site (applyMark l _) (applyMark r _)
  | var => exact h _
  | app _ _ l r => exact .app (l h) (r h)
  | lam _ k =>
    apply Pair.lam
    apply k
    rintro (_|x)
    · exact .var _
    · exact rename (h x) some

theorem next (d : Mark c X m) (r : Par m p) : Mark c X p := by
  cases X
  · exact Views.darker d (.step r .refl)
  · obtain ⟨x,h,t⟩ := d
    exact ⟨x,h,Together.next t r⟩

theorem play (r : Par m p) (d : Pair c X Y m n) : ∃ q, Par n q ∧ Pair c X Y p q := by
  induction r with
  | var =>
    cases d with
    | site l => exact ((Views.current (hidden l)).2 _ .var).elim
    | var => exact ⟨_,.var _,.var _⟩
  | lam _ ih =>
    cases d with
    | site l => exact ((Views.current (hidden l)).1 _ rfl).elim
    | lam u =>
      obtain ⟨_,r,g⟩ := ih u
      exact ⟨_,.lam r,.lam g⟩
  | app l r ih jh =>
    cases d with
    | site u v => exact ⟨_,.refl _,.site (next u (.app l r)) v⟩
    | app u v =>
      obtain ⟨_,a,p⟩ := ih u
      obtain ⟨_,t,q⟩ := jh v
      exact ⟨_,.app a t,.app p q⟩
  | root l r ih jh =>
    cases d with
    | site u v => exact ⟨_,.refl _,.site (next u (.root l r)) v⟩
    | app u v =>
      cases u with
      | site a => exact ((Views.current (hidden a)).1 _ rfl).elim
      | lam z =>
        obtain ⟨_,a,p⟩ := ih z
        obtain ⟨_,t,q⟩ := jh v
        refine ⟨_,.root a t,subst p ?_⟩
        rintro (_|x)
        · exact q
        · exact .var _

theorem move (r : Rounds i m p) (d : Pair c X Y m n) :
    ∃ q, Rounds i n q ∧ Pair c X Y p q := by
  induction r generalizing n with
  | done => exact ⟨_,.done,d⟩
  | more h _ ih =>
    obtain ⟨_,a,t⟩ := play h d
    obtain ⟨_,l,u⟩ := ih t
    exact ⟨_,.more a l,u⟩

def Meet (c : Stages.Data) (X Y : Option (Closed → Prop)) (i : Nat) (m n : T A) :=
  ∃ p q, Rounds i m p ∧ Red n q ∧ Pair c X Y p q

theorem onLeft (h : Meet c X Y i m n) (r : Red m p) : Meet c X Y i p n := by
  obtain ⟨_,_,l,t,d⟩ := h
  obtain ⟨_,a,k⟩ := rectangle l r
  obtain ⟨_,g⟩ := Directed.Budget.count k
  obtain ⟨_,f,u⟩ := move g d
  exact ⟨_,_,a,t.trans (erase f),u⟩

theorem onRight (h : Meet c X Y i m n) (r : Compare j n q) :
    Meet c X Y (i+j) m q := by
  obtain ⟨_,_,l,t,d⟩ := h
  obtain ⟨_,a,k⟩ := r
  obtain ⟨_,u,v⟩ := rectangle a t
  obtain ⟨_,f,w⟩ := move u (flip d)
  exact ⟨_,_,append l f,k.trans v,flip w⟩

theorem abs {a : T (Option A)} (h : Pair c X Y (lam a) m) :
    ∃ d, m = lam d ∧ Pair c X Y a d := by
  cases h with
  | site l => exact ((Views.current (hidden l)).1 _ rfl).elim
  | lam d => exact ⟨_,rfl,d⟩

theorem inert {p : T (Option A)} (h : Pair c X Y m n) (s : Red n (lam p)) :
    ∃ d, Red m (lam d) := by
  obtain ⟨_,k⟩ := Directed.Budget.count s
  obtain ⟨_,a,u⟩ := move k (flip h)
  obtain ⟨_,rfl,_⟩ := abs u
  exact ⟨_,erase a⟩


/-- Allow any β-representative on each side before doing the simulation. -/
def Linked (c : Stages.Data) (X Y : Option (Closed → Prop)) (m n : T A) :=
  ∃ p q, Beta m p ∧ Beta n q ∧ Pair c X Y p q

theorem same (p : T A) : Linked c X Y p p := ⟨_,_,.refl,.refl,self p⟩

theorem appLink (a : Linked c X Y m n) (d : Linked c X Y p q) :
    Linked c X Y (m ·ₗ p) (n ·ₗ q) := by
  obtain ⟨_,_,l,r,u⟩ := a
  obtain ⟨_,_,f,g,v⟩ := d
  exact ⟨_,_,.app l f,.app r g,.app u v⟩

theorem lamLink {p q : T (Option A)} (d : Linked c X Y p q) :
    Linked c X Y (lam p) (lam q) := by
  obtain ⟨_,_,f,g,v⟩ := d
  exact ⟨_,_,.lam f,.lam g,.lam v⟩

theorem change (a : Linked c X Y m n) (l : Beta p m) (r : Beta q n) :
    Linked c X Y p q := by
  obtain ⟨_,_,f,g,v⟩ := a
  exact ⟨_,_,l.trans f,r.trans g,v⟩

theorem meet (a : Linked c X Y m n) : ∃ i, Meet c X Y i m n := by
  obtain ⟨_,_,l,r,p⟩ := a
  obtain ⟨_,g,f⟩ := churchRosser.mp l
  obtain ⟨_,w,s⟩ := churchRosser.mp r
  obtain ⟨_,f'⟩ := Directed.Budget.count f
  obtain ⟨_,e,j⟩ := move f' p
  obtain ⟨_,h,u⟩ := (erase e).confluent s
  obtain ⟨_,h'⟩ := Directed.Budget.count h
  obtain ⟨_,d,o⟩ := move h' (flip j)
  obtain ⟨_,m⟩ := Directed.Budget.count (g.trans (erase d))
  exact ⟨_,_,_,m,w.trans u,flip o⟩

theorem inputs {L R : Closed} {allowed : Closed → Prop} (y : allowed R) (f : Fixed (outer c) L)
    (g : Fixed (outer c) R) : Linked c none (some allowed) L R := by
  refine ⟨_,_,f.symm.trans (FrontierResearch.Canonical.expose c L).par.sound,
    g.symm.trans (FrontierResearch.Canonical.expose c R).par.sound,?_⟩
  simp only [inner,outBody]
  have h (Z : Closed) : Atom c Z (item c 0 Z) := ⟨var,by rw [subId]; exact .refl⟩
  have t : Pair c none (some allowed) (item c 0 L) (item c 0 R) := by
    apply Pair.site
    · exact dark (h L)
    · exact ⟨_,y,h R⟩
  exact .lam (.app (.var _) (rename (.lam t) some))

end FrontierResearch.DuplicationGroups.Families
