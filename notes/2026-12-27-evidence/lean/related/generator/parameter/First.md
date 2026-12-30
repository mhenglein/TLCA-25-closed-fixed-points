# First.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Payload

namespace FrontierResearch.FirstLive
open T WeakHead Recurrence
open Stages (Trace count cut stop left pathA pathB pathF pathG fire w
  auxA auxB a3 b2 fixF fixG)
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {m n p q : T A} {i : Nat}

structure Data (A : Type) where
  e : T A
  s : T A
  d : T A
  t : T A
def inst (r : A → T B) (c : Data A) : Data B :=
  ⟨sub r c.e, sub r c.s, sub r c.d, sub r c.t⟩
def lift (c : Data A) : Data (Option A) := ⟨w c.e, w c.s, w c.d, w c.t⟩
theorem instLift (r : A → T B) (c : Data A) :
    inst (up r) (lift c) = lift (inst r c) := by
  simp only [lift,inst,w,BohmSeed.shift]

def index (c : Data A) : Nat → T A
  | 0 => c.t
  | k+1 => c.s ·ₗ index c k
def entry (c : Data A) (k : Nat) := c.e ·ₗ index c k
def twice (c : Data A) (k : Nat) := c.e ·ₗ (c.d ·ₗ index c k)
def fstAux (c : Data A) (a : T A) := auxA a c.e c.s
def sndAux (c : Data A) (a : T A) := auxB a c.e c.s c.d
def G (c : Data A) (a : T A) := fixG (fstAux c a) (sndAux c a)
def F (c : Data A) (a : T A) := fixF (fstAux c a) (G c a)
def gAt (c : Data A) (a : T A) (k : Nat) := G c a ·ₗ index c k
def fAt (c : Data A) (a : T A) (k : Nat) := F c a ·ₗ index c k
def op (c : Data A) (a : T A) (k : Nat) (M : T A) := fAt c a k ·ₗ M
def stage (c : Data A) (a : T A) (k : Nat) (M R : T A) := op c a k M ·ₗ R
def item (c : Data A) (a : T A) (k : Nat) (M : T A) :=
  stage c a k M (gAt c a k)
def row (c : Data A) (a : T A) (k : Nat) (M : T A) :=
  w (op c a k (a ·ₗ entry c k)) ·ₗ (w (item c a (k+1) M) ·ₗ var none)
def list (c : Data A) (M : T A) :=
  lam (item (lift c) (var none) 0 (var none ·ₗ w M))

theorem indSub (r : A → T B) (c : Data A) (k : Nat) :
    sub r (index c k) = index (inst r c) k := by
  induction k with
  | zero => rfl
  | succ k h => rw [index,sub,h]; rfl

theorem fSub (r : A → T B) (c : Data A) (a : T A) (k : Nat) :
    sub r (fAt c a k) = fAt (inst r c) (sub r a) k := by
  simp only [fAt,F,G,fixF,fixG,Stages.Y,Stages.D,fstAux,sndAux,auxA,auxB,
    Stages.a3Sub,Stages.b2Sub,w,sub,BohmSeed.shift,up,inst,indSub]
  rfl
theorem gSub (r : A → T B) (c : Data A) (a : T A) (k : Nat) :
    sub r (gAt c a k) = gAt (inst r c) (sub r a) k := by
  simp only [gAt,G,fixF,fixG,Stages.Y,Stages.D,fstAux,sndAux,auxA,auxB,
    Stages.a3Sub,Stages.b2Sub,w,sub,BohmSeed.shift,up,inst,indSub]
  rfl

theorem listSub (r : A → T B) (c : Data A) (M : T A) :
    sub r (list c M) = list (inst r c) (sub r M) := by
  simp only [list,item,stage,op,sub,gSub,fSub,instLift,w,BohmSeed.shift,up]

theorem instSome (c : Data A) :
    inst (fun i => var (some i)) c = lift c := by
  simp only [inst,lift,w,BohmSeed.renAsSub]
theorem wInd (c : Data A) (k : Nat) : w (index c k) = index (lift c) k := by
  induction k with
  | zero => rfl
  | succ k h => rw [index,show w (c.s ·ₗ _) = w c.s ·ₗ w (index c k) from rfl,h]; rfl
theorem wF (c : Data A) (a : T A) (k : Nat) :
    w (fAt c a k) = fAt (lift c) (w a) k := by
  rw [w,BohmSeed.renAsSub,fSub,instSome]
  congr 1
  exact (BohmSeed.renAsSub some a).symm
theorem wG (c : Data A) (a : T A) (k : Nat) :
    w (gAt c a k) = gAt (lift c) (w a) k := by
  rw [w,BohmSeed.renAsSub,gSub,instSome]
  congr 1
  exact (BohmSeed.renAsSub some a).symm
theorem wApp (m n : T A) : w (m ·ₗ n) = w m ·ₗ w n := rfl
theorem wEntry (c : Data A) (k : Nat) :
    w (entry c k) = entry (lift c) k := by rw [entry,wApp,wInd]; rfl
theorem wItem (c : Data A) (a : T A) (k : Nat) (M : T A) :
    w (item c a k M) = item (lift c) (w a) k (w M) := by
  simp only [item,stage,op,wApp,wF,wG]
theorem openRow (c : Data A) (a : T A) (k : Nat) (M : T A) :
    row c a k M =
      stage (lift c) (w a) k (w a ·ₗ entry (lift c) k)
        (item (lift c) (w a) (k+1) (w M) ·ₗ var none) := by
  simp only [row,stage,op,wApp,wF,wEntry,wItem]
theorem fill (c : Data A) (a : T A) (k : Nat) (M R : T A) :
    sub (plug R) (row c a k M) =
      stage c a k (a ·ₗ entry c k) (item c a (k+1) M ·ₗ R) := by
  simp only [row,stage,w,sub,plug,cancel]

theorem reachF (c : Data A) (a : T A) (k : Nat) :
    Path (fAt c a k) (a3 a c.e c.s (F c a) (G c a) (index c k)) :=
  (left (pathF (fstAux c a) (G c a)) (index c k)).trans
    (pathA a c.e c.s (F c a) (G c a) (index c k))
theorem reachRow (c : Data A) (a : T A) (k : Nat) (M : T A) :
    Path (op c a k M) (lam (row c a k M)) := by
  refine (left (reachF c a k) M).trans (.step (fire ?_) .refl)
  simp only [w,sub,BohmSeed.shift,plug,up,cancel]
  rfl

def beforeG (c : Data A) (a : T A) := b2 a c.e c.s c.d (F c a) (G c a)

theorem reachG (c : Data A) (a : T A) : Path (G c a) (beforeG c a) :=
  (pathG (fstAux c a) (sndAux c a)).trans
    (pathB a c.e c.s c.d (F c a) (G c a))

theorem finalG (c : Data A) (a : T A) (k : Nat) :
    WeakHead.Head (beforeG c a ·ₗ index c k)
      (item c a (k+1) (a ·ₗ twice c k) ·ₗ gAt c a k) := by
  unfold beforeG b2
  apply fire
  simp only [w,sub,cancel,plug]
  rfl

variable {c : Data A} {k : Nat} {a M N R U V Z : T A}

theorem already {b : T (Option A)} (h : Path (lam b) p) : lam b = p := by
  cases h with
  | refl => rfl
  | step a => cases a

theorem trRed (tr : Trace i m n) : Red m n := by
  induction tr with
  | refl => exact .refl
  | step a _ ih => exact .step a.par ih

theorem block (r : Trace i (stage c a k M R) Z) :
    (∃ v, Z = v ·ₗ M ·ₗ R ∧ Red (fAt c a k) v) ∨ Z = lam (row c a k M) ·ₗ R ∨
    ∃ j, j < i ∧ Trace j (stage c a k (a ·ₗ entry c k) (item c a (k+1) M ·ₗ R)) Z := by
  rcases cut (reachRow c a k M) r with ⟨u,rfl,h,t⟩ | ⟨j,l,f⟩
  · rcases cut (reachF c a k) h with ⟨v,rfl,g,_⟩ | ⟨_,_,u⟩
    · exact .inl ⟨_,rfl,trRed g⟩
    · have g := stop u
      rw [g] at t
      exact .inr (.inl (congrArg (fun f => f ·ₗ R) (g.trans (already t))))
  · rw [fill] at f
    exact .inr (.inr ⟨j,l,f⟩)

inductive Travel (c : Data A) (a : T A) (k : Nat) : T A → T A → T A → T A → Prop where
  | refl {M R : T A} : Travel c a k M R M R
  | more {M N R U : T A} :
      Travel c a k (a ·ₗ entry c k) (item c a (k+1) M ·ₗ R) N U → Travel c a k M R N U

theorem stopped {i : Nat} {M R : T A} (r : Trace i (stage c a k M R) Z) :
    ∃ N U, Travel c a k M R N U ∧
      ((∃ v, Z = v ·ₗ N ·ₗ U ∧ Red (fAt c a k) v) ∨ Z = lam (row c a k N) ·ₗ U) := by
  rcases block r with h | h | ⟨j,l,e⟩
  · exact ⟨_,_,.refl,.inl h⟩
  · exact ⟨_,_,.refl,.inr h⟩
  · obtain ⟨_,_,t,p⟩ := stopped e
    exact ⟨_,_,.more t,p⟩
termination_by i

inductive View (c : Data A) (a : T A) (k : Nat) (M : T A) : T A → Prop where
  | visible {v N : T A} :
      Red (fAt c a k) v → Red M N → View c a k M (v ·ₗ N)
  | pending {b : T (Option A)} :
      Red (row c a k M) b → View c a k M (lam b)

theorem stageCases (h : Red (stage c a k M R) Z) :
    ∃ N U v t, Travel c a k M R N U ∧ Z = v ·ₗ t ∧ View c a k N v ∧ Red U t := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  obtain ⟨_,_,t,u⟩ := stopped d
  rcases u with ⟨v,rfl,f⟩ | rfl
  · cases r with
    | app l g =>
      cases l with
      | app j l2 => exact ⟨_,_,_,_,t,rfl,.visible (f.trans j.red) l2,g⟩
  · cases r with
    | app l g =>
      cases l with
      | lam z => exact ⟨_,_,_,_,t,rfl,.pending z,g⟩

theorem noLam {b : T (Option A)} (h : Red (stage c a k M R) (lam b)) :
    False := by
  obtain ⟨_,_,_,_,_,e,_⟩ := stageCases h
  cases e

theorem nonempty (h : Red (item c a (k+1) M ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Red (item c a (k+1) M) v ∧ Red R t := by
  generalize e : item c a (k+1) M = u at h
  have inert : ∀ b, ¬ Red u (lam b) := by
    rw [←e]
    exact fun _ g => noLam g
  clear e
  generalize eq : u ·ₗ R = x at h
  induction h generalizing u R with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | step g _ ih =>
    cases eq
    cases g with
    | root => exact (inert _ .refl).elim
    | app l r =>
      obtain ⟨_,_,w,j,k⟩ := ih _ (fun _ t => inert _ (.step l t)) rfl
      exact ⟨_,_,w,.step l j,.step r k⟩

theorem gCases (h : Red (gAt c a k) Z) :
    (∃ v t b, Z = v ·ₗ t ∧ Red v (lam b)) ∨
    Red (item c a (k+1) (a ·ₗ twice c k) ·ₗ gAt c a k) Z := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  rcases cut (reachG c a) d with ⟨u,rfl,_,l⟩ | ⟨_,_,t⟩
  · cases r with
    | app j _ =>
      obtain ⟨_,x,y⟩ := j.red.confluent l.red
      obtain ⟨_,rfl,_⟩ := Shorten.binder y
      exact .inl ⟨_,_,_,rfl,x⟩
  · right
    have eq := (WeakHead.Head.root (x := index c k)).det (finalG c a k)
    rw [eq] at t
    exact (trRed t).trans r.red


theorem viewRed (v : View c a k M V) : Red (op c a k M) V := by
  cases v with
  | visible e f => exact e.app f
  | pending e => exact (reachRow _ _ _ _).red.trans (.lam e)
theorem wOp (c : Data A) (a : T A) (k : Nat) (M : T A) :
    w (op c a k M) = op (lift c) (w a) k (w M) := by
  simp only [op,wApp,wF]
theorem dropW (m n : T A) (r : Red (w m) (w n)) : Red m n := by
  have t := r.map (fun h => h.subst (fun x => Par.refl (plug (lam (var none)) x)))
  simp only [w,cancel] at t
  exact t

theorem varArg {x : A} (h : Red (var x ·ₗ m) Z) :
    ∃ n, Z = var x ·ₗ n ∧ Red m n := by
  obtain ⟨_,p,r⟩ := factor h
  cases p with
  | step j => cases j with | left j => cases j
  | refl =>
    cases r with
    | app e t => cases e; exact ⟨_,rfl,t⟩

/- Ordered reading, retaining all literal wrappers. Aligned words compare at
   the originally submitted syntax tree, including unconsumed stage binders. -/
variable {z : A} {d X Y S : T A}
def Zero (m : T A) := ∀ b, ¬ Red m (lam b)
theorem betaRen (r : A → B) (h : Beta m n) : Beta (ren r m) (ren r n) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  exact churchRosser.mpr ⟨_,u.map (fun p => p.rename r),v.map (fun p => p.rename r)⟩
def down (z : A) (i : Option A) := i.getD z
theorem downW (z : A) (m : T A) : ren (down z) (w m) = m := by
  rw [w,renRen]
  rw [BohmSeed.renAsSub]
  exact subId m

structure Reading (A : Type) where
  head : List (T A)
  stage : List (T A)
  tail : List (T A)
noncomputable def scan {A : Type} (z : A) : T A → Reading A
  | var _ => ⟨[],[],[]⟩
  | lam b => ⟨(scan (some z) b).stage.map (ren (down z)),[],[]⟩
  | x ·ₗ y => by
    classical
    exact ⟨[y],(scan z x).head ++ (scan z y).tail,
      if Zero x then (scan z x).stage ++ (scan z y).tail else []⟩
noncomputable def Hd (z : A) (x : T A) := (scan z x).head
noncomputable def St (z : A) (x : T A) := (scan z x).stage
noncomputable def Tl (z : A) (x : T A) := (scan z x).tail
theorem hdA (z : A) (x y : T A) : Hd z (x ·ₗ y) = [y] := by rw [Hd,scan]
theorem hdL (z : A) (x : T (Option A)) :
    Hd z (lam x) = (St (some z) x).map (ren (down z)) := by rw [Hd,scan,St]
theorem stA (z : A) (x y : T A) :
    St z (x ·ₗ y) = Hd z x ++ Tl z y := by rw [St,scan,Hd,Tl]
theorem tlA (z : A) (x y : T A) (p : Zero x) :
    Tl z (x ·ₗ y) = St z x ++ Tl z y := by
  simp only [Tl,scan,p,if_true,St]
theorem tlStop (z : A) (x y : T A) (p : ¬Zero x) : Tl z (x ·ₗ y) = [] := by
  simp only [Tl,scan,p,if_false]
theorem bounded (z : A) (x : T A) :
    (∀ m ∈ Hd z x, nodes m < nodes x) ∧ (∀ m ∈ St z x, nodes m < nodes x) ∧
    (∀ m ∈ Tl z x, nodes m < nodes x) := by
  induction x with
  | var => simp [Hd,St,Tl,scan]
  | lam x g =>
    refine ⟨?_,by simp [St,scan],by simp [Tl,scan]⟩
    intro m t
    rw [hdL] at t
    obtain ⟨u,i,rfl⟩ := List.mem_map.mp t
    have := (g (some z)).2.1 u i
    rw [nodesRen,nodes]; omega
  | app x y g h =>
    obtain ⟨i,j,_⟩ := g z
    have l := (h z).2.2
    refine ⟨?_,?_,?_⟩
    · intro m t; rw [hdA,List.mem_singleton] at t; rw [t,nodes]; omega
    · intro m t; rw [stA] at t
      rcases List.mem_append.mp t with p|q
      · have := i m p; rw [nodes]; omega
      · have := l m q; rw [nodes]; omega
    · intro m t
      by_cases a : Zero x
      · rw [tlA _ _ _ a] at t
        rcases List.mem_append.mp t with p|q
        · have := j m p; rw [nodes]; omega
        · have := l m q; rw [nodes]; omega
      · rw [tlStop _ _ _ a] at t; cases t
#print axioms bounded


/- Segment d M l r removes an initial string of d fillers, a reduct of M,
   and some more d fillers from l, leaving r verbatim. -/
variable {l r u v : List (T A)}
def Plain (d : T A) (l : List (T A)) := ∀ n ∈ l, Beta n d
def Segment (d M : T A) (l r : List (T A)) :=
  ∃ h m t, l = h ++ m :: (t ++ r) ∧ Plain d h ∧ Red M m ∧ Plain d t
def Uniform (d : T A) (c : Data A) (a : T A) :=
  (∀ k, Beta (a ·ₗ entry c k) d) ∧ (∀ k, Beta (a ·ₗ twice c (k+1)) d)
theorem uniW (h : Uniform d c a) : Uniform (w d) (lift c) (w a) := by
  constructor
  · intro j; have g := betaRen some (h.1 j)
    change Beta (w _) _ at g
    rwa [wApp,wEntry] at g
  · intro j; have g := betaRen some (h.2 j)
    change Beta (w _) _ at g
    simp only [twice,wApp,wInd] at g
    exact g
theorem plainNil : Plain d [] := fun _ h => nomatch h
theorem plainApp (p : Plain d l) (q : Plain d r) : Plain d (l ++ r) := by
  intro i h
  exact (List.mem_append.mp h).elim (p i) (q i)
theorem plainCons (p : Beta M d) (q : Plain d l) : Plain d (M :: l) := by
  intro i h
  rcases List.mem_cons.mp h with rfl|e
  · exact p
  · exact q _ e
theorem plainDown (p : Plain (w d) u') (z : A) : Plain d (u'.map (ren (down z))) := by
  intro i h
  obtain ⟨j,e,rfl⟩ := List.mem_map.mp h
  have t := betaRen (down z) (p _ e)
  rwa [downW] at t
theorem segMore (s : Segment d M l []) (r : List (T A)) :
    Segment d M (l ++ r) r := by
  obtain ⟨a,b,t,rfl,g,h,p⟩ := s
  exact ⟨_,_,_,by simp only [List.append_nil,List.append_assoc,List.cons_append],g,h,p⟩
theorem segPlain (s : Segment d M l r) (g : Beta M d) (h : Plain d r) :
    Plain d l := by
  obtain ⟨_,m,_,rfl,i,j,p⟩ := s
  exact plainApp i (plainCons (j.sound.symm.trans g) (plainApp p h))
theorem segPre (s : Segment d M l r) (g : Beta M d) (h : Segment d X r u) :
    Segment d X l u := by
  obtain ⟨a,m,b,rfl,i,j,p⟩ := s
  obtain ⟨a',m',b',rfl,t,k,w⟩ := h
  refine ⟨a ++ m :: (b ++ a'),m',b',?_,plainApp i (plainCons (j.sound.symm.trans g)
    (plainApp p t)),k,w⟩
  simp only [List.append_assoc,List.cons_append]
theorem segDown {l : List (T (Option A))} (z : A)
    (s : Segment (w d) (w M) l []) : Segment d M (l.map (ren (down z))) [] := by
  obtain ⟨a,b,t,rfl,g,h,p⟩ := s
  have v := h.map (fun x => x.rename (down z))
  rw [downW] at v
  exact ⟨_,_,_,by simp only [List.map_append,List.map_cons,List.map_nil],plainDown g z,v,plainDown p z⟩

def StagesAt (z : A) (Z : T A) :=
  ∀ {d c a k M R}, Uniform d c a → Red (stage c a k M R) Z →
    ∃ r, Red R r ∧ nodes r ≤ nodes Z ∧ Segment d M (St z Z) (Tl z r)
def TailsAt (z : A) (Z : T A) :=
  ∀ {d c a k}, Uniform d c a → Red (gAt c a (k+1)) Z → Plain d (Tl z Z)
def Shorter (n : Nat) :=
  ∀ {A : Type} {z : A} {Z : T A}, nodes Z < n → StagesAt z Z ∧ TailsAt z Z
theorem throughItem {j : Nat} (h : Shorter j) (z : A) (u : Uniform d c a)
    (p : Red (item c a (k+1) M) V) (sm : nodes V < j) : Segment d M (St z V) [] := by
  obtain ⟨r,g,b,l,m,t,e,q,w,y⟩ := (h (z:=z) sm).1 u p
  have z1 : Plain d (Tl z r) := (h (Nat.lt_of_le_of_lt b sm)).2 u g
  exact ⟨l,m,t ++ Tl z r,by rw [List.append_nil]; exact e,q,w,plainApp y z1⟩
theorem zeroStage (p : Red (item c a k M) V) : Zero V :=
  fun _ t => noLam (p.trans t)
theorem traverse {j : Nat} (h : Shorter j) (z : A) (u : Uniform d c a)
    (b : Travel c a k M R N S) (p : Red S U) (t : Segment d N l [])
    (sm : nodes U ≤ j) :
    ∃ r, Red R r ∧ nodes r ≤ nodes U ∧ Segment d M (l ++ Tl z U) (Tl z r) := by
  induction b with
  | refl => exact ⟨_,p,Nat.le_refl _,segMore t _⟩
  | @more m n r _ _ ih =>
    obtain ⟨v,g,q,e⟩ := ih p t
    obtain ⟨x,y,rfl,s,f⟩ := nonempty g
    rw [nodes] at q
    have d1 := throughItem h z u s (by omega)
    rw [tlA _ _ _ (zeroStage s)] at e
    exact ⟨_,f,by omega,segPre e (u.1 _) (segMore d1 _)⟩


theorem readHead {j : Nat} (h : Shorter j) (z : A) (u : Uniform d c a)
    (b : View c a k M V) (sm : nodes V ≤ j) : Segment d M (Hd z V) [] := by
  cases b with
  | visible _ l =>
    rw [hdA]
    exact ⟨[],_,[],rfl,plainNil,l,plainNil⟩
  | @pending v t =>
    rw [nodes] at sm
    rw [hdL]
    apply segDown
    rw [openRow] at t
    obtain ⟨r,g,m,e⟩ := (h (z:=some z) (Z:=v) (by omega)).1 (uniW u) t
    obtain ⟨x,y,rfl,s,f⟩ := nonempty g
    rw [nodes] at m
    have d1 := throughItem h (some z) (uniW u) s (by omega)
    rw [tlA _ _ _ (zeroStage s)] at e
    have eq : y = var none := by
      have g : Rigid (var (A := Option A) none) := by intro n t; cases t; rfl
      exact g.eq f
    subst y
    have eq : Tl (some z) (var none) = [] := by rw [Tl,scan]
    rw [eq,List.append_nil] at e
    exact segPre e ((uniW u).1 _) d1
theorem readStage (h : Shorter (nodes Z)) (z : A) : StagesAt z Z := by
  intro d c a k M R u e
  obtain ⟨n,s,v,t,r,rfl,f,b⟩ := stageCases e
  obtain ⟨x,g,l,w⟩ := traverse h z u r b (readHead h z u f (by rw [nodes]; omega))
    (by rw [nodes]; omega)
  exact ⟨_,g,by rw [nodes]; omega,by rw [stA]; exact w⟩
theorem readTail (h : Shorter (nodes Z)) (z : A) : TailsAt z Z := by
  intro d c a k u e
  rcases gCases e with ⟨v,t,b,rfl,r⟩|r
  · rw [tlStop _ _ _ (fun g => g _ r)]
    exact plainNil
  · obtain ⟨x,y,rfl,s,f⟩ := nonempty r
    rw [tlA _ _ _ (zeroStage s)]
    have d1 := throughItem h z u s (by rw [nodes]; omega)
    exact plainApp (segPlain d1 (u.2 _) plainNil) ((h (by rw [nodes]; omega)).2 u f)
theorem readAll {A : Type} (z : A) (Z : T A) : StagesAt z Z ∧ TailsAt z Z := by
  have t : Shorter (nodes Z) := by
    intro K i x h
    exact readAll i x
  exact ⟨readStage t z,readTail t z⟩
termination_by nodes Z
#print axioms readAll


/- Remainder of a level-0 reading, allowing arbitrary back programs. -/
def Rest (d Q : T A) (l : List (T A)) := ∀ n ∈ l, Beta n d ∨ Red Q n
def back (c : Data A) (a : T A) := a ·ₗ twice c 0
theorem restApp (p : Rest d X l) (q : Rest d X r) : Rest d X (l ++ r) := by
  intro i h
  exact (List.mem_append.mp h).elim (p i) (q i)
theorem plainRest (p : Plain d l) (X : T A) : Rest d X l := fun _ h => .inl (p _ h)
theorem segRest (p : Segment d X l []) : Rest d X l := by
  obtain ⟨a,b,t,rfl,g,h,e⟩ := p
  apply restApp (plainRest g _)
  rw [List.append_nil]
  intro i v
  rcases List.mem_cons.mp v with rfl|f
  · exact .inr h
  · exact .inl (e _ f)
theorem backRead {A : Type} {d a Z : T A} {c : Data A} (z : A) (u : Uniform d c a) (e : Red (gAt c a 0) Z) :
    Rest d (back c a) (Tl z Z) := by
  rcases gCases e with ⟨v,t,b,rfl,r⟩|r
  · rw [tlStop _ _ _ (fun g => g _ r)]
    exact plainRest plainNil _
  · obtain ⟨x,y,rfl,s,f⟩ := nonempty r
    rw [tlA _ _ _ (zeroStage s)]
    have sh : Shorter (nodes (x ·ₗ y)) := fun {_} {_} {_} _ => readAll _ _
    have d1 := throughItem sh z u s (by rw [nodes]; omega)
    have h : nodes y < nodes (x ·ₗ y) := by rw [nodes]; omega
    exact restApp (segRest d1) (backRead z u f)
termination_by nodes Z

def Word (d M Q : T A) (l : List (T A)) :=
  ∃ h m t, l = h ++ m :: t ∧ Plain d h ∧ Red M m ∧ Rest d Q t
theorem whole (z : A) (u : Uniform d c a) (e : Red (item c a 0 M) Z) :
    Word d M (back c a) (St z Z) := by
  obtain ⟨t,f,_,l,x,r,k,p,i,j⟩ := (readAll z Z).1 u e
  exact ⟨_,_,_,k,p,i,restApp (plainRest j _) (backRead z u f)⟩

noncomputable def first (d : T A) (l : List (T A)) := by
  classical
  exact l.find? (fun x => decide (¬Beta x d))
theorem firstNil (d : T A) : first d [] = none := rfl
theorem firstFiller (h : Beta m d) (l : List (T A)) : first d (m::l) = first d l := by
  simp [first,List.find?,h]
theorem firstHit (h : ¬Beta m d) (l : List (T A)) : first d (m::l) = some m := by
  simp [first,List.find?,h]
theorem skip (p : Plain d l) (u : List (T A)) : first d (l ++ u) = first d u := by
  induction l with
  | nil => rfl
  | cons m l t =>
    rw [List.cons_append,firstFiller (p m (by simp))]
    exact t (fun i h => p _ (List.mem_cons_of_mem _ h))
theorem select (e : Word d M X l) (h : ¬ Beta M d) :
    ∃ n, first d l = some n ∧ n ∈ l ∧ Red M n := by
  obtain ⟨a,m,t,rfl,p,u,_⟩ := e
  have g : ¬Beta m d := fun j => h (u.sound.trans j)
  exact ⟨_,by rw [skip p,firstHit g],by simp,u⟩
theorem restFirst (e : Rest d X l) (f : first d l = some m) : Red X m := by
  induction l with
  | nil => cases f
  | cons n l t =>
    by_cases h : Beta n d
    · rw [firstFiller h] at f
      exact t (fun i b => e _ (List.mem_cons_of_mem _ b)) f
    · rw [firstHit h] at f
      cases Option.some.inj f
      exact (e _ (by simp)).resolve_left h
theorem backup (e : Word d M X l) (h : Beta M d) (t : first d l = some m) :
    Red X m := by
  obtain ⟨a,n,r,rfl,p,u,v⟩ := e
  rw [skip p,firstFiller (u.sound.symm.trans h)] at t
  exact restFirst v t
#print axioms whole
#print axioms backup


/- Abstracting the list binder. No lambda requirement on the old argument
   beyond being inequivalent to the common filler. -/
def Row (c : Data A) (d : T A) :=
  (∀ k, Beta (entry c k) d) ∧ (∀ k, Beta (twice c (k+1)) d)
def wrap (x : T A) := var none ·ₗ w x
theorem uniBinder (h : Row c d) : Uniform (wrap d) (lift c) (var none) := by
  constructor
  · intro j
    have q : Beta (w (entry c j)) (w d) := betaRen some (h.1 j)
    rw [wEntry] at q
    exact .app .refl q
  · intro j
    have q : Beta (w (twice c (j+1))) (w d) := betaRen some (h.2 j)
    simp only [twice,wApp,wInd] at q
    exact .app .refl q
theorem wrapBeta (h : Beta m n) : Beta (wrap m) (wrap n) :=
  .app .refl (betaRen some h)
theorem noWrap (h : ¬Beta m n) : ¬Beta (wrap m) (wrap n) := by
  intro t
  obtain ⟨_,u,v⟩ := churchRosser.mp t
  obtain ⟨_,rfl,i⟩ := varArg u
  obtain ⟨_,e,j⟩ := varArg v
  cases (app.inj e).2
  obtain ⟨_,l,rfl⟩ := unrename _ i
  exact h (l.sound.trans (dropW _ _ j).sound.symm)
theorem backWrap (c : Data A) : back (lift c) (var none) = wrap (twice c 0) := by
  simp only [back,wrap,twice,wApp,wInd]
  rfl
def Chosen (d : T A) (Y : T (Option A)) (x : T A) :=
  first (wrap d) (St none Y) = some (wrap x)
theorem choice {Y : T (Option A)} (h : Row c d) (e : Red (list c M) (lam Y))
    (p : ¬ Beta M d) :
    ∃ x, Chosen d Y x ∧ Red M x ∧ nodes x < nodes (lam Y) := by
  obtain ⟨_,eq,i⟩ := Shorten.binder e
  cases lam.inj eq
  obtain ⟨_,g,t,r⟩ := select (whole none (uniBinder h) i) (noWrap p)
  obtain ⟨_,rfl,l⟩ := varArg r
  obtain ⟨x,u,rfl⟩ := unrename _ l
  have sm := (bounded none Y).2.1 _ t
  exact ⟨_,g,u,by simp only [nodes,nodesRen] at *; omega⟩
theorem choiceUnique {Y : T (Option A)} (u : Chosen d Y m) (v : Chosen d Y n) : m = n :=
  by
    have e := congrArg (sub (plug (lam (var none)))) (app.inj (Option.some.inj (u.symm.trans v))).2
    simpa only [w,cancel] using e
theorem chosenOld {Y : T (Option A)} (h : Row c d) (e : Red (list c M) (lam Y))
    (p : ¬ Beta M d) (f : Chosen d Y x) : Red M x := by
  obtain ⟨_,j,i,_⟩ := choice h e p
  cases choiceUnique f j
  exact i
theorem chosenBack {Y : T (Option A)} (h : Row c d) (e : Red (list c M) (lam Y))
    (p : Beta M d) (f : Chosen d Y x) : Red (twice c 0) x := by
  obtain ⟨_,eq,i⟩ := Shorten.binder e
  cases lam.inj eq
  have t := backup (whole none (uniBinder h) i) (wrapBeta p) f
  rw [backWrap] at t
  obtain ⟨_,q,g⟩ := varArg t
  cases (app.inj q).2
  exact dropW _ _ g
theorem compare {e : Data A} (u : Row c d) (v : Row e d)
    (p : ¬Beta M d) (q : ¬Beta N d) (l : Red (list c M) Z) (r : Red (list e N) Z) :
    ∃ x, Red M x ∧ Red N x ∧ nodes x < nodes Z := by
  obtain ⟨Y,rfl,_⟩ := Shorten.binder l
  obtain ⟨_,g,h,t⟩ := choice u l p
  exact ⟨_,h,chosenOld v r q g,t⟩
theorem compareBack {e : Data A} (u : Row c d) (v : Row e d)
    (p : ¬Beta M d) (q : Beta N d) (l : Red (list c M) Z) (r : Red (list e N) Z) :
    ∃ x, Red M x ∧ Red (twice e 0) x ∧ nodes x < nodes Z := by
  obtain ⟨Y,rfl,_⟩ := Shorten.binder l
  obtain ⟨_,g,h,t⟩ := choice u l p
  exact ⟨_,h,chosenBack v r q g,t⟩
#print axioms choice
#print axioms compare
#print axioms compareBack


end FrontierResearch.FirstLive


```
