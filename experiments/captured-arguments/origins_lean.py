"""Check faithful labels and full price trees with arbitrary tag reductions."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

prefix = StringIO()
with redirect_stdout(prefix):
    runpy.run_path(str(Path(__file__).with_name("sites_lean.py")))
print("import FrontierResearch.JoinCost.Expose")
print(prefix.getvalue().split("#print axioms Sites.charge")[0])
print("end Driver\nend Sites")

print(r"""open FrontierResearch FrontierResearch.T FrontierResearch.Recurrence FrontierResearch.Bohm

set_option autoImplicit false
namespace Tagged
variable {A B : Type} {c : A} {b : B} {m n p q : T A}

-- c marks ordinary applications. A dummy lambda consumes it before the real one.
def put : {A : Type} → A → T A → T A
  | _, _, var x => var x
  | _, c, app u v => app (app (put c u) (var c)) (put c v)
  | _, c, lam u => lam (ren some (lam (put (some c) u)))

def tag (t : Closed) : Closed := lam (put none (closedIn t))

theorem putRen (m : T A) (r : A → B) :
    put (r c) (ren r m) = ren r (put c m) := by
  induction m generalizing B with
  | var => rfl
  | app _ _ ih jh => simp only [ren,put,ih,jh]
  | lam _ ih =>
    simp only [ren,put,renRen]
    rw [show some (r c) = Option.map r (some c) from rfl, ih]
    congr 2
    rw [renRen]
    congr 1
    funext x
    cases x <;> rfl

theorem shift {f : A → T B} (m : T A) :
    sub (up f) (ren some m) = ren some (sub f m) := by
  rw [subRen,renSub]; rfl

theorem putSub (m : T A) (f : A → T B) (d : f c = var b) :
    put b (sub f m) = sub (fun x => put b (f x)) (put c m) := by
  induction m generalizing B with
  | var => rfl
  | app _ _ ih jh => simp only [sub, put, d, ih _ d, jh _ d]
  | @lam A u ih =>
    have e : up f (some c) = var (some b) := by rw [up,d]; rfl
    have w : (fun x => put (some b) (up f x)) = up (fun x => put b (f x)) := by
      funext x
      cases x with
      | none => rfl
      | some x => exact putRen (f x) some
    rw [sub,put,put,sub,shift,sub,ih _ e,w]

theorem forward (h : Beta m n) (c : A) : Beta (put c m) (put c n) := by
  induction h with
  | refl => exact .refl
  | symm _ ih => exact .symm (ih c)
  | trans _ _ ih jh => exact .trans (ih c) (jh c)
  | app _ _ ih jh => exact .app (.app (ih c) .refl) (jh c)
  | lam _ ih => exact .lam (Factor.weaken (.lam (ih (some c))) some)
  | @root A m v =>
    rw [put,put,putSub m (plug v) (c := some c) (b := c) rfl]
    have d : (fun x => put c (plug v x)) = plug (put c v) := by
      funext x; cases x <;> rfl
    rw [d]
    apply Beta.trans (Beta.app Beta.root .refl)
    rw [cancel]
    exact .root

-- The last constructor is the residual of an application after just the dummy step.
inductive Reads : {A : Type} → A → T A → T A → Prop where
  | name {A : Type} {c : A} {x : A} : Reads c (var x) (var x)
  | ap {A : Type} {c : A} {u v l r : T A} :
      Reads c u l → Reads c v r → Reads c (app (app u (var c)) v) (app l r)
  | fn {A : Type} {c : A} {u v : T (Option A)} :
      Reads (some c) u v → Reads c (lam (ren some (lam u))) (lam v)
  | pending {A : Type} {c : A} {u l : T (Option A)} {v r : T A} :
      Reads (some c) u l → Reads c v r → Reads c (app (lam u) v) (app (lam l) r)

theorem start (m : T A) (c : A) : Reads c (put c m) m := by
  induction m with
  | var => exact .name
  | app _ _ l r => exact .ap (l _) (r _)
  | lam _ ih => exact .fn (ih _)

theorem Reads.renamed (h : Reads c m n) (s : A → B) :
    Reads (s c) (ren s m) (ren s n) := by
  induction h generalizing B with
  | name => exact .name
  | ap _ _ l r => exact .ap (l _) (r _)
  | pending _ _ l r => exact .pending (l (Option.map s)) (r _)
  | @fn A c u v _ ih =>
    have e : ren (Option.map s) (ren some (lam u)) =
        ren some (lam (ren (Option.map s) u)) := by
      change _ = ren some (ren s (lam u))
      rw [renRen,renRen]; rfl
    rw [ren,e]
    exact .fn (ih (Option.map s))

theorem upPair {f g : A → T B} (e : ∀ x, Reads b (f x) (g x)) :
    ∀ x, Reads (some b) (up f x) (up g x) := by
  rintro (_|x)
  · exact .name
  · exact (e x).renamed some

theorem Reads.fill (h : Reads c m n) {f g : A → T B}
    (d : f c = var b) (e : ∀ x, Reads b (f x) (g x)) :
    Reads b (sub f m) (sub g n) := by
  induction h generalizing B with
  | name => exact e _
  | ap _ _ ih jh =>
    simp only [sub,d]
    exact .ap (ih d e) (jh d e)
  | fn _ ih =>
    rw [sub,shift,sub]
    exact .fn (ih (by rw [up,d]; rfl) (upPair e))
  | pending _ _ ih jh =>
    exact .pending (ih (by rw [up,d]; rfl) (upPair e)) (jh d e)

theorem Reads.contract {u v : T (Option A)} (a : Reads (some c) u v) (k : Reads c m n) :
    Reads c (sub (plug m) u) (sub (plug n) v) := by
  apply a.fill (f := plug m) (g := plug n) (b := c) rfl
  rintro (_ | x)
  · exact k
  · exact .name

theorem Reads.step (a : Reads c m n) (r : Par m p) :
    ∃ v, Par n v ∧ Reads c p v := by
  induction a with
  | name => cases r; exact ⟨_,.var _,.name⟩
  | @fn A c u v _ ih =>
    cases r with
    | lam g =>
      obtain ⟨w,k,rfl⟩ := unrenameStep (lam u) g
      cases k with
      | lam l =>
        obtain ⟨_,s,t⟩ := ih l
        exact ⟨_,.lam s,.fn t⟩
  | ap _ _ ih jh =>
    cases r with
    | app l d =>
      obtain ⟨_,q,e⟩ := jh d
      cases l with
      | app y z =>
        cases z
        obtain ⟨_,v,w⟩ := ih y
        exact ⟨_,.app v q,.ap w e⟩
      | root y z =>
        cases z
        obtain ⟨_,v,w⟩ := ih (.lam y)
        cases w with
        | fn t =>
          rw [cancel]
          exact ⟨_,.app v q,.pending t e⟩
  | pending _ _ ih jh =>
    cases r with
    | app l d =>
      cases l with
      | lam g =>
        obtain ⟨_,p,a⟩ := ih g
        obtain ⟨_,q,b⟩ := jh d
        exact ⟨_,.app (.lam p) q,.pending a b⟩
    | root g d =>
      obtain ⟨_,p,a⟩ := ih g
      obtain ⟨_,q,b⟩ := jh d
      exact ⟨_,.root p q,.contract a b⟩

theorem Reads.follow (a : Reads c m n) (r : Red m p) :
    ∃ v, Red n v ∧ Reads c p v := by
  induction r generalizing n with
  | refl => exact ⟨_,.refl,a⟩
  | step b _ ih =>
    obtain ⟨_,d,x⟩ := a.step b
    obtain ⟨_,e,y⟩ := ih x
    exact ⟨_,.step d e,y⟩

theorem Reads.unique (a : Reads c m n) (w : Reads c m p) : n = p := by
  induction a with
  | name => cases w; rfl
  | ap _ _ ih jh =>
    cases w with
    | ap l r => rw [ih l,jh r]
  | @fn A c u v _ ih =>
    generalize d : ren some (lam u) = z at w
    cases w with
    | @fn _ _ k _ t =>
      have e := congrArg (sub (plug (var c))) d
      rw [cancel,cancel] at e
      cases e
      rw [ih t]
  | pending _ _ ih jh =>
    cases w with
    | pending l r => rw [ih l,jh r]

theorem reflect (a : Beta (put c m) (put c n)) : Beta m n := by
  obtain ⟨_,x,y⟩ := churchRosser.mp a
  obtain ⟨_,g,b⟩ := (start _ _).follow x
  obtain ⟨_,h,d⟩ := (start _ _).follow y
  cases b.unique d
  exact g.sound.trans h.sound.symm

theorem under {m : T (Option A)} (d : Red (lam m) p) :
    ∃ u, p = lam u ∧ Red m u := by
  generalize h : lam m = x at d
  induction d generalizing m with
  | refl => exact ⟨_,h.symm,.refl⟩
  | step a _ ih =>
    cases h
    cases a with
    | lam g =>
      obtain ⟨_,e,v⟩ := ih rfl
      exact ⟨_,e,.step g v⟩

theorem faithful {x y : Closed} : Beta (tag x) (tag y) ↔ Beta x y := by
  constructor
  · intro d
    obtain ⟨_,l,r⟩ := churchRosser.mp d
    obtain ⟨_,e,a⟩ := under l
    obtain ⟨_,g,b⟩ := under r
    cases e.symm.trans g
    have p := reflect (a.sound.trans b.sound.symm)
    obtain ⟨_,m,n⟩ := churchRosser.mp p
    obtain ⟨u,d,h⟩ := unrename x m
    obtain ⟨v,k,i⟩ := unrename y n
    have hi : (closedIn u : T (Option Empty)) = closedIn v := h.symm.trans i
    have e := congrArg (sub (plug x)) hi
    rw [closedSub,closedSub,closedSelf,closedSelf] at e
    cases e
    exact d.sound.trans k.sound.symm
  · intro h
    exact .lam (forward (Factor.weaken h Empty.elim) none)

-- At every subterm either some external name is present, or it reaches a binder.
def Uses {A : Type} (x : A) : T A → Prop
  | var y => x = y
  | app u v => Uses x u ∨ Uses x v
  | lam u => Uses (some x) u

theorem Uses.renamed (r : A → B) (d : Uses c m) : Uses (r c) (ren r m) := by
  induction m generalizing B with
  | var => exact congrArg r d
  | app _ _ l k => exact Or.imp (l r) (k r) d
  | lam _ ih => exact ih (Option.map r) d

def Bare (u : T A) : Prop :=
  (∃ x, Red u (var x)) ∨ ∃ b, Red u (lam b)

theorem eraseLet {u : T (Option A)} (l : Bare u) (r : Bare m) :
    Bare (app (lam u) m) := by
  rcases l with ⟨x,d⟩|⟨x,d⟩
  · have e := ((Red.app d.lam (Red.refl (m := m)))).trans
      (.step (.root (.refl _) (.refl _)) .refl)
    cases x with
    | none =>
      change Red (app (lam u) m) m at e
      rcases r with ⟨_,a⟩|⟨_,a⟩
      · exact .inl ⟨_,e.trans a⟩
      · exact .inr ⟨_,e.trans a⟩
    | some x => exact .inl ⟨x,e⟩
  · exact .inr ⟨_, (Red.app d.lam (Red.refl (m := m))).trans
        (.step (.root (.refl _) (.refl _)) .refl)⟩

theorem Reads.bare (h : Reads c m n) (d : ¬Uses c m) : Bare m := by
  induction h with
  | name => exact .inl ⟨_,.refl⟩
  | ap => exact (d (.inl (.inr rfl))).elim
  | fn => exact .inr ⟨_,.refl⟩
  | pending _ _ l r =>
    exact eraseLet (l (fun a => d (.inl a))) (r (fun a => d (.inr a)))

def OK (m : T A) : Prop := (∃ x, Uses x m) ∨ Bare m
def Safe : {A : Type} → T A → Prop
  | _, var _ => True
  | _, app u v => OK (app u v) ∧ Safe u ∧ Safe v
  | _, lam u => Safe u

theorem Bare.renamed (h : Bare m) (r : A → B) : Bare (ren r m) := by
  rcases h with ⟨_,d⟩|⟨_,d⟩
  · exact .inl ⟨_,d.map (f := ren r) (fun e => e.rename r)⟩
  · exact .inr ⟨_,d.map (f := ren r) (fun e => e.rename r)⟩

theorem Safe.renamed (h : Safe m) (r : A → B) : Safe (ren r m) := by
  induction m generalizing B with
  | var => trivial
  | lam _ ih => exact ih h (Option.map r)
  | app _ _ ih jh =>
    refine ⟨?_,ih h.2.1 r,jh h.2.2 r⟩
    rcases h.1 with ⟨_,d⟩|g
    · exact .inl ⟨_,Uses.renamed r d⟩
    · exact .inr (g.renamed r)

theorem Reads.safe (h : Reads c m n) : Safe m := by
  induction h with
  | name => trivial
  | @ap A c _ _ _ _ _ _ ih jh =>
    exact ⟨.inl ⟨c,.inl (.inr rfl)⟩,⟨.inl ⟨c,.inr rfl⟩,ih,True.intro⟩,jh⟩
  | @fn A c u v _ ih =>
    have g : Safe (lam u) := ih
    exact g.renamed some
  | @pending A c u l v r p q ih jh =>
    refine ⟨?_,ih,jh⟩
    by_cases d : Uses c (app (lam u) v)
    · exact .inl ⟨_,d⟩
    · exact .inr ((Reads.pending p q).bare d)

theorem quiet {x y : Closed} (h : Red (tag x) y) : Safe y := by
  obtain ⟨v,rfl,a⟩ := under h
  obtain ⟨_,_,r⟩ := (start _ _).follow a
  exact r.safe

theorem absentRen (m : T A) (r : A → B) (e : ∀ x, b ≠ r x) :
    ¬Uses b (ren r m) := by
  induction m generalizing B with
  | var x => exact e x
  | app _ _ l k => exact fun d => Or.elim d (l r e) (k r e)
  | lam _ ih =>
    apply ih (b := some b) (Option.map r)
    rintro (_ | x)
    · simp
    · exact fun h => e x (Option.some.inj h)

inductive Piece (X : Closed) : {A : Type} → T A → Prop where
  | root {A : Type} : Piece X (closedIn X : T A)
  | left {A : Type} {u v : T A} : Piece X u → Piece X (app u v)
  | right {A : Type} {u v : T A} : Piece X v → Piece X (app u v)
  | underLam {A : Type} {u : T (Option A)} : Piece X u → Piece X (lam u)

theorem Safe.atClosed {X : Closed} (h : Safe m) (p : Piece X m) :
    ∃ b, Red X (lam b) := by
  induction p with
  | @root A =>
    have g : OK (closedIn X : T A) := by
      generalize closedIn X = m at *
      cases m with
      | var i => exact .inl ⟨i,rfl⟩
      | app => exact h.1
      | lam => exact .inr (.inr ⟨_,.refl⟩)
    rcases g with ⟨_,a⟩ | ⟨_,a⟩ | ⟨_,a⟩
    · exact (absentRen X Empty.elim (fun x => by cases x) a).elim
    · obtain ⟨u,_,d⟩ := unrename X a
      cases u with
      | var x => cases x
      | app | lam => cases d
    · obtain ⟨u,f,d⟩ := unrename X a
      cases u with
      | var | app => cases d
      | lam => exact ⟨_,f⟩
  | left _ ih => exact ih h.2.1
  | right _ ih => exact ih h.2.2
  | underLam _ ih => exact ih h

theorem noHiddenZero {X Y Z : Closed} (r : Red (tag X) Y) (p : Piece Z Y) :
    ∃ b, Red Z (lam b) := (quiet r).atClosed p

-- Every subterm that is closed at a reduct STILL has no zero reduct in that
-- spelling. Existence of a lambda reduct is the relevant notion here.
theorem robust {X Y Z W : Closed} (r : Red (tag X) Y) (p : Piece Z Y) (q : Red Z W) :
    ∃ b, Red W (lam b) := by
  obtain ⟨_,g⟩ := noHiddenZero r p
  obtain ⟨_,l,k⟩ := q.confluent g
  obtain ⟨_,rfl,_⟩ := under k
  exact ⟨_,l⟩
end Tagged

namespace Origins
open Sites Directed.Delay Factor
local infixl:70 " ·ₗ " => T.app
variable {Q F V W X Y T₀ : Closed} {h i : Nat}

def halfAt (h : Nat) (Q : Closed) : Closed :=
  lam (lam (lam (var none ·ₗ closedIn Q ·ₗ I ·ₗ
    (chain h (var none ·ₗ var (some (some none))) ·ₗ var (some (some none)) ·ₗ
      var (some none) ·ₗ var none))))

def piece (h : Nat) (Q : Closed) := suspend h (halfAt h Q)
def start (h : Nat) (Q : Closed) := chain h (I ·ₗ piece h Q) ·ₗ piece h Q
def row (h r : Nat) (Q : Closed) :=
  chain r (suspend r (halfAt h Q)) ·ₗ piece h Q

def pre (h : Nat) (Q : Closed) : T (Option Empty) :=
  lam (var none ·ₗ closedIn Q ·ₗ I ·ₗ
    (chain h (var none ·ₗ closedIn (piece h Q)) ·ₗ closedIn (piece h Q) ·ₗ
      var (some none) ·ₗ var none))
def body (h : Nat) (Q V : Closed) : T (Option Empty) :=
  var none ·ₗ closedIn Q ·ₗ I ·ₗ
    (chain h (var none ·ₗ closedIn (piece h Q)) ·ₗ closedIn (piece h Q) ·ₗ
      ren some V ·ₗ var none)
def input (x v : Closed) := x ·ₗ v ·ₗ I
def raw (h : Nat) (Q V : Closed) := input (start h Q) V
def last (h : Nat) (Q V : Closed) := lam (body h Q V) ·ₗ I

theorem halfOK (h : Nat) (q : normal Q = true) : normal (halfAt h Q) = true := by
  obtain ⟨u,v⟩ := neutral h (var none ·ₗ var (some (some (none : Option Empty)))) rfl rfl
  simp only [halfAt,normal,u,v,closedIn,BohmSeed.normalRen,q]
  rfl

theorem pieceOK (h : Nat) (q : normal Q = true) : normal (piece h Q) = true :=
  suspendNormal _ (halfOK h q)

theorem preOK (h : Nat) (q : normal Q = true) : normal (pre h Q) = true := by
  have p : normal (closedIn (piece h Q) : T (Option (Option Empty))) = true :=
    (BohmSeed.normalRen _ _).trans (pieceOK h q)
  have d : normal (var none ·ₗ (closedIn (piece h Q) : T (Option (Option Empty)))) = true := by
    rw [normal,p]; rfl
  obtain ⟨u,v⟩ := neutral h _ d rfl
  have a : normal (closedIn Q : T (Option (Option Empty))) = true :=
    (BohmSeed.normalRen _ _).trans q
  simp only [pre,normal,u,v,p,a]
  rfl

theorem initialTick (h : Nat) (q : normal Q = true) : Tick (start h Q) (row h h Q) :=
  ((Driver.redTick (b:=var none) rfl (pieceOK h q)).spine h).arg (pieceOK h q)

theorem rowTick (h r : Nat) (q : normal Q = true) :
    Tick (row h (r+1) Q) (row h r Q) :=
  ((tick (suspendNormal r (halfOK h q))).spine r).arg (pieceOK h q)

theorem atZero (h : Nat) : ∃ b, halfAt h Q = lam b ∧
    sub (plug (piece h Q)) b = lam (pre h Q) := by
  unfold halfAt
  refine ⟨_,rfl,?_⟩
  simp only [sub,plug,up,subChain,closedSub,pre,renRen]
  rw [show (fun x : Empty => some (some x)) = (Empty.elim : Empty → Option (Option Empty)) from funext (fun x => nomatch x)]
  rfl

theorem middleTick (h : Nat) (q : normal Q = true) :
    Tick (row h 0 Q) (lam (pre h Q)) := by
  obtain ⟨b,e,f⟩ := atZero (Q:=Q) h
  have a := halfOK h q
  change Tick (halfAt h Q ·ₗ piece h Q) _
  rw [e] at a ⊢
  rw [← f]
  exact Driver.redTick a (pieceOK h q)

theorem feed (h : Nat) : sub (plug V) (pre h Q) = lam (body h Q V) := by
  simp only [pre,body,sub,plug,up,closedSub,subChain]
  rfl

theorem expose (h : Nat) : sub (plug I) (body h Q V) = Driver.core Q ·ₗ raw h Q V := by
  simp only [body,sub,plug,closedSub,subChain,closedSelf,cancel]
  rfl

theorem go (h : Nat) (Q V : Closed) : Red (raw h Q V) (Driver.core Q ·ₗ raw h Q V) := by
  unfold raw input start
  obtain ⟨b,e,f⟩ := atZero (Q:=Q) h
  apply Red.trans (Red.app (Red.app (Red.app (chainRed h Generator.fire) .refl) .refl) .refl)
  apply Red.trans (Red.app (Red.app (Red.app (strip h (halfAt h Q)) .refl) .refl) .refl)
  rw [e]
  apply Red.trans (Red.app (Red.app Generator.fire .refl) .refl)
  rw [f]
  apply Red.trans (Red.app Generator.fire .refl)
  rw [feed]
  apply Red.trans Generator.fire
  rw [expose]
  exact .refl

theorem fixed (h : Nat) (V : Closed) (decode : Red (Q ·ₗ I) F) : Fixed F (raw h Q V) := by
  have u : Red (Driver.core Q) F := (Red.app Generator.fire .refl).trans decode
  exact ((go h Q V).trans (.app u .refl)).sound.symm

theorem onSpine (t : Tick X Y) (r : Par (input X V) W) :
    ∃ v, Par V v ∧ (W = input X v ∨ W = input Y v) := by
  cases r with
  | app l e =>
    rw [normalRigid (m := I) rfl e]
    cases l with
    | root => cases t.1
    | app k d =>
      rcases t.2 _ k with rfl | rfl
      · exact ⟨_,d,.inl rfl⟩
      · exact ⟨_,d,.inr rfl⟩

theorem takeTag (q : normal Q = true) (r : Par (input (lam (pre h Q)) V) W) :
    ∃ v, Par V v ∧ (W = input (lam (pre h Q)) v ∨ W = last h Q v) := by
  cases r with
  | app l e =>
    rw [normalRigid (m := I) rfl e]
    cases l with
    | root k d =>
      rw [normalRigid (preOK h q) k,feed]
      exact ⟨_,d,.inr rfl⟩
    | app k d =>
      rw [normalRigid (m:=lam (pre h Q)) (preOK h q) k]
      exact ⟨_,d,.inl rfl⟩

theorem inside {x : T (Option Empty)} (q : normal Q = true) (r : Par (body h Q V) x) :
    ∃ v, Par V v ∧ x = body h Q v := by
  let a : T (Option Empty) := var none ·ₗ closedIn Q ·ₗ I
  let b : T (Option Empty) := (chain h (var none ·ₗ closedIn (piece h Q))) ·ₗ
    closedIn (piece h Q)
  have d : normal a = true := by
    simp only [a,normal,closedIn,BohmSeed.normalRen,q]; rfl
  have p : normal (closedIn (piece h Q) : T (Option Empty)) = true :=
    (BohmSeed.normalRen _ _).trans (pieceOK h q)
  have k : normal (var none ·ₗ (closedIn (piece h Q) : T (Option Empty))) = true := by
    rw [normal,p]; rfl
  obtain ⟨u,v⟩ := neutral h _ k rfl
  have s : normal b = true := by unfold b; rw [normal,u,v,p]; rfl
  unfold body at r
  cases r with
  | app j t =>
    rw [normalRigid d j]
    cases t with
    | app o i =>
      cases i
      cases o with
      | app z l =>
        rw [normalRigid s z]
        obtain ⟨_,g,rfl⟩ := unrenameStep V l
        exact ⟨_,g,rfl⟩

theorem release (q : normal Q = true) (r : Par (last h Q V) W) :
    ∃ v, Par V v ∧ (W = last h Q v ∨ W = Driver.core Q ·ₗ raw h Q v) := by
  cases r with
  | app l e =>
    rw [normalRigid (m := I) rfl e]
    cases l with
    | lam k =>
      obtain ⟨_,d,rfl⟩ := inside q k
      exact ⟨_,d,.inl rfl⟩
  | root k e =>
    rw [normalRigid (m := I) rfl e]
    obtain ⟨_,d,rfl⟩ := inside q k
    rw [expose]
    exact ⟨_,d,.inr rfl⟩

def pending (h : Nat) (Q V : Closed) (i : Nat) (x : Closed) : Prop :=
  ∃ v, Red V v ∧ (x = raw h Q v ∨
    (∃ r, r ≤ h ∧ h+1 ≤ i+r ∧ x = input (row h r Q) v) ∨
    (h+2 ≤ i ∧ x = input (lam (pre h Q)) v) ∨ (h+3 ≤ i ∧ x = last h Q v))

def config (h : Nat) (Q V : Closed) : Machine :=
  ⟨raw h Q V,h+3,Driver.openCore Q,pending h Q V⟩

theorem along (h : Nat) (Q : Closed) (p : Red V W) : Red (raw h Q V) (raw h Q W) :=
  .app (.app .refl p) .refl

theorem allTicks (h : Nat) (q : normal Q = true) (z : Wait.Zero (raw h Q V)) :
    (config h Q V).ticks := by
  intro i x y pen r s
  rw [Machine.paid]
  refine ⟨r.trans (.step s .refl),?_⟩
  obtain ⟨v,p,d⟩ := pen
  rcases d with rfl | ⟨j,e,b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩
  · obtain ⟨_,a,t⟩ := onSpine (initialTick h q) s
    refine .inl ⟨_,p.trans (.step a .refl),?_⟩
    exact t.imp id fun w => .inl ⟨h,by omega,by omega,w⟩
  · cases j with
    | zero =>
      obtain ⟨_,a,t⟩ := onSpine (middleTick h q) s
      refine .inl ⟨_,p.trans (.step a .refl),.inr ?_⟩
      exact t.imp (fun w => ⟨0,e,by omega,w⟩) (fun w => .inl ⟨by omega,w⟩)
    | succ j =>
      obtain ⟨_,a,t⟩ := onSpine (rowTick h j q) s
      refine .inl ⟨_,p.trans (.step a .refl),.inr (.inl ?_)⟩
      rcases t with w|w
      · exact ⟨j+1,e,by omega,w⟩
      · exact ⟨j,by omega,by omega,w⟩
  · obtain ⟨_,a,t⟩ := takeTag q s
    refine .inl ⟨_,p.trans (.step a .refl),.inr (.inr ?_)⟩
    exact t.imp (fun w => ⟨by omega,w⟩) (fun w => ⟨by omega,w⟩)
  · obtain ⟨u,a,t⟩ := release q s
    have old := p.trans (.step a .refl)
    rcases t with w | rfl
    · exact .inl ⟨_,old,.inr (.inr (.inr ⟨by omega,w⟩))⟩
    · have e : (config h Q V).k + 1 ≤ i+1 := Nat.succ_le_succ b
      have actual := along h Q old
      have no : Wait.Zero (raw h Q u) := fun _ r => z _ (actual.trans r)
      refine .inr ⟨e,Driver.openCore Q,.refl,
        Layer.ap (Driver.closedLayer (Driver.core Q) _ _) (.hole rfl no ?_)⟩
      rw [Machine.paid]
      exact ⟨actual,.inl ⟨_,old,.inl rfl⟩⟩

-- In one minimum tree each node has its own actual path from m.w.
-- n counts complete layers traversed on this particular branch.
def Tree (m : Machine) (R : Closed) (i n : Nat) (x : Closed) : Prop :=
  Red m.w x ∧ (∀ j, Compare j x R → n * (m.k+1) ≤ j) ∧
    (m.wait i x ∨ ∃ (_ : m.k+1 ≤ i) (u : T Unit), Red m.g u ∧
       Layer (Tree m R (i-(m.k+1)) (n+1)) one u (closedIn x))
termination_by i
decreasing_by omega

variable {m : Machine} {R Z : Closed} {a b n : Nat}
theorem tree (step : m.ticks) (p : m.paid i X)
    (least : ∀ j t, Red R t → m.paid j t → i + n * (m.k+1) ≤ j) :
    Tree m R i n X := by
  induction i using Nat.strongRecOn generalizing n X with
  | ind i ih =>
    have cost (j : Nat) (c : Compare j X R) : n * (m.k+1) ≤ j := by
      obtain ⟨_,l,r⟩ := c
      have := least _ _ r (m.add step p l)
      omega
    rw [Machine.paid] at p
    rw [Tree]
    refine ⟨p.1,cost,?_⟩
    rcases p.2 with d | ⟨e,u,v,g⟩
    · exact .inl d
    · refine .inr ⟨e,u,v,changePool (fun x a => ih _ (by omega) a ?_) g⟩
      intro j t l p
      rw [Nat.succ_mul]
      have := least j t l p
      omega

theorem branches (step : m.ticks) (same : Beta m.w R) (start : m.wait 0 m.w)
    (block : ∀ T, Red R T → m.released T) :
    ∃ T i u, Red R T ∧ Red m.w T ∧ Red m.g u ∧
      Layer (Tree m R i 1) one u (closedIn T) := by
  let joins (n : Nat) := ∃ t, Red R t ∧ m.paid n t
  have attain : ∃ n, joins n := by
    obtain ⟨n,t,d,r⟩ := compareIff.mp same
    have a : m.paid 0 m.w := by rw [Machine.paid]; exact ⟨.refl,.inl start⟩
    exact ⟨n,t,r,by simpa using m.add step a d⟩
  have least : ∃ n, joins n ∧ ∀ j, joins j → n ≤ j := by
    obtain ⟨n,h⟩ := attain
    induction n using Nat.strongRecOn with
    | ind i ih =>
      by_cases k : ∃ j, j < i ∧ joins j
      · obtain ⟨_,a,b⟩ := k
        exact ih _ a b
      · exact ⟨_,h,fun j u => Nat.le_of_not_lt (fun v => k ⟨j,v,u⟩)⟩
  obtain ⟨q,⟨T,r,p⟩,small⟩ := least
  have z := tree (n:=0) (R:=R) step p (by
    intro j t x y
    simpa using small j ⟨t,x,y⟩)
  rw [Tree] at z
  obtain ⟨d,_,w | ⟨_,_,k,v⟩⟩ := z
  · exact (block _ r _ w).elim
  · exact ⟨_,_,_,r,d,k,v⟩

theorem earlier (w : Tree m R i n X) (cost : Compare a Z R)
    (z : Red Z Y) (fast : Compare b X Y) : n * (m.k+1) ≤ b+a := by
  rw [Tree] at w
  exact w.2.1 _ (fast.right (cost.left z))

theorem origins (h : Nat) (q : normal Q = true) (z : Wait.Zero (raw h Q V))
    (same : Beta (raw h Q V) R) (block : ∀ T, Red R T → (config h Q V).released T) :
    ∃ T i u, Red R T ∧ Red (raw h Q V) T ∧ Red (Driver.openCore Q) u ∧
      Layer (Tree (config h Q V) R i 1) one u (closedIn T) :=
  branches (allTicks h q z) same ⟨_,.refl,.inl rfl⟩ block

-- Even in the last state under h the payload still has a fixed projection.
def payload : Closed → Closed
  | app (app _ v) _ => v
  | app (lam (app _ (app (app _ v) _))) _ => sub (plug I) v
  | _ => I

theorem visible (d : pending h Q V i X) : Red V (payload X) := by
  obtain ⟨v,l,w⟩ := d
  rcases w with rfl | ⟨_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact l
  · exact l
  · exact l
  · change Red V (sub (plug I) (ren some v))
    rw [cancel]
    exact l

theorem clash {j k : Nat} {Q' : Closed}
    (d : pending h Q (Tagged.tag V) i X)
    (e : pending k Q' (Tagged.tag W) j X) : Beta V W :=
  Tagged.faithful.mp ((visible d).sound.trans (visible e).sound.symm)

-- A protected cone: if there is a proper zero at every endpoint, pending is excluded.
def ProperZero (x : Closed) := ∃ (u v : T Unit) (z : Closed), closedIn x = app u v ∧ Wait.Zero z ∧
  (Tagged.Piece z u ∨ Tagged.Piece z v)

theorem noPiece {x : Closed} {A : Type} {t : T A}
    (z : Wait.Zero x) (s : Tagged.Safe t) (p : Tagged.Piece x t) : False := by
  obtain ⟨_,k⟩ := s.atClosed p
  exact z _ k

open Tagged (Safe OK Uses)

theorem normalSafe {A : Type} {t : T A} (a : normal t = true) :
    Safe t ∧ (absHead t = false → ∃ x, Uses x t) := by
  induction t with
  | var => exact ⟨True.intro,fun _ => ⟨_,rfl⟩⟩
  | lam _ ih => exact ⟨(ih a).1,fun y => nomatch y⟩
  | app l r ih jh =>
    simp only [normal,Bool.and_eq_true,Bool.not_eq_true'] at a
    obtain ⟨x,p⟩ := (ih a.1.2).2 a.1.1
    exact ⟨⟨.inl ⟨x,.inl p⟩,(ih a.1.2).1,(jh a.2).1⟩,fun _ => ⟨x,.inl p⟩⟩

def HasBinder (u : Closed) := ∃ b, Red u (lam b)
theorem prior (g : HasBinder (X ·ₗ Y)) : HasBinder X := by
  by_cases e : HasBinder X
  · exact e
  · have z : Wait.Zero X := fun _ p => e ⟨_,p⟩
    obtain ⟨_,u⟩ := g
    exact (Wait.slotZero z Y _ u).elim

theorem ok (g : HasBinder X) : OK X := .inr (.inr g)
theorem snoc {A : Type} (n : Nat) (t : T A) : chain (n+1) t = chain n t ·ₗ I := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih (t ·ₗ I)

theorem spine (n : Nat) (a : Safe X) (g : HasBinder (chain n X)) : Safe (chain n X) := by
  induction n with
  | zero => exact a
  | succ k ih =>
    rw [snoc] at g ⊢
    exact ⟨ok g,ih (prior g),(normalSafe (t:=I) rfl).1⟩

theorem source (n : Nat) (a : HasBinder (chain n X)) : HasBinder X := by
  induction n with
  | zero => exact a
  | succ k ih => rw [snoc] at a; exact ih (prior a)

theorem rows (h r : Nat) (Q : Closed) : Red (row h r Q) (lam (pre h Q)) := by
  unfold row
  apply Red.trans (.app (strip r (halfAt h Q)) .refl)
  obtain ⟨_,e,f⟩ := atZero (Q:=Q) h
  rw [e,← f]
  exact Generator.fire

theorem initial (h : Nat) (Q : Closed) : Red (start h Q) (lam (pre h Q)) :=
  .trans (.app (chainRed h Generator.fire) .refl) (rows h h Q)

theorem inputSafe (d : Red X (lam (pre h Q))) (u : Safe X) (p : Safe V) :
    Safe (X ·ₗ V) := by
  have g := (Red.app d (Red.refl (m:=V))).trans Generator.fire
  rw [feed] at g
  exact ⟨ok ⟨_,g⟩,u,p⟩

theorem safeRows (h r : Nat) (q : normal Q = true) : Safe (row h r Q) := by
  have g : HasBinder (row h r Q) := ⟨_,rows h r Q⟩
  exact ⟨ok g,spine r (normalSafe (suspendNormal r (halfOK h q))).1 (prior g),
    (normalSafe (pieceOK h q)).1⟩

theorem safeStart (h : Nat) (q : normal Q = true) : Safe (start h Q) := by
  have g : HasBinder (start h Q) := ⟨_,initial h Q⟩
  have e := (normalSafe (pieceOK h q)).1
  have u : Safe (I ·ₗ piece h Q) :=
    ⟨ok (source h (prior g)),(normalSafe (t:=I) rfl).1,e⟩
  exact ⟨ok g,spine h u (prior g),e⟩

theorem leftmost {A : Type} {x : A} {t : T A} (r : Uses x t) (n : Nat) :
    Uses x (chain n t) := by
  induction n generalizing t with
  | zero => exact r
  | succ n ih => exact ih (t := t ·ₗ I) (.inl r)

theorem safeBody (h : Nat) (q : normal Q = true) (p : Safe V) : Safe (body h Q V) := by
  let a : T (Option Empty) := var none ·ₗ closedIn Q ·ₗ I
  let b : T (Option Empty) := (chain h (var none ·ₗ closedIn (piece h Q))) ·ₗ
    closedIn (piece h Q)
  have d : normal a = true := by
    simp only [a,normal,closedIn,BohmSeed.normalRen,q]; rfl
  have o : normal (closedIn (piece h Q) : T (Option Empty)) = true :=
    (BohmSeed.normalRen _ _).trans (pieceOK h q)
  have k : normal (var none ·ₗ (closedIn (piece h Q) : T (Option Empty))) = true := by
    rw [normal,o]; rfl
  obtain ⟨u,v⟩ := neutral h _ k rfl
  have s : normal b = true := by unfold b; rw [normal,u,v,o]; rfl
  have y : Uses none b := .inl (leftmost (A:=Option Empty) (t:=var none ·ₗ closedIn (piece h Q)) (x:=none) (Or.inl rfl) h)
  exact ⟨.inl ⟨none,.inr (.inr rfl)⟩,(normalSafe d).1,
    .inl ⟨none,.inr rfl⟩,⟨.inl ⟨none,.inl y⟩,(normalSafe s).1,p.renamed some⟩,True.intro⟩

theorem protectedStage (q : normal Q = true) (d : pending h Q (Tagged.tag V) i X) :
    ¬ ProperZero X := by
  obtain ⟨v,l,w⟩ := d
  have p := Tagged.quiet l
  have alone (x : Closed) (s : Safe x) : ¬ ProperZero (x ·ₗ I) := by
    rintro ⟨_,_,z,e,f,r⟩
    change (closedIn x ·ₗ (closedIn I : T Unit)) = _ at e
    cases e
    exact r.elim (noPiece f (s.renamed Empty.elim)) (noPiece f (normalSafe (t:=closedIn I) rfl).1)
  rcases w with rfl | ⟨j,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact alone _ (inputSafe (initial _ _) (safeStart h q) p)
  · exact alone _ (inputSafe (rows _ _ _) (safeRows h j q) p)
  · exact alone _ (inputSafe .refl (normalSafe (t:=lam (pre h Q)) (preOK h q)).1 p)
  · exact alone _ (safeBody h q p)

theorem locate {A : Type} {x : A} {u v : T A} {s : A → Bool} {p : Pool}
    (l : Layer p s u v) (b : s x = true) (a : Uses x u) :
    ∃ z, Wait.Zero z ∧ Tagged.Piece z v := by
  induction l with
  | free h => cases a; cases b.symm.trans h
  | hole _ z _ => exact ⟨_,z,.root⟩
  | abs _ ih =>
    obtain ⟨_,e,r⟩ := ih (x:=some x) b a
    exact ⟨_,e,.underLam r⟩
  | ap _ _ ih jh =>
    rcases a with t|t
    · obtain ⟨_,e,r⟩ := ih b t
      exact ⟨_,e,.left r⟩
    · obtain ⟨_,e,r⟩ := jh b t
      exact ⟨_,e,.right r⟩

theorem follow {u v w : T Unit} (l : Layer (fun _ => True) one u v) (r : Red v w) :
    ∃ t, Red u t ∧ Layer (fun _ => True) one t w := by
  induction r generalizing u with
  | refl => exact ⟨_,.refl,l⟩
  | step a _ ih =>
    obtain ⟨_,g,f⟩ := charge (q:=fun _ => True) (fun _ _ _ _ => True.intro) l a
    obtain ⟨_,d,e⟩ := ih f
    exact ⟨_,.step g d,e⟩

def applied (F : Closed) : T Unit := closedIn F ·ₗ var ()
def Needs (x : T Unit) := ∀ y, Red x y → Uses () y

theorem block (z : Wait.Zero X) (need : Needs (applied F)) (blind : Blind (applied F))
    (d : Red (F ·ₗ X) Y) : ProperZero Y := by
  have layer : Layer (fun _ => True) one (applied F) (closedIn (F ·ₗ X)) :=
    .ap (Driver.closedLayer F _ _) (.hole rfl z True.intro)
  obtain ⟨t,a,l⟩ := follow layer (d.map (f:=ren Empty.elim) (fun r => r.rename _))
  have u := need _ a
  obtain ⟨_,k⟩ := blind _ a
  cases t with
  | var | lam => cases k
  | app m n =>
    change Layer (fun _ => True) one (app m n) (closedIn Y) at l
    generalize e : (closedIn Y : T Unit) = v at l
    cases l with
    | ap h g =>
      rcases u with f|i
      · obtain ⟨_,j,r⟩ := locate h (x:=()) rfl f
        exact ⟨_,_,_,e,j,.inl r⟩
      · obtain ⟨_,j,r⟩ := locate g (x:=()) rfl i
        exact ⟨_,_,_,e,j,.inr r⟩

-- Choose the cone S *before* the delay and the payload. No labels from
-- the F · X arm are used for the second join or the child origins.
theorem protectedOrigin (z : Wait.Zero X) (f : Fixed F X) (same : Beta X R)
    (need : Needs (applied F)) (blind : Blind (applied F)) :
    ∃ S, Red R S ∧ ∀ (h : Nat) (Q V : Closed),
      normal Q = true → Beta (raw h Q (Tagged.tag V)) X →
      ∃ T i u, Red S T ∧ Red (raw h Q (Tagged.tag V)) T ∧
        Red (Driver.openCore Q) u ∧ Layer (Tree (config h Q (Tagged.tag V)) S i 1) one u (closedIn T) := by
  obtain ⟨S,d,r⟩ := churchRosser.mp (f.trans same)
  refine ⟨S,r,?_⟩
  intro h Q V q eq
  have w : Wait.Zero (raw h Q (Tagged.tag V)) := by
    intro b l
    obtain ⟨_,a,e⟩ := churchRosser.mp (eq.symm.trans l.sound)
    obtain ⟨_,rfl,_⟩ := Tagged.under e
    exact z _ a
  exact origins h q w (eq.trans (same.trans r.sound))
    (fun _ l _ p => protectedStage q p (block z need blind (d.trans l)))
end Origins

#print axioms Tagged.forward
#print axioms Tagged.Reads.step
#print axioms Tagged.Reads.follow
#print axioms Tagged.Reads.unique
#print axioms Tagged.faithful
#print axioms Tagged.noHiddenZero
#print axioms Tagged.robust
#print axioms Origins.go
#print axioms Origins.fixed
#print axioms Origins.release
#print axioms Origins.allTicks
#print axioms Origins.tree
#print axioms Origins.branches
#print axioms Origins.earlier
#print axioms Origins.origins
#print axioms Origins.clash
#print axioms Origins.protectedStage
#print axioms Origins.block
#print axioms Origins.protectedOrigin""")
