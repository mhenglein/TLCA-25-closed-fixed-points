# Which fixed centres admit two open equations at powers of the selector? · Lean input

29 December 2026 · [Reproduction](axes-replay.md)

[Proof](axes.md). This is the appended fragment. First reconstruct the [Streak13](Streak13.md) input. Inspect Across, Together.move, Test.look, openTower, powerTower, apart, necessary, Build.right, Build.left, Build.sufficient and classification. Full input SHA-256 `4c2f254f020427664e67da881a419a01ec97fb8fb6e7cee9c86037f213593d3f`.

SHA-256 `5e780c62d183cfbb2c2b0489e22c7023b13dc5bf35cdaba946a467f7bcb22c7a`

```lean
namespace FrontierResearch.Pivot
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Body f Stream fill run word)
open Streak (Table Ends Has Tail onLeft onRight ends Literal stage stageCases gCases
  noLam parts View closeName wA free compare listAt listEq table)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {V h z s t : Closed} {i : A} {j : B}
  {m n p q r : T A}

inductive Across (V : Closed) : {A : Type} → A → T A → T A → Prop where
  | first {A : Type} {i : A} {m : T A} :
      Red (closedIn V) m → Across V i m (var i)
  | second {A : Type} {i : A} {m : T A} :
      Red (closedIn V) m → Across V i (var i) m
  | name {A : Type} {i j : A} : j ≠ i → Across V i (var j) (var j)
  | app {A : Type} {i : A} {a b d e : T A} :
      Across V i a d → Across V i b e → Across V i (a ·ₗ b) (d ·ₗ e)
  | lam {A : Type} {i : A} {a b : T (Option A)} :
      Across V (some i) a b → Across V i (lam a) (lam b)

theorem Across.flip (a : Across V i m n) : Across V i n m := by
  induction a with
  | first h => exact .second h
  | second h => exact .first h
  | name h => exact .name h
  | app _ _ l k => exact .app l k
  | lam _ g => exact .lam g

theorem Across.rename (a : Across V i m n) (r : A → B)
    (u : ∀ x, x ≠ i → r x ≠ r i) : Across V (r i) (ren r m) (ren r n) := by
  induction a generalizing B with
  | first h =>
    have w := Generator.renameRed h r
    rw [Twin.closedRen] at w
    exact .first w
  | second h =>
    have w := Generator.renameRed h r
    rw [Twin.closedRen] at w
    exact .second w
  | name h => exact .name (u _ h)
  | app _ _ l k => exact .app (l _ u) (k _ u)
  | lam _ g =>
    apply Across.lam
    apply g (Option.map r)
    rintro (_|x) d
    · simp
    intro e
    exact u x (fun p => d (congrArg some p)) (Option.some.inj e)

theorem Across.subst (a : Across V i m n) {σ τ : A → T B} (d : σ i = var j)
    (e : τ i = var j) (h : ∀ k, k ≠ i → Across V j (σ k) (τ k)) :
    Across V j (sub σ m) (sub τ n) := by
  induction a generalizing B with
  | first h' =>
    have w := Probes.subRed σ h'
    rw [closedSub] at w
    rw [sub,e]
    exact .first w
  | second h' =>
    have w := Probes.subRed τ h'
    rw [closedSub] at w
    rw [sub,d]
    exact .second w
  | name u => exact h _ u
  | app _ _ l k => exact .app (l d e h) (k d e h)
  | lam _ g =>
    apply Across.lam
    apply g
    · rw [up,d]; rfl
    · rw [up,e]; rfl
    rintro (_|x) a
    · exact .name (by simp)
    exact (h x (fun k => a (congrArg some k))).rename some
      (fun _ q r => q (Option.some.inj r))

theorem Across.join (a : Across V i m n) (σ : A → T B)
    (d : σ i = closedIn V) : Beta (sub σ m) (sub σ n) := by
  induction a generalizing B with
  | first h =>
    have g := Probes.subRed σ h
    rw [closedSub] at g
    rw [sub,d]
    exact g.sound.symm
  | second h =>
    have g := Probes.subRed σ h
    rw [closedSub] at g
    rw [sub,d]
    exact g.sound
  | name _ => exact .refl
  | app _ _ l k => exact .app (l σ d) (k σ d)
  | lam _ g =>
    apply Beta.lam
    apply g
    rw [up,d,Twin.closedRen]

theorem coldAny (e : Naked.Cold V) {b : T (Option A)} (l : Red (closedIn V) (lam b)) :
    False := by
  obtain ⟨x,u,y⟩ := unrename _ l
  cases x with
  | var | app => cases y
  | lam => exact e u

#print axioms Across.subst
#print axioms Across.join
#print axioms coldAny


theorem Across.step (a : Across V i m n) (e : Naked.Cold V) (r : Par m p) :
    ∃ q, Par n q ∧ Across V i p q := by
  induction a with
  | first h => exact ⟨_,.refl _,.first (h.trans (.step r .refl))⟩
  | second h => cases r; exact ⟨_,.refl _,.second h⟩
  | name h => cases r; exact ⟨_,.refl _,.name h⟩
  | lam _ g =>
    cases r with
    | lam b =>
      obtain ⟨_,u,v⟩ := g b
      exact ⟨_,.lam u,.lam v⟩
  | app a _ l k =>
    cases r with
    | app f g =>
      obtain ⟨_,u,v⟩ := l f
      obtain ⟨_,s,t⟩ := k g
      exact ⟨_,.app u s,.app v t⟩
    | root f g =>
      cases a with
      | first d => exact (coldAny e d).elim
      | lam a =>
        obtain ⟨_,u,v⟩ := l (.lam f)
        obtain ⟨_,s,t⟩ := k g
        cases u with
        | lam u =>
          cases v with
          | lam v =>
            refine ⟨_,.root u s,v.subst rfl rfl ?_⟩
            rintro (_|i) h
            · exact t
            exact .name (fun p => h (congrArg some p))

theorem Across.move (a : Across V i m n) (e : Naked.Cold V) (r : Red m p) :
    ∃ q, Red n q ∧ Across V i p q := by
  induction r generalizing n with
  | refl => exact ⟨_,.refl,a⟩
  | step t _ ih =>
    obtain ⟨_,u,v⟩ := a.step e t
    obtain ⟨_,s,w⟩ := ih v
    exact ⟨_,.step u s,w⟩

def Together (V : Closed) (i : A) (m n : T A) :=
  ∃ p q, Red m p ∧ Red n q ∧ Across V i p q

theorem Together.swap (t : Together V i m n) : Together V i n m := by
  obtain ⟨_,_,u,v,d⟩ := t
  exact ⟨_,_,v,u,d.flip⟩

theorem Together.move (t : Together V i m n) (e : Naked.Cold V)
    (u : Beta m p) (v : Beta n q) : Together V i p q := by
  obtain ⟨_,_,c,d,w⟩ := t
  obtain ⟨_,a,b⟩ := churchRosser.mp (u.symm.trans c.sound)
  obtain ⟨_,l,f⟩ := w.move e b
  obtain ⟨_,j,k⟩ := churchRosser.mp (v.symm.trans (d.trans l).sound)
  obtain ⟨_,s,z⟩ := f.flip.move e k
  exact ⟨_,_,a.trans s,j,z.flip⟩

theorem Together.join (t : Together V i m n) (σ : A → T B)
    (d : σ i = closedIn V) : Beta (sub σ m) (sub σ n) := by
  obtain ⟨_,_,u,v,e⟩ := t
  exact (Probes.subRed σ u).sound.trans
    ((e.join σ d).trans (Probes.subRed σ v).sound.symm)

#print axioms Together.move
#print axioms Together.join


theorem Across.pair {x y a b : T A} (h : Across V i (x ·ₗ y) (a ·ₗ b)) :
    Across V i x a ∧ Across V i y b := by
  cases h with
  | app k l => exact ⟨k,l⟩

theorem Across.body {x y : T (Option A)} (h : Across V i (T.lam x) (T.lam y)) :
    Across V (some i) x y := by
  cases h with
  | lam k => exact k

theorem Across.strip {x y : T A} (h : Across V (some i) (wA x) (wA y)) :
    Across V i x y := by
  have g : ∀ a, a ≠ some i → Across V i (plug I a) (plug I a) := by
    rintro (_|j) e
    · exact .lam (.name (by simp))
    exact .name (fun p => e (congrArg some p))
  have j := h.subst (j := i) rfl rfl g
  unfold wA at j
  rw [cancel,cancel] at j
  exact j

namespace Test
variable {A : Type} {H : Closed} {i : A} {c e : Table A} {k : Nat}
  {X M N : T A} {D : T A → Prop} {R S U V Z W : T (Option A)}

theorem distinct : ∀ x : Option (Option A), x ≠ some (some i) →
    closeName x ≠ closeName (some (some i)) := by
  rintro (_|x) d
  · simp [closeName]
  intro j
  exact d (congrArg some j)

def Found (H : Closed) (i : A) (X : T A) (D : T A → Prop) (Z : T (Option A)) : Prop :=
  ∃ Y P Q, D Y ∧ Red X P ∧ Red Y Q ∧ Across H i P Q ∧ bsize P < bsize Z

theorem larger (w : Found H i X D U) (l : bsize U < bsize Z) : Found H i X D Z := by
  obtain ⟨_,_,_,a,b,h,s,d⟩ := w
  exact ⟨_,_,_,a,b,h,s,Nat.lt_trans d l⟩

def StagesAgree (H : Closed) (i : A) (c e : Table A) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ {k M R N S W}, (M = X ∨ Has c X k R) → D N → Tail e D k S →
    Red (stage c k M R) Z → Red (stage e k N S) W → Across H (some i) Z W → Found H i X D Z

def TailsAgree (H : Closed) (i : A) (c e : Table A) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ {k R S W}, Has c X k R → Tail e D k S →
    Red R Z → Red S W → Across H (some i) Z W → Found H i X D Z

def Smaller (H : Closed) (i : A) (c e : Table A) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ z, bsize z < bsize Z → StagesAgree H i c e X D z ∧ TailsAgree H i c e X D z

theorem readOp (a : Ends e D) (ih : Smaller H i c e X D (V ·ₗ U)) (d : D N)
    (l : View c k X V) (r : View e k N W) (s : Across H (some i) V W) :
    Found H i X D (V ·ₗ U) := by
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      exact ⟨_,_,_,d,p,q,s.pair.2.pair.2.strip,by simp only [bsize,wA,bsizeRen]; omega⟩
    | pending => cases s
  | @pending b p =>
    cases r with
    | visible => cases s
    | pending q =>
      have lt : bsize (ren closeName b) < bsize (lam b ·ₗ U) := by
        simp only [bsizeRen,bsize]; omega
      exact larger ((ih _ lt).1 (.inr .first) (a _).1
        (.cons d .nil .name) p q (s.body.rename closeName distinct)) lt

theorem stages (a : Ends e D) (ih : Smaller H i c e X D Z) : StagesAgree H i c e X D Z := by
  intro k M R N S W h g t r s w
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,rfl,d,a2⟩ := stageCases s
  obtain ⟨n,w'⟩ := onRight a b g t
  rcases onLeft f h with rfl | z
  · exact readOp a ih n l d w.pair.1
  · have lt : bsize u < bsize (v ·ₗ u) := by rw [bsize]; omega
    exact larger ((ih _ lt).2 z w' a1 a2 w.pair.2) lt

theorem rightItem (cold : Naked.Cold H) (a : Ends e D)
    (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (d : Tail e D k S) (r : Red S W) (s : Across H (some i) Z W) :
    ∃ N V W', D N ∧ Tail e D (k+1) V ∧ Tail e D k W' ∧
      Red (stage e (k+1) N V ·ₗ W') W := by
  obtain ⟨_,_,rfl,h,_⟩ := parts l
  cases d with
  | name =>
    have er : Rigid (free : T (Option A)) := by intro _ g; cases g; rfl
    cases er.eq r
    cases s
  | cons n t u => exact ⟨_,_,_,n,t,u,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,rfl,f⟩ | later
    · obtain ⟨_,v,g⟩ := s.pair.1.flip.move cold f
      cases g with
      | first d => exact (coldAny cold d).elim
      | lam => exact (noLam (h.trans v)).elim
    · exact ⟨_,_,_,(a _).2,.nil,.nil,later⟩

theorem items (cold : Naked.Cold H) (a : Ends e D) (ih : Smaller H i c e X D Z)
    (h : (M = X ∨ Has c X (k+1) U) ∨ Has c X k R)
    (d : Tail e D k S) (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (r : Red S W) (s : Across H (some i) Z W) : Found H i X D Z := by
  obtain ⟨_,_,_,g,t,u,b⟩ := rightItem cold a l d r s
  obtain ⟨v,w,rfl,p,q⟩ := parts l
  obtain ⟨_,_,rfl,f,j⟩ := parts b
  rcases h with i | i
  · have lt : bsize v < bsize (v ·ₗ w) := by rw [bsize]; omega
    exact larger ((ih _ lt).1 i g t p f s.pair.1) lt
  · have lt : bsize w < bsize (v ·ₗ w) := by rw [bsize]; omega
    exact larger ((ih _ lt).2 i u q j s.pair.2) lt

theorem tails (cold : Naked.Cold H) (a : Ends e D) (ih : Smaller H i c e X D Z) :
    TailsAgree H i c e X D Z := by
  intro k R S W h d l r s
  cases h with
  | first => exact items cold a ih (.inl (.inl rfl)) d l r s
  | deep t => exact items cold a ih (.inl (.inr t)) d l r s
  | later t => exact items cold a ih (.inr t) d l r s

theorem compare (cold : Naked.Cold H) (i : A) (a : Ends e D) (X : T A) (Z : T (Option A)) :
    StagesAgree H i c e X D Z ∧ TailsAgree H i c e X D Z := by
  have ih : Smaller H i c e X D Z := by
    intro z lt
    exact compare cold i a X z
  exact ⟨stages a ih,tails cold a ih⟩
termination_by bsize Z

theorem look (cold : Naked.Cold H) (c e : Table A) (x y r s : T A)
    (l : Red (listAt c x) r) (h : Red (listAt e y) s) (d : Across H i r s) :
    ∃ t v w, (t = y ∨ Literal e t) ∧ Red x v ∧ Red t w ∧ Across H i v w ∧ bsize v < bsize r := by
  obtain ⟨u,rfl,p⟩ := Shorten.binder l
  obtain ⟨v,rfl,q⟩ := Shorten.binder h
  have j : Ends e (fun t => t = y ∨ Literal e t) :=
    fun k => ⟨.inr ((ends e k).1),.inr ((ends e k).2)⟩
  exact (compare (c := c) cold i j x u).1 (k := 0) (.inl rfl) (.inl rfl) .nil p q d.body

#print axioms look
end Test


open CurryRow (Chooses Hit)
variable {x y a b u v : Body}

def Pinned (V : Closed) := ∃ w, Beta V (o ·ₗ V ·ₗ w)

theorem pinned (e : Chooses h) (g : Hit h z V) : Pinned V :=
  ⟨_, g.symm.trans ((CurryRow.atPoint e z V).trans (.app (.app .refl g) .refl))⟩

theorem Pinned.cold (d : Pinned V) : Naked.Cold V := by
  obtain ⟨w,e⟩ := d
  exact fun _ l => Cloak.noTallLam ⟨_,_,e⟩ l.sound

def Centred (z V : Closed) (x : Body) := Beta (fill z x) z ∧ Beta (fill V x) V
def ins (z : Closed) (x n : Body) := sub (Fork.value (wrap (ren some z) x)) n

inductive Tower (z V : Closed) : Nat → Body → Prop where
  | base : Tower z V 0 f
  | next {k : Nat} {t n : Body} : Tower z V k t → Stream n →
      Centred z V (ins z t n) → Tower z V (k+1) (ins z t n)

variable {j' k : Nat}

theorem Tower.values (e : Tower z V k x) : Centred z V x := by
  cases e with
  | base => exact ⟨.refl,.refl⟩
  | next _ _ c => exact c

theorem marked (e : Pinned V) (w : Beta (fill V x) V)
    (l : Beta x (layer (ren some z) a b)) : Beta (fill V a) V := by
  obtain ⟨_,r⟩ := e
  have g := Twin.betaSub (plug V) l
  rw [layerSub] at g
  exact CurryRow.peelMark (g.symm.trans (w.trans r))

theorem openTower (z0 : Pinned z) (v0 : Pinned V)
    (p : Tower z V k x) (q : Stream u) (w : Centred z V (ins z x u)) :
    ∃ a, Tower z V (k+1) a ∧ Beta (ins z x u) (layer (ren some z) a x) := by
  obtain ⟨r,l,n⟩ := Cloak.streamStep q
  have d := Probes.subRed (Fork.value (wrap (ren some z) x)) l.red
  have e : Beta (ins z x u) (layer (ren some z) (ins z x r) x) :=
    d.sound.trans (wrapAt _ _ _)
  exact ⟨_,.next p n ⟨marked z0 w.1 e,marked v0 w.2 e⟩,e⟩

def power (h z : Closed) : Nat → Body
  | 0 => f
  | k+1 => word (ren some h) (ren some z) (power h z k)

theorem powerTower (e : Chooses h) (z0 : Hit h z z) (v0 : Hit h z V) (k : Nat) :
    Tower z V k (power h z k) := by
  induction k with
  | zero => exact .base
  | succ k ih =>
    have w := ih.values
    let a := wrap (ren some z) (power h z k)
    have d : (fun i : Empty => Fork.value a (some i)) = fun i => var (some i) := by
      funext i;cases i
    have r : ins z (power h z k) (Cloak.beginAt h) = power h z (k+1) := by
      rw [ins,Cloak.beginAt,sub,subRen,d,←BohmSeed.renAsSub]
      rfl
    rw [←r]
    apply Tower.next ih (Cloak.beginStream e)
    rw [r]
    unfold Centred fill
    simp only [power,word,sub,wrapSub,cancel]
    exact ⟨(CurryRow.rowCongr h z w.1).trans z0,(CurryRow.rowCongr h z w.2).trans v0⟩

#print axioms openTower
#print axioms powerTower


theorem signal (l : Red (var i) m) : m = var i := by
  generalize he : var i = v at l
  induction l with
  | refl => rfl
  | step h _ ih => cases he; cases h; exact ih rfl

theorem atSignal (c : Centred z V y) (l : Together V none f y) : Beta V z := by
  obtain ⟨_,_,p,r,a⟩ := l
  rw [signal p] at a
  cases a with
  | first e => exact False.elim (Probes.closedNotVar _ _ e.sound)
  | name h => exact False.elim (h rfl)
  | second e =>
    have u := Twin.betaSub (plug z) (e.sound.trans r.sound.symm)
    rw [closedSub,closedSelf] at u
    exact u.trans c.1

theorem atClosed (c : Centred z V x) (l : Together V none x (ren some z)) : Beta V z := by
  have g := l.join (plug V) (by rw [closedSelf]; rfl)
  rw [cancel] at g
  exact c.2.symm.trans g

theorem headOpen (b y : T A) (r : Red (o ·ₗ b ·ₗ y) m) :
    ∃ b' y', m = o ·ₗ b' ·ₗ y' ∧ Red b b' ∧ Red y y' := by
  generalize he : o ·ₗ b ·ₗ y = v at r
  induction r generalizing b y with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step a _ ih =>
    cases he
    cases a with
    | app g h =>
      cases g with
      | app r s =>
        cases rigO r
        obtain ⟨_,_,h1,h2,h3⟩ := ih _ _ rfl
        exact ⟨_,_,h1,.step s h2,.step h h3⟩

theorem atIndex (x y : T A) (k : Nat) : Beta (Streak.index (table x y) k) y := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (identAt _).trans ih

theorem printed {x y v : T A} (p : Literal (table x y) v) :
    Beta v y ∨ Beta v x := by
  obtain ⟨k,rfl|rfl⟩ := p
  · exact .inl ((identAt _).trans (atIndex _ _ k))
  right
  apply (identAt _).trans
  change Beta (hold x ·ₗ Streak.index (table x y) k) x
  apply Beta.trans Beta.root
  rw [cancel]
  exact .refl

theorem apart (z0 : Pinned z) (v0 : Pinned V)
    (l : Tower z V k x) (r : Tower z V j' y) (d : Together V none x y) : Beta V z := by
  induction l generalizing j' y with
  | base => exact atSignal r.values d
  | @next k t n c u w ih =>
    cases r with
    | base => exact atSignal w d.swap
    | @next j t' n' c' u' w' =>
      obtain ⟨a,_,h⟩ := openTower z0 v0 c u w
      obtain ⟨b,e,g⟩ := openTower z0 v0 c' u' w'
      obtain ⟨_,_,p,q,s⟩ := d.move v0.cold h g
      obtain ⟨_,_,rfl,_,lp⟩ := headOpen _ _ p
      obtain ⟨_,_,rfl,_,lq⟩ := headOpen _ _ q
      rw [listEq] at lp lq
      obtain ⟨v,_,_,cases',x',y',r'',_⟩ := Test.look v0.cold _ _ _ _ _ _ lp lq s.pair.2
      have jn : Together V none t v := ⟨_,_,x',y',r''⟩
      rcases cases' with rfl|u
      · exact ih c' jn
      rcases printed u with right|left
      · exact ih e (jn.move v0.cold .refl right)
      exact atClosed c.values (jn.move v0.cold .refl left)

#print axioms apart


theorem insertBoth (e : T A) (σ τ : A → T B)
    (d : ∀ i, Across V j (σ i) (τ i)) : Across V j (sub σ e) (sub τ e) := by
  induction e generalizing B with
  | var i => exact d i
  | app _ _ l r => exact .app (l _ _ d) (r _ _ d)
  | lam _ g =>
    apply Across.lam
    apply g
    rintro (_|i)
    · exact .name (by simp)
    exact (d i).rename some (fun _ q r => q (Option.some.inj r))

def axesAt (h z V : Closed) (k l : Nat) (e : T Bool) :=
  Beta (sub (Fork.hand f (ren some V)) e) (power h z k) ∧
  Beta (sub (Fork.hand (ren some V) f) e) (power h z l)

theorem side (e : T Bool) (V : Closed) :
    Together V none (sub (Fork.hand f (ren some V)) e) (sub (Fork.hand (ren some V) f) e) := by
  have eq : ren some V = closedIn V := by
    have d : (some : Empty → Option Empty) = Empty.elim := by funext i;cases i
    rw [d];rfl
  refine ⟨_,_,.refl,.refl,insertBoth _ _ _ ?_⟩
  rintro (_|_)
  · simp only [Fork.hand,eq]
    exact .second .refl
  · simp only [Fork.hand,eq]
    exact .first .refl

theorem necessary (e : Chooses h) (z0 : Hit h z z) (v0 : Hit h z V)
    {l : Nat} {b : T Bool} (g : axesAt h z V k l b) : Beta V z :=
  apart (pinned e z0) (pinned e v0) (powerTower e z0 v0 k) (powerTower e z0 v0 l)
    ((side b V).move (pinned e v0).cold g.1 g.2)

#print axioms necessary


namespace Build
open Loom (slot item tail)
variable {Z X Y a' : T A}

def top (z a x : T A) := slot I I (hold z) a x
def bk (z a : T A) := tail I I (hold z) a
def cell (z a x : T A) := item I I (hold z) a x

theorem topCongr {x y a b : T A} (h : Beta a b) (g : Beta x y) :
    Beta (top Z a x) (top Z b y) :=
  .app (.app .refl (weaken h some)) (.app .refl (weaken g some))

theorem cellCongr {x y a b : T A} (h : Beta a b) (g : Beta x y) :
    Beta (cell Z a x) (cell Z b y) :=
  .app (topCongr h g) (.app .refl (weaken h some))

theorem back (Z a : T A) : Beta (bk Z a) (cell Z a Z ·ₗ bk Z a) := by
  apply (Loom.backStep I I (hold Z) a).trans
  apply Beta.app _ .refl
  apply cellCongr (identAt a)
  apply (identAt _).trans
  apply Beta.trans Beta.root
  rw [cancel]
  exact .refl

theorem front (Z a x : T A) (q : T (Option A)) :
    Beta (top Z a x ·ₗ q) (top Z a a ·ₗ (cell Z a x ·ₗ q)) := by
  apply (Beta.app (Streak.reachRow (table Z a) 0 x).red.sound .refl).trans
  apply Beta.trans Beta.root
  rw [Streak.fill]
  exact .app (topCongr .refl (identAt a)) (.app (cellCongr (identAt a) .refl) .refl)

theorem exchange (Z a : T A) : Beta (cell Z a a) (cell Z a Z) :=
  (Beta.app .refl (back Z a)).trans (front _ _ _ _).symm

def merge (z a x y : T A) :=
  lam (top z a a ·ₗ (cell z a x ·ₗ (cell z a y ·ₗ bk z a)))

theorem right (Z a x : T A) : Beta (merge Z a x Z) (ring Z a x) :=
  .lam ((Beta.app .refl (.app .refl (back Z a).symm)).trans (front _ _ _ _).symm)

theorem left (Z a y : T A) : Beta (merge Z a Z y) (ring Z a y) := by
  apply Beta.lam
  apply (Beta.app .refl (.app (exchange Z a).symm .refl)).trans
  exact (front _ _ _ _).symm.trans (front _ _ _ _).symm

def both (e s d a x y : T A) :=
  lam (slot e s d a a ·ₗ (item e s d a x ·ₗ (item e s d a y ·ₗ tail e s d a)))

theorem bothSub (e s d a x y : T A) (σ : A → T B) :
    sub σ (both e s d a x y) = both (sub σ e) (sub σ s) (sub σ d) (sub σ a)
      (sub σ x) (sub σ y) := by
  simp only [both,item,slot,tail,Loom.halfF,Loom.halfG,Loom.front,Loom.back,
    Stages.auxA,Stages.auxB,Shell.fixFSub,Shell.fixGSub,Stages.a3Sub,Stages.b2Sub,
    Stages.w,sub,BohmSeed.shift,up,ren]

theorem mergeSub (z a x y : T A) (σ : A → T B) :
    sub σ (merge z a x y) = merge (sub σ z) (sub σ a) (sub σ x) (sub σ y) := by
  change sub _ (both I I (hold z) a x y) = _
  rw [bothSub,holdSub]
  rfl

def wide (z x y : T A) :=
  lam (o ·ₗ var none ·ₗ merge (ren some z) (var none) (ren some x) (ren some y))

theorem wideSub (z x y : T A) (σ : A → T B) :
    sub σ (wide z x y) = wide (sub σ z) (sub σ x) (sub σ y) := by
  simp only [wide,o,d,sub,mergeSub,BohmSeed.shift,up]

def test (h z : Closed) := (closedIn h : T Bool) ·ₗ wide (closedIn z) (var false) (var true)

theorem embed (z : Closed) : (closedIn z : Body) = ren some z := by
  have d : (some : Empty → Option Empty) = Empty.elim := by funext i;cases i
  rw [d];rfl

theorem sufficient (h : Closed) (r : Beta V z) : axesAt h z V 1 1 (test h z) := by
  have d : Beta (ren some (ren some V)) (ren some (ren some z)) := weaken (weaken r some) some
  unfold axesAt test
  simp only [sub,closedSub,wideSub,embed,Fork.hand]
  constructor
  · apply Beta.app .refl
    apply Beta.lam
    apply Beta.app .refl
    exact (Beta.lam (Beta.app .refl (.app .refl (.app (cellCongr .refl d) .refl)))).trans
      (right _ _ _)
  · apply Beta.app .refl
    apply Beta.lam
    apply Beta.app .refl
    exact (Beta.lam (Beta.app .refl (.app (cellCongr .refl d) .refl))).trans (left _ _ _)

#print axioms right
#print axioms left
#print axioms mergeSub
#print axioms sufficient
end Build

def Axes (h z V : Closed) := ∃ k l b, axesAt h z V (k+1) (l+1) b

theorem classification (e : Chooses h) (z0 : Hit h z z) (v0 : Hit h z V) :
    Axes h z V ↔ Beta V z := by
  constructor
  · rintro ⟨_,_,_,p⟩
    exact necessary e z0 v0 p
  intro d
  exact ⟨0,0,_,Build.sufficient h d⟩

#print axioms classification

end FrontierResearch.Pivot
```
