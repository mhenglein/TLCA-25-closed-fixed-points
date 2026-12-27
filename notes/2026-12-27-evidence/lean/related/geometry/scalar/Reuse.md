# Reuse.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Shorten
/- Test (§21). A surviving root push is probed by a fresh variable at
   that invocation. Do later surviving pushes whose operands return
   that very variable correspond, even when intermediate root pushes
   are deleted, or the real supplied operand is itself active?
   Keep every contraction choice in the data, including under lambdas. -/
namespace Geometry.Reuse
open FrontierResearch FrontierResearch.WeakHead
set_option autoImplicit false

inductive Plan : Type → Type 1 where
  | name {A : Type} : A → Plan A
  | app {A : Type} : Plan A → Plan A → Plan A
  | lam {A : Type} : Plan (Option A) → Plan A
  | cut {A : Type} : Plan (Option A) → Plan A → Plan A

variable {A B C : Type} {x y z p q m n : Plan A}
     {a b d : Plan (Option A)} {i j : Nat}
local infixl:70 " ◇ " => T.app
namespace Plan

def move {A B : Type} (f : A → B) : Plan A → Plan B
  | name r => name (f r)
  | app u v => app (move f u) (move f v)
  | lam r => lam (move (Option.map f) r)
  | cut r v => cut (move (Option.map f) r) (move f v)

def over (s : A → Plan B) : Option A → Plan (Option B)
  | none => name none
  | some i => move some (s i)

def bind {A B : Type} (s : A → Plan B) : Plan A → Plan B
  | name r => s r
  | app u v => app (bind s u) (bind s v)
  | lam r => lam (bind (over s) r)
  | cut r v => cut (bind (over s) r) (bind s v)

def at0 (n : Plan A) : Option A → Plan A
  | none => n
  | some x => name x

theorem moveMove (m : Plan A) (f : A → B) (g : B → C) :
    move g (move f m) = move (fun i => g (f i)) m := by
  induction m generalizing B C with
  | name => rfl
  | app _ _ l r => rw [move,move,move,l,r]
  | lam _ h =>
    rw [move,move,move,h]
    congr 2
    funext j
    cases j <;> rfl
  | cut _ _ h n =>
    rw [move,move,move,h,n]
    congr 2
    funext j
    cases j <;> rfl

theorem bindMove (m : Plan A) (f : A → B) (s : B → Plan C) :
    bind s (move f m) = bind (fun i => s (f i)) m := by
  induction m generalizing B C with
  | name => rfl
  | app _ _ l r => rw [move,bind,bind,l,r]
  | lam _ h =>
    rw [move,bind,bind,h]
    congr 2
    funext j
    cases j <;> rfl
  | cut _ _ h n =>
    rw [move,bind,bind,h,n]
    congr 2
    funext j
    cases j <;> rfl

theorem moveBind (m : Plan A) (s : A → Plan B) (f : B → C) :
    move f (bind s m) = bind (fun i => move f (s i)) m := by
  induction m generalizing B C with
  | name => rfl
  | app _ _ l r => rw [bind,move,bind,l,r]
  | lam _ h =>
    rw [bind,move,bind,h]
    congr 2
    funext j
    cases j with
    | none => rfl
    | some t => simp only [over,moveMove]; rfl
  | cut _ _ h n =>
    rw [bind,move,bind,h,n]
    congr 2
    funext j
    cases j with
    | none => rfl
    | some t => simp only [over,moveMove]; rfl

theorem bindBind (m : Plan A) (s : A → Plan B) (t : B → Plan C) :
    bind t (bind s m) = bind (fun i => bind t (s i)) m := by
  induction m generalizing B C with
  | name => rfl
  | app _ _ l r => rw [bind,bind,bind,l,r]
  | lam _ h =>
    rw [bind,bind,bind,h]
    congr 2
    funext j
    cases j with
    | none => rfl
    | some t => simp only [over,bindMove,moveBind]
  | cut _ _ h n =>
    rw [bind,bind,bind,h,n]
    congr 2
    funext j
    cases j with
    | none => rfl
    | some t => simp only [over,bindMove,moveBind]

theorem bindId (m : Plan A) : bind name m = m := by
  induction m with
  | name => rfl
  | app _ _ l r => rw [bind,l,r]
  | @lam A _ h =>
    have e : @over A A name = name := by funext j; cases j <;> rfl
    rw [bind,e,h]
  | @cut A _ _ h n =>
    have e : @over A A name = name := by funext j; cases j <;> rfl
    rw [bind,e,h,n]

theorem contract (a : Plan (Option A)) (x : Plan A) (s : A → Plan B) :
    bind s (bind (at0 x) a) = bind (at0 (bind s x)) (bind (over s) a) := by
  rw [bindBind,bindBind]
  congr 1
  funext j
  cases j with
  | none => rfl
  | some i => exact ((bindMove (s i) some (at0 (bind s x))).trans (bindId _)).symm

def src {A : Type} : Plan A → T A
  | name r => .var r
  | app u v => src u ◇ src v
  | lam r => .lam (src r)
  | cut r v => T.lam (src r) ◇ src v

def tgt {A : Type} : Plan A → T A
  | name r => .var r
  | app u v => tgt u ◇ tgt v
  | lam r => .lam (tgt r)
  | cut r v => sub (plug (tgt v)) (tgt r)

theorem realize (p : Plan A) : Par (src p) (tgt p) := by
  induction p with
  | name => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | cut _ _ l r => exact .root l r

theorem allPar {u v : T A} (r : Par u v) : ∃ p, src p = u ∧ tgt p = v := by
  induction r with
  | var i => exact ⟨name i,rfl,rfl⟩
  | app _ _ l r =>
    obtain ⟨a,rfl,rfl⟩ := l
    obtain ⟨b,rfl,rfl⟩ := r
    exact ⟨app a b,rfl,rfl⟩
  | lam _ l => obtain ⟨a,rfl,rfl⟩ := l; exact ⟨lam a,rfl,rfl⟩
  | root _ _ l r =>
    obtain ⟨a,rfl,rfl⟩ := l
    obtain ⟨b,rfl,rfl⟩ := r
    exact ⟨cut a b,rfl,rfl⟩


theorem srcMove (m : Plan A) (f : A → B) : src (move f m) = ren f (src m) := by
  induction m generalizing B with
  | name => rfl
  | app _ _ l r => simp only [move,src,ren,l,r]
  | lam _ l => simp only [move,src,ren,l]
  | cut _ _ l r => simp only [move,src,ren,l,r]

theorem tgtMove (m : Plan A) (f : A → B) : tgt (move f m) = ren f (tgt m) := by
  induction m generalizing B with
  | name => rfl
  | app _ _ l r => simp only [move,tgt,ren,l,r]
  | lam _ l => simp only [move,tgt,ren,l]
  | cut _ _ l r => simp only [move,tgt,l,r,contractRen]

theorem srcOver (s : A → Plan B) :
    (fun i => src (over s i)) = up (fun i => src (s i)) := by
  funext i
  cases i with
  | none => rfl
  | some => rw [over,srcMove]; rfl

theorem tgtOver (s : A → Plan B) :
    (fun i => tgt (over s i)) = up (fun i => tgt (s i)) := by
  funext i
  cases i with
  | none => rfl
  | some => rw [over,tgtMove]; rfl

theorem srcBind (m : Plan A) (s : A → Plan B) :
    src (bind s m) = sub (fun i => src (s i)) (src m) := by
  induction m generalizing B with
  | name => rfl
  | app _ _ l r => simp only [bind,src,sub,l,r]
  | lam _ l => simp only [bind,src,sub,l,srcOver]
  | cut _ _ l r => simp only [bind,src,sub,l,r,srcOver]

theorem tgtBind (m : Plan A) (s : A → Plan B) :
    tgt (bind s m) = sub (fun i => tgt (s i)) (tgt m) := by
  induction m generalizing B with
  | name => rfl
  | app _ _ l r => simp only [bind,tgt,sub,l,r]
  | lam _ l => simp only [bind,tgt,sub,l,tgtOver]
  | cut _ _ l r => simp only [bind,tgt,l,r,tgtOver,contractSub]

theorem srcAt (a : Plan (Option A)) (x : Plan A) :
    src (bind (at0 x) a) = sub (plug (src x)) (src a) := by
  rw [srcBind]
  congr 1
  funext t
  cases t <;> rfl

theorem tgtAt (a : Plan (Option A)) (x : Plan A) :
    tgt (bind (at0 x) a) = sub (plug (tgt x)) (tgt a) := by
  rw [tgtBind]
  congr 1
  funext t
  cases t <;> rfl

inductive H : Plan A → Plan A → Prop where
  | take {a : Plan (Option A)} {x : Plan A} :
      H (app (lam a) x) (bind (at0 x) a)
  | drop {a : Plan (Option A)} {x : Plan A} :
      H (cut a x) (bind (at0 x) a)
  | left {m n x : Plan A} : H m n → H (app m x) (app n x)

inductive W : Plan A → Plan A → Prop where
  | refl {m : Plan A} : W m m
  | step {m n p : Plan A} : H m n → W n p → W m p

theorem H.source (h : H x y) : WeakHead.Head (src x) (src y) := by
  induction h with
  | take | drop => rw [srcAt]; exact .root
  | left _ l => exact .left l

theorem H.target (h : H x y) : tgt x = tgt y ∨ WeakHead.Head (tgt x) (tgt y) := by
  induction h with
  | take => rw [tgtAt]; exact .inr .root
  | drop => rw [tgtAt]; exact .inl rfl
  | left _ l =>
    rcases l with e|k
    · left; rw [tgt,tgt,e]
    · exact .inr (.left k)

theorem H.fill (h : H x y) (s : A → Plan B) : H (bind s x) (bind s y) := by
  induction h with
  | take => rw [contract]; exact .take
  | drop => rw [contract]; exact .drop
  | left _ l => exact .left l

theorem H.det (h : H x y) (r : H x z) : y = z := by
  induction h generalizing z with
  | take =>
    cases r with
    | take => rfl
    | left u => cases u
  | drop => cases r; rfl
  | left u k =>
    cases r with
    | take => cases u
    | left g => rw [k g]

theorem W.source (h : W x y) : Path (src x) (src y) := by
  induction h with
  | refl => exact .refl
  | step r _ k => exact .step r.source k

theorem W.target (h : W x y) : Path (tgt x) (tgt y) := by
  induction h with
  | refl => exact .refl
  | step r _ k =>
    rcases r.target with g|p
    · rw [g]; exact k
    · exact .step p k

theorem W.fill (h : W x y) (s : A → Plan B) : W (bind s x) (bind s y) := by
  induction h with
  | refl => exact .refl
  | step r _ l => exact .step (r.fill _) l

theorem W.det (h : W x (lam a)) (r : W x (lam b)) : a = b := by
  generalize e : lam a = l at h
  induction h with
  | refl =>
    cases e
    cases r with
    | refl => rfl
    | step d _ => cases d
  | step g _ k =>
    cases r with
    | refl => cases g
    | step d t =>
      cases g.det d
      exact k t e


theorem canStep (x : Plan A) {r : T A} (h : WeakHead.Head (src x) r) :
    ∃ y, H x y ∧ src y = r := by
  induction x with
  | name | lam => cases h
  | cut a v =>
    cases h with
    | root => exact ⟨_,.drop,srcAt _ _⟩
    | left f => cases f
  | app m n u _ =>
    rw [src] at h
    generalize d : src m = l at h
    cases h with
    | root =>
      cases m with
      | lam b => cases d; exact ⟨_,.take,srcAt _ _⟩
      | name | app | cut => cases d
    | left g =>
      rw [← d] at g
      obtain ⟨_,q,e⟩ := u g
      exact ⟨_,.left q,congrArg (fun t => t ◇ src n) e⟩

theorem canPath (x : Plan A) {r : T A} (h : Path (src x) r) :
    ∃ y, W x y ∧ src y = r := by
  generalize e : src x = l at h
  induction h generalizing x with
  | refl => exact ⟨x,.refl,e⟩
  | step t _ k =>
    rw [← e] at t
    obtain ⟨_,u,f⟩ := canStep x t
    obtain ⟨_,s,v⟩ := k _ f
    exact ⟨_,.step u s,v⟩

theorem canLam (x : Plan A) {r : T (Option A)} (h : Red (src x) (.lam r)) :
    ∃ a, W x (lam a) := by
  obtain ⟨_,v,u⟩ := WeakHead.factor h
  cases u with
  | lam d =>
    obtain ⟨y,w,e⟩ := canPath x v
    cases y with
    | lam a => exact ⟨_,w⟩
    | name | app | cut => cases e

end Plan
open Plan

/-- Count root application pushes from zero in the inlined weak head run. -/
inductive Visit : T A → Nat → T A → T A → Prop where
  | here {u v : T A} : Visit (u ◇ v) 0 u v
  | more {u v l r : T A} {b : T (Option A)} {i : Nat} :
      Path u (.lam b) → Visit (sub (plug v) b) i l r → Visit (u ◇ v) (i+1) l r

variable {u v l r f' : T A} {f g : T (Option A)} {k : A}

theorem uniqueHead (e : Path u (.lam f)) (h : Path u (.lam g)) : f = g := by
  generalize v : T.lam f = t at e
  induction e with
  | refl =>
    cases v
    cases h with
    | refl => rfl
    | step d _ => cases d
  | step a _ b =>
    cases h with
    | refl => cases a
    | step d t =>
      cases a.det d
      exact b t v

theorem Visit.unique (t : Visit u i l r) (s : Visit u i v f') : l = v ∧ r = f' := by
  induction t with
  | here => cases s; exact ⟨rfl,rfl⟩
  | more h _ d =>
    cases s with
    | more m n =>
      cases uniqueHead h m
      exact d n

def Probe (k : A) (u : T A) (i : Nat) := ∃ l r, Visit u i l r ∧ Red r (.var k)

theorem noVar (q : A) : ¬ Probe k (.var q) i := by
  rintro ⟨_,_,u,_⟩
  cases u

theorem now : Probe k (l ◇ r) 0 ↔ Red r (.var k) := by
  constructor
  · rintro ⟨_,_,q,t⟩
    cases q
    exact t
  · exact fun g => ⟨_,_,.here,g⟩

theorem later (h : Path l (.lam f)) :
    Probe k (l ◇ r) (i+1) ↔ Probe k (sub (plug r) f) i := by
  constructor
  · rintro ⟨_,_,q,t⟩
    cases q with
    | more p a =>
      cases uniqueHead h p
      exact ⟨_,_,a,t⟩
  · rintro ⟨_,_,q,t⟩
    exact ⟨_,_,.more h q,t⟩

theorem varEnd (p : Red (.var k) v) : v = .var k := by
  generalize e : T.var k = m at p
  induction p with
  | refl => rfl
  | step h _ f =>
    cases e
    cases h
    exact f rfl

theorem varCommon (g : Par u v) : Red u (.var k) ↔ Red v (.var k) := by
  constructor
  · intro l
    obtain ⟨_,e,w⟩ := l.confluent (.step g .refl)
    rw [varEnd e] at w
    exact w
  · exact fun f => .step g f

/-- Keep the specific two retained applications. One charged visit
    is lost for each marked root in between. Work on operators is
    handled by W and does not change the root index. -/
inductive Match : Plan A → Nat → Nat → Prop where
  | stop {c d : Plan A} : Match (app c d) 0 0
  | more {c d : Plan A} {a : Plan (Option A)} {i j : Nat} :
      W c (lam a) → Match (bind (at0 d) a) i j → Match (app c d) (i+1) (j+1)
  | skip {d : Plan A} {a : Plan (Option A)} {i j : Nat} :
      Match (bind (at0 d) a) i j → Match (cut a d) (i+1) j


theorem Match.actual (h : Match x i j) :
    ∃ c d, Visit (src x) i (src c) (src d) ∧ Visit (tgt x) j (tgt c) (tgt d) := by
  induction h with
  | stop => exact ⟨_,_,.here,.here⟩
  | more r _ w =>
    obtain ⟨_,_,l,k⟩ := w
    rw [srcAt] at l
    rw [tgtAt] at k
    exact ⟨_,_,.more r.source l,.more r.target k⟩
  | skip _ w =>
    obtain ⟨_,_,l,k⟩ := w
    rw [srcAt] at l
    rw [tgtAt] at k
    exact ⟨_,_,.more .refl l,k⟩

/-- The matching is calculated on the supplied data. Opening a slot in
    it need not allow the same run to complete. Failure to arrive on
    either side cannot manufacture a successful open test on the other. -/
theorem Match.reflect (h : Match x i j) (v : Plan B) (s : B → Plan A)
    (e : bind s v = x) (t : B) : Probe t (src v) i ↔ Probe t (tgt v) j := by
  induction h generalizing B with
  | stop =>
    cases v with
    | name k => exact iff_of_false (noVar k) (noVar k)
    | cut | lam => cases e
    | app c d => exact now.trans ((varCommon (realize d)).trans now.symm)
  | @more c d a i j r _ u =>
    cases v with
    | name k => exact iff_of_false (noVar k) (noVar k)
    | cut | lam => cases e
    | app l m =>
      cases e
      by_cases g : ∃ f, W l (lam f)
      · obtain ⟨f,w⟩ := g
        have b : W (bind s l) (lam (bind (over s) f)) := w.fill _
        cases r.det b
        have k := u (bind (at0 m) f) s (contract _ _ _) t
        rw [srcAt,tgtAt] at k
        exact (later w.source).trans (k.trans (later w.target).symm)
      · apply iff_of_false
        · rintro ⟨_,_,q,_⟩
          cases q with
          | more v _ => exact g (canLam l v.red)
        · rintro ⟨_,_,q,_⟩
          cases q with
          | more v _ => exact g (canLam l (.step (realize l) v.red))
  | @skip d a i j _ u =>
    cases v with
    | name k => exact iff_of_false (noVar k) (noVar k)
    | app | lam => cases e
    | cut l m =>
      cases e
      have k := u (bind (at0 m) l) s (contract _ _ _) t
      rw [srcAt,tgtAt] at k
      exact (later .refl).trans k

theorem sameMove (x : Plan A) (f : A → A) (h : ∀ i, f i = i) : move f x = x := by
  induction x with
  | name i => rw [move,h]
  | app _ _ l r => rw [move,l _ h,r _ h]
  | lam _ l =>
    rw [move,l _ (by rintro (_|i); rfl; exact congrArg some (h i))]
  | cut _ _ l r =>
    rw [move,l _ (by rintro (_|i); rfl; exact congrArg some (h i)),r _ h]

def ask (u : T A) (n : Nat) := Probe none (ren some u ◇ T.var none) n

theorem preserved (h : Match (app x y) i j) : ask (src x) i ↔ ask (tgt x) j := by
  have a : bind (at0 y) (app (move some x) (name none)) = app x y := by
    rw [Plan.bind,bindMove]
    change app (bind name x) y = app x y
    rw [bindId]
  have r := h.reflect _ _ a none
  rw [src,tgt,srcMove,tgtMove] at r
  exact r

#print axioms Plan.allPar
#print axioms Match.actual
#print axioms Match.reflect
#print axioms preserved


theorem headFill {u v : T A} (h : WeakHead.Head u v) (s : A → T B) :
    WeakHead.Head (sub s u) (sub s v) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ k => exact .left k

theorem pathFill {u v : T A} (h : Path u v) (s : A → T B) :
    Path (sub s u) (sub s v) := by
  induction h with
  | refl => exact .refl
  | step t _ w => exact .step (headFill t _) w

theorem Visit.fill (h : Visit u i l r) (s : A → T B) :
    Visit (sub s u) i (sub s l) (sub s r) := by
  induction h with
  | here => exact .here
  | more m _ w =>
    rw [contractSub] at w
    exact .more (pathFill m _) w

theorem redFill (h : Red u v) (s : A → T B) :
    Red (sub s u) (sub s v) := h.map (fun d => d.subst (fun _ => .refl _))

theorem transmit (h : ask u i) (t : Visit (u ◇ v) i l r) (d : Red v (.var k)) :
    Red r (.var k) := by
  obtain ⟨_,_,p,q⟩ := h
  have g := p.fill (plug v)
  rw [sub,cancel] at g
  cases (g.unique t).2
  exact (redFill q (plug v)).trans d

def Zero (u : T A) := ∀ b, ¬ Red u (.lam b)
def Locked (u : T A) := ren (fun _ => true) u = ren (fun _ => false) u

theorem subRenEq (m : T A) (f : A → B) : sub (fun i => T.var (f i)) m = ren f m :=
  (subRen m f T.var).symm.trans (subId _)

theorem lockedNo (e : Locked u) (k : A) (i : Nat) : ¬ Probe k u i := by
  rintro ⟨_,_,p,d⟩
  have l := p.fill (fun _ => T.var true)
  have f := p.fill (fun _ => T.var false)
  have g := redFill d (fun _ => T.var true)
  have t := redFill d (fun _ => T.var false)
  rw [subRenEq] at l f
  rw [show ren (fun _ => true) u = ren (fun _ => false) u from e] at l
  rw [(l.unique f).2] at g
  obtain ⟨_,q,s⟩ := g.confluent t
  cases (varEnd q).symm.trans (varEnd s)

theorem keepApp (h : Zero l) (v : Red (l ◇ r) u) : ∃ c d, u = c ◇ d := by
  generalize e : l ◇ r = w at v
  induction v generalizing l r with
  | refl => exact ⟨_,_,e.symm⟩
  | step t _ k =>
    cases e
    cases t with
    | app a _ => exact k (fun b r => h b (.step a r)) rfl
    | root => exact (h _ .refl).elim

inductive Neutral : T A → Prop where
  | var (i : A) : Neutral (.var i)
  | app {l r : T A} : Neutral l → Neutral (l ◇ r)

theorem Neutral.kept (p : Neutral u) {s : A → T B} (h : ∀ i, Zero (s i)) :
    Zero (sub s u) := by
  induction p with
  | var i => exact h i
  | app _ w =>
    intro b d
    obtain ⟨_,_,e⟩ := keepApp w d
    cases e

theorem prior (m : T A) :
    (∃ n, WeakHead.Head m n) ∨ (∃ b, m = .lam b) ∨ Neutral m := by
  induction m with
  | var i => exact .inr (.inr (.var i))
  | lam b _ => exact .inr (.inl ⟨b,rfl⟩)
  | app x y f _ =>
    rcases f with ⟨_,h⟩|⟨_,rfl⟩|d
    · exact .inl ⟨_,.left h⟩
    · exact .inl ⟨_,.root⟩
    · exact .inr (.inr (.app d))

theorem getLam (m : T A) {s : A → T B} (h : ∀ i, Zero (s i))
    {b : T (Option B)} (p : Path (sub s m) (.lam b)) :
    ∃ a, Path m (.lam a) ∧ sub (up s) a = b := by
  generalize e : sub s m = g at p
  generalize f : T.lam b = v at p
  induction p generalizing m with
  | refl =>
    rw [← e] at f
    cases m with
    | var i => exact (h i _ (by rw [f]; exact .refl)).elim
    | app => cases f
    | lam => cases f; exact ⟨_,.refl,rfl⟩
  | step g t k =>
    cases e
    rcases prior m with ⟨_,v⟩|⟨_,rfl⟩|q
    · obtain ⟨_,w,z⟩ := k _ ((headFill v s).det g) f
      exact ⟨_,.step v w,z⟩
    · cases g
    · exact (q.kept h _ (by rw [f]; exact (Path.step g t).red)).elim


def Supply (s : A → T B) (k : A) (t : B) :=
  s k = .var t ∧ (∀ i, Zero (s i)) ∧ ∀ i, i ≠ k → Locked (s i)

variable {s : A → T B} {t : B}

theorem freshVar (u : T A) (h : Supply s k t) (p : Red (sub s u) (.var t)) :
    Red u (.var k) := by
  obtain ⟨_,v,q⟩ := WeakHead.factor p
  clear p
  cases q with
  | var =>
    generalize e : sub s u = m at v
    generalize f : T.var t = y at v
    induction v generalizing u with
    | refl =>
      rw [← e] at f
      cases u with
      | var i =>
        by_cases c : i = k
        · rw [c]; exact .refl
        · have g := h.2.2 i c
          change T.var t = s i at f
          rw [← f] at g
          change T.var true = T.var false at g
          cases g
      | app | lam => cases f
    | step g a m =>
      cases e
      rcases prior u with ⟨_,b⟩|⟨_,rfl⟩|n
      · exact .step b.par (m _ ((headFill b s).det g) f)
      · cases g
      · cases n with
        | var i =>
          by_cases c : i = k
          · rw [c]; exact .refl
          · have q := h.2.2 i c
            have y := redFill (Path.step g a).red (fun _ => T.var true)
            have z := redFill (Path.step g a).red (fun _ => T.var false)
            rw [← f,subRenEq] at y z
            change Red (ren (fun _ => true) (s i)) (.var true) at y
            rw [show ren (fun _ => true) (s i) = _ from q] at y
            obtain ⟨_,l,r⟩ := y.confluent z
            cases (varEnd l).symm.trans (varEnd r)
        | app r =>
          obtain ⟨_,_,a⟩ := keepApp (r.kept h.2.1) (Path.step g a).red
          cases f.trans a

theorem restore (u : T A) (h : Supply s k t) :
    Probe t (sub s u) i ↔ Probe k u i := by
  constructor
  · intro j
    induction i generalizing u with
    | zero =>
      cases u with
      | var m =>
        by_cases d : m = k
        · rw [d,sub,h.1] at j
          exact (noVar _ j).elim
        · exact (lockedNo (h.2.2 m d) _ _ j).elim
      | app _ a => exact now.mpr (freshVar a h (now.mp j))
      | lam =>
        obtain ⟨_,_,v,_⟩ := j
        cases v
    | succ i w =>
      cases u with
      | var m =>
        by_cases d : m = k
        · rw [d,sub,h.1] at j
          exact (noVar _ j).elim
        · exact (lockedNo (h.2.2 m d) _ _ j).elim
      | app c d =>
        obtain ⟨_,_,v,r⟩ := j
        cases v with
        | more q g =>
          obtain ⟨_,m,rfl⟩ := getLam c h.2.1 q
          refine (later m).mpr (w _ ?_)
          rw [contractSub]
          exact ⟨_,_,g,r⟩
      | lam =>
        obtain ⟨_,_,v,_⟩ := j
        cases v
  · rintro ⟨_,_,v,r⟩
    refine ⟨_,_,v.fill s,?_⟩
    have q := redFill r s
    rw [sub,h.1] at q
    exact q

theorem fixedSupply (B : Closed) (v : Zero B) :
    Supply (up (fun _ : Unit => B)) none none := by
  refine ⟨rfl,?_,?_⟩
  · rintro (_|a) b g
    · cases varEnd g
    · obtain ⟨t,r,e⟩ := Recurrence.unrename B g
      cases t with
      | var | app => cases e
      | lam => exact v _ r
  · rintro (_|a) d
    · exact (d rfl).elim
    · rw [Locked,up,renRen,renRen]
      congr 1
      funext a
      cases a

theorem askOpen (B : Closed) (v : Zero B) (u : T Unit) :
    ask (sub (fun _ => B) u) i ↔ ask u i := by
  unfold ask
  have g := restore (ren some u ◇ T.var none) (i := i) (fixedSupply B v)
  rw [sub,subRen,sub] at g
  rw [renSub]
  exact g

#print axioms transmit
#print axioms restore
#print axioms askOpen

namespace Plan
/-- The measure is the one in WeakHead.Cost evaluated on these
    particular contraction choices, not minimized over the endpoints. -/
def work {A : Type} : Plan A → Nat
  | name _ => 0
  | app c d => work c + work d
  | lam r => work r
  | cut r d => work r + mass (fee (work d)) (tgt r) + 1

theorem workMove (p : Plan A) (f : A → B) : work (move f p) = work p := by
  induction p generalizing B with
  | name => rfl
  | app _ _ l r => rw [move,work,work,l,r]
  | lam _ l => rw [move,work,work,l]
  | @cut A b d l r =>
    rw [move,work,work,l,r,tgtMove,renMass]
    congr 3
    funext j
    cases j <;> rfl

theorem workOver (s : A → Plan B) :
    (fun i => work (over s i)) = push (fun i => work (s i)) := by
  funext i
  cases i with
  | none => rfl
  | some => rw [over,workMove]; rfl

theorem workBind (p : Plan A) (s : A → Plan B) :
    work (bind s p) = work p + mass (fun a => work (s a)) (tgt p) := by
  induction p generalizing B with
  | name => rw [bind,work,tgt,mass,Nat.zero_add]
  | app _ _ l r =>
    rw [bind,work,work,l,r,tgt,mass]
    omega
  | lam _ l => rw [bind,work,work,l,tgt,mass,workOver]
  | cut _ _ l r =>
    rw [bind,work,work,l,r,tgt,tgtBind,tgtOver,workOver,feeSub,feeSum,plugMass]
    omega

theorem workDrop (b : Plan (Option A)) (d : Plan A) :
    work (bind (at0 d) b) < work (cut b d) := by
  have e : (fun i => work (at0 d i)) = fee (work d) := by
    funext i
    cases i <;> rfl
  rw [workBind,work,e]
  omega

end Plan

theorem everyVisit (p : Plan A) {j : Nat} {l r : T A} (v : Visit (tgt p) j l r) :
    ∃ i, Match p i j := by
  cases p with
  | name | lam => cases v
  | app c d =>
    cases v with
    | here => exact ⟨_,.stop⟩
    | more h v =>
      obtain ⟨a,g⟩ := canLam c (.step (realize c) h.red)
      cases uniqueHead h g.target
      rw [← tgtAt] at v
      obtain ⟨_,q⟩ := everyVisit _ v
      exact ⟨_,.more g q⟩
  | cut b d =>
    rw [tgt,← tgtAt] at v
    obtain ⟨_,q⟩ := everyVisit _ v
    exact ⟨_,.skip q⟩
termination_by (j,work p)
decreasing_by
  all_goals subst_vars
  all_goals first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (workDrop _ _)

theorem Match.unique (h : Match x i j) {s : Nat} (e : Match x s j) : i = s := by
  induction h generalizing s with
  | stop => cases e; rfl
  | more r _ w =>
    cases e with
    | more l m => cases r.det l; exact congrArg Nat.succ (w m)
  | skip _ w =>
    cases e with
    | skip g => exact congrArg Nat.succ (w g)

theorem Match.strict (h : Match x i j) {c s : Nat} (e : Match x c s) (d : j < s) : i < c := by
  induction h generalizing c s with
  | stop => cases e <;> omega
  | more r _ w =>
    cases e with
    | stop => omega
    | more l m =>
      cases r.det l
      exact Nat.succ_lt_succ (w m (Nat.lt_of_succ_lt_succ d))
  | skip _ w =>
    cases e with
    | skip g => exact Nat.succ_lt_succ (w g d)

theorem Match.tail (h : Match x i j) {c s : Nat} (e : Match x (i+c) (j+s)) :
    ∃ l r, Visit (src x) i (src l) (src r) ∧ Visit (tgt x) j (tgt l) (tgt r) ∧
      Match (app l r) c s := by
  induction h with
  | stop =>
    rw [Nat.zero_add,Nat.zero_add] at e
    exact ⟨_,_,.here,.here,e⟩
  | more g _ w =>
    rw [Nat.succ_add,Nat.succ_add] at e
    cases e with
    | more m n =>
      cases g.det m
      obtain ⟨_,_,l,r,d⟩ := w n
      rw [srcAt] at l
      rw [tgtAt] at r
      exact ⟨_,_,.more g.source l,.more g.target r,d⟩
  | skip _ w =>
    rw [Nat.succ_add] at e
    cases e with
    | skip q =>
      obtain ⟨_,_,l,r,d⟩ := w q
      rw [srcAt] at l
      rw [tgtAt] at r
      exact ⟨_,_,.more .refl l,r,d⟩

def Test (u : T A) (i c : Nat) := ∃ l r, Visit u i l r ∧ ask l c

theorem sameTest (v : Visit u i l r) {c : Nat} : Test u i c ↔ ask l c := by
  constructor
  · rintro ⟨_,_,f,g⟩
    rw [(v.unique f).1]
    exact g
  · exact fun g => ⟨_,_,v,g⟩

theorem pair (h : Match x i j) {c s : Nat} (e : Match x (i+c) (j+s)) :
    Test (src x) i c ↔ Test (tgt x) j s := by
  obtain ⟨_,_,l,r,g⟩ := h.tail e
  exact (sameTest l).trans ((preserved g).trans (sameTest r).symm)

#print axioms everyVisit
#print axioms Match.unique
#print axioms Match.strict
#print axioms pair

theorem Visit.tail (p : Visit u i l r) {c : Nat} {m n : T A}
    (q : Visit u (i+c) m n) : Visit (l ◇ r) c m n := by
  induction p with
  | here =>
    rw [Nat.zero_add] at q
    exact q
  | more f _ w =>
    rw [Nat.succ_add] at q
    cases q with
    | more g z =>
      cases uniqueHead f g
      exact w z

def Returns (k : A) (u : T A) (i : Nat) := Probe k u i

theorem Test.advance {c : Nat} (p : Test u i c) (a : Returns k u i)
    {m n : T A} (q : Visit u (i+c) m n) : Returns k u (i+c) := by
  obtain ⟨_,_,t,r⟩ := a
  exact ⟨_,_,q,transmit ((sameTest t).mp p) (t.tail q) r⟩

theorem Test.openMatch {u l r : T Unit} {c : Nat} (v : Visit u i l r)
    {B : Closed} (d : Zero B) :
    Test (sub (fun _ => B) u) i c ↔ Test u i c := by
  exact (sameTest (v.fill _)).trans ((askOpen B d _).trans (sameTest v).symm)

theorem progression {u : T Unit} {d N : Nat}
    (all : ∀ i, ∃ l r, Visit u i l r)
    (shift : ∀ i, N ≤ i → Test u i d → Test u (i+d) d)
    (p : Test u i d) (r : Returns () u i) (a : N ≤ i) :
    ∀ n : Nat, Returns () u (i + n*d) := by
  have g : ∀ n : Nat, Test u (i + n*d) d ∧ Returns () u (i + n*d) := by
    intro n
    induction n with
    | zero => rw [Nat.zero_mul,Nat.add_zero]; exact ⟨p,r⟩
    | succ n w =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      obtain ⟨_,_,v⟩ := all (i+n*d+d)
      exact ⟨shift _ (by omega) w.1,w.1.advance w.2 v⟩
  exact fun n => (g n).2

#print axioms Test.advance
#print axioms Test.openMatch
#print axioms progression
end Geometry.Reuse

```
