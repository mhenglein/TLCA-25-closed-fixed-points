# certified.lean

Historical Lean input for hourly/20261227-0828/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace Link
open FrontierResearch
-- The first coordinate binds ordinary variables. The second binds local marks.
-- Each box carries its event number, a live flag, and references to exterior boxes.
inductive D : Type → Type → Type 1 where
  | var {A B : Type} : A → D A B
  | lam {A B : Type} : D (Option A) B → D A B
  | app {A B : Type} : D A B → D A B → D A B
  | tag {A B : Type} : B → D A B → D A B
  | box {A B : Type} : Nat → Bool → List B → D A (Option B) → D A B
open D
variable {A B C E H K : Type}

def drop {A B : Type} : D A B → T A
  | var i => T.var i
  | lam t => T.lam (drop t)
  | app t u => T.app (drop t) (drop u)
  | tag _ t | box _ _ _ t => drop t

def rn {A B C E : Type} (f : A → C) (g : B → E) : D A B → D C E
  | var i => var (f i)
  | lam t => lam (rn (Option.map f) g t)
  | app t u => app (rn f g t) (rn f g u)
  | tag i t => tag (g i) (rn f g t)
  | box j v l t => box j v (l.map g) (rn f (Option.map g) t)

def inc (f : A → D C E) : Option A → D (Option C) E
  | none => var none
  | some i => rn some id (f i)
def wk (f : A → D C E) (i : A) := rn id some (f i)

def ps {A B C E : Type} (f : A → D C E) (g : B → E) : D A B → D C E
  | var i => f i
  | lam t => lam (ps (inc f) g t)
  | app t u => app (ps f g t) (ps f g u)
  | tag i t => tag (g i) (ps f g t)
  | box j v l t => box j v (l.map g) (ps (wk f) (Option.map g) t)

def give (u : D A B) : Option A → D A B
  | none => u
  | some i => var i

theorem rn_rn (x : D A B) (f : A → C) (g : B → E) (k : C → H) (h : E → K) :
    rn k h (rn f g x) = rn (k ∘ f) (h ∘ g) x := by
  induction x generalizing C E H K with
  | var => rfl
  | tag _ _ ih => simp only [rn,ih,Function.comp_apply]
  | app _ _ l r => simp only [rn,l,r]
  | lam _ ih =>
    simp only [rn,ih]
    congr 2
    funext i;cases i <;> rfl
  | box _ _ _ _ ih =>
    simp only [rn,ih,List.map_map]
    congr 2
    funext i;cases i <;> rfl

theorem ps_rn (x : D A B) (f : A → C) (g : B → E) (k : C → D H K) (h : E → K) :
    ps k h (rn f g x) = ps (k ∘ f) (h ∘ g) x := by
  induction x generalizing C E H K with
  | var => rfl
  | tag _ _ ih => simp only [rn,ps,ih,Function.comp_apply]
  | app _ _ l r => simp only [rn,ps,l,r]
  | lam _ ih =>
    simp only [rn,ps,ih]
    congr 2
    funext i;cases i <;> rfl
  | box _ _ _ _ ih =>
    simp only [rn,ps,ih,List.map_map]
    congr 2
    funext i;cases i <;> rfl

theorem rn_ps (x : D A B) (f : A → D C E) (g : B → E) (k : C → H) (h : E → K) :
    rn k h (ps f g x) = ps (rn k h ∘ f) (h ∘ g) x := by
  induction x generalizing C E H K with
  | var => rfl
  | tag _ _ ih => simp only [rn,ps,ih,Function.comp_apply]
  | app _ _ l r => simp only [rn,ps,l,r]
  | lam _ ih =>
    simp only [rn,ps,ih]
    congr 2
    funext i;cases i with
    | none => rfl
    | some => simp only [Function.comp_apply,inc,rn_rn];rfl
  | box _ _ _ _ ih =>
    simp only [rn,ps,ih,List.map_map]
    congr 2
    · funext i;simp only [Function.comp_apply,wk,rn_rn];rfl
    · funext i;cases i <;> rfl

theorem ps_ps (x : D A B) (f : A → D C E) (g : B → E) (k : C → D H K) (h : E → K) :
    ps k h (ps f g x) = ps (ps k h ∘ f) (h ∘ g) x := by
  induction x generalizing C E H K with
  | var => rfl
  | tag _ _ ih => simp only [ps,ih,Function.comp_apply]
  | app _ _ l r => simp only [ps,l,r]
  | lam _ ih =>
    simp only [ps,ih]
    congr 2
    funext i;cases i with
    | none => rfl
    | some => simp only [Function.comp_apply,inc,ps_rn,rn_ps];rfl
  | box _ _ _ _ ih =>
    simp only [ps,ih,List.map_map]
    congr 2
    · funext i;simp only [Function.comp_apply,wk,ps_rn,rn_ps];rfl
    · funext i;cases i <;> rfl

theorem oid : (Option.map id : Option A → Option A) = id := by
  funext i;cases i <;> rfl

theorem pid (x : D A B) : ps var id x = x := by
  induction x with
  | var => rfl
  | tag _ _ ih => simp [ps,ih]
  | app _ _ l r => simp [ps,l,r]
  | @lam A B _ ih =>
    have e : inc (var (A:=A) (B:=B)) = var := by funext i;cases i <;> rfl
    simp [ps,e,ih]
  | @box A B _ _ _ _ ih =>
    have e : wk (var (A:=A) (B:=B)) = var := by rfl
    simp only [ps,e,oid,ih,List.map_id]

theorem subst (z : D (Option A) B) (u : D A B) (f : A → D C E) (g : B → E) :
    ps f g (ps (give u) id z) = ps (give (ps f g u)) id (ps (inc f) g z) := by
  rw [ps_ps,ps_ps]
  congr 1
  funext i; cases i with
  | none => rfl
  | some i =>
    simp only [Function.comp_apply,inc,give,ps_rn]
    exact (pid (f i)).symm

theorem rename (z : D (Option A) B) (u : D A B) (f : A → C) (g : B → E) :
    rn f g (ps (give u) id z) = ps (give (rn f g u)) id (rn (Option.map f) g z) := by
  rw [rn_ps,ps_rn]
  congr 1
  funext i; cases i <;> rfl

theorem dropRn (x : D A B) (f : A → C) (g : B → E) :
    drop (rn f g x) = ren f (drop x) := by
  induction x generalizing C E <;> simp only [rn,drop,ren, *]

theorem trivialRen (x : T A) : ren id x = x := by
  induction x <;> simp [ren, *]

theorem dropPs (x : D A B) (f : A → D C E) (g : B → E) :
    drop (ps f g x) = sub (drop ∘ f) (drop x) := by
  induction x generalizing C E with
  | var => rfl
  | tag _ _ ih => exact ih _ _
  | app _ _ l r => simp only [ps,drop,sub,l,r]
  | lam _ ih =>
    simp only [ps,drop,sub,ih]
    congr 2
    funext a
    cases a with
    | none => rfl
    | some a => simp only [Function.comp_apply,inc,dropRn];rfl
  | box _ _ _ _ ih =>
    simp only [ps,drop,ih]
    congr 1
    funext a
    simp only [Function.comp_apply,wk,dropRn,trivialRen]

inductive Hit : {A B : Type} → D A B → D A B → D A B → Prop
 | fire {A B : Type} (b : D (Option A) B) (n : D A B) :
     Hit (lam b) n (ps (give n) id b)
 | relay {A B : Type} {m n o : D A B} (b : B) : Hit m (tag b n) o →
     Hit (tag b m) n (tag b o)
 | cross {A B : Type} {m o : D A (Option B)} {n : D A B}
     (i : Nat) (live : Bool) (ref : List B) : Hit m (rn id some n) o →
     Hit (box i live ref m) n (box i false ref o)

variable {m n o u v x y : D A B}
theorem Hit.plain (s : Hit m n o) :
    ∃ b, drop m = T.lam b ∧ drop o = sub (plug (drop n)) b := by
  induction s with
  | fire b a =>
    refine ⟨_,rfl,?_⟩
    rw [dropPs]
    congr 1
    funext i;cases i <;> rfl
  | relay _ _ ih => exact ih
  | cross _ _ _ _ ih => simpa only [drop,dropRn,trivialRen] using ih

theorem Hit.det (s : Hit m n o) (t : Hit m n u) : o=u := by
  induction s with
  | fire => cases t;rfl
  | relay _ _ ih =>
    cases t with
    | relay _ h => rw [ih h]
  | cross _ _ _ _ ih =>
    cases t with
    | cross _ _ _ h => rw [ih h]

theorem Hit.rename (s : Hit m n o) (f : A → C) (g : B → E) :
    Hit (rn f g m) (rn f g n) (rn f g o) := by
  induction s generalizing C E with
  | fire => rw [Link.rename];exact .fire ..
  | relay _ _ ih => exact .relay _ (ih _ _)
  | cross _ _ _ _ ih =>
    simp only [rn]
    apply Hit.cross
    rw [rn_rn]
    specialize ih f (Option.map g)
    rw [rn_rn] at ih
    exact ih

theorem Hit.subst (s : Hit m n o) (f : A → D C E) (g : B → E) :
    Hit (ps f g m) (ps f g n) (ps f g o) := by
  induction s generalizing C E with
  | fire => rw [Link.subst];exact .fire ..
  | relay _ _ ih => exact .relay _ (ih _ _)
  | cross _ _ _ _ ih =>
    simp only [ps]
    apply Hit.cross
    rw [rn_ps]
    specialize ih (wk f) (Option.map g)
    rw [ps_rn] at ih
    exact ih

inductive Step : {A B : Type} → D A B → D A B → Prop
 | atom {A B : Type} (a : A) : Step (var a : D A B) (var a)
 | under {A B : Type} {f g : D (Option A) B} : Step f g → Step (lam f) (lam g)
 | pair {A B : Type} {f g x y : D A B} : Step f g → Step x y → Step (app f x) (app g y)
 | use {A B : Type} {f g : D A B} (b : B) : Step f g → Step (tag b f) (tag b g)
 | region {A B : Type} {f g : D A (Option B)} (i : Nat) (l : Bool) (r : List B) :
     Step f g → Step (box i l r f) (box i l r g)
 | root {A B : Type} {f g x y a t : D A B} : Hit f x a → Step f g → Step x y → Hit g y t →
     Step (app f x) t

theorem Step.refl (m : D A B) : Step m m := by
  induction m with
  | var => exact .atom _
  | lam _ ih => exact .under ih
  | app _ _ l r => exact .pair l r
  | tag _ _ ih => exact .use _ ih
  | box _ _ _ _ ih => exact .region _ _ _ ih

theorem Step.plain (s : Step m n) : Par (drop m) (drop n) := by
  induction s with
  | atom => exact .var _
  | under _ ih => exact .lam ih
  | pair _ _ l r => exact .app l r
  | use _ _ ih | region _ _ _ _ ih => exact ih
  | root a _ _ b l r =>
    obtain ⟨w,ew,_⟩ := a.plain
    obtain ⟨z,ez,o⟩ := b.plain
    rw [ew,ez] at l
    cases l with
    | lam h => rw [drop,ew,o]; exact .root h r

theorem Step.renamed (s : Step m n) (f : A → C) (g : B → E) :
    Step (rn f g m) (rn f g n) := by
  induction s generalizing C E with
  | atom => exact .atom _
  | under _ ih => exact .under (ih _ _)
  | pair _ _ l r => exact .pair (l _ _) (r _ _)
  | use _ _ ih => exact .use _ (ih _ _)
  | region _ _ _ _ ih => exact .region _ _ _ (ih _ _)
  | root a _ _ b l r => exact .root (a.rename f g) (l _ _) (r _ _) (b.rename f g)

theorem Step.supplied (s : Step m n) {f k : A → D C E} (g : B → E)
    (e : ∀ i, Step (f i) (k i)) : Step (ps f g m) (ps k g n) := by
  induction s generalizing C E with
  | atom => exact e _
  | under _ ih =>
    apply Step.under
    apply ih
    intro i;cases i with
    | none => exact .atom _
    | some i => exact (e i).renamed some id
  | pair _ _ l r => exact .pair (l g e) (r g e)
  | use _ _ ih => exact .use _ (ih g e)
  | region _ _ _ _ ih =>
    apply Step.region
    apply ih
    exact fun i => (e i).renamed id some
  | root a _ _ b l r => exact .root (a.subst f g) (l g e) (r g e) (b.subst k g)

theorem Hit.more (a : Hit m n o) (s : Step m u) (e : Step n v) :
    ∃ t, Hit u v t ∧ Step o t := by
  induction a with
  | fire =>
    cases s with
    | under h =>
      refine ⟨_, .fire _ _, h.supplied id ?_⟩
      intro i;cases i with
      | none => exact e
      | some => exact .atom _
  | relay i _ ih =>
    cases s with
    | use _ h =>
      obtain ⟨_,k,p⟩ := ih h (.use i e)
      exact ⟨_,.relay i k,.use i p⟩
  | cross i l r _ ih =>
    cases s with
    | region _ _ _ h =>
      obtain ⟨_,k,p⟩ := ih h (e.renamed id some)
      exact ⟨_,.cross i l r k,.region i false r p⟩

theorem Step.diamond (s : Step m n) (k : Step m o) : ∃ t, Step n t ∧ Step o t := by
  induction s with
  | atom => cases k;exact ⟨_,.atom _,.atom _⟩
  | under _ ih =>
    cases k with
    | under t => obtain ⟨_,a,b⟩ := ih t;exact ⟨_,.under a,.under b⟩
  | use i _ ih =>
    cases k with
    | use _ t => obtain ⟨_,a,b⟩ := ih t;exact ⟨_,.use i a,.use i b⟩
  | region i l r _ ih =>
    cases k with
    | region _ _ _ t =>
      obtain ⟨_,a,b⟩ := ih t
      exact ⟨_,.region i l r a,.region i l r b⟩
  | pair ls rs il ir =>
    cases k with
    | pair l r =>
      obtain ⟨_,a,b⟩ := il l
      obtain ⟨_,c,d⟩ := ir r
      exact ⟨_,.pair a c,.pair b d⟩
    | root e l r f =>
      obtain ⟨_,a,b⟩ := il l
      obtain ⟨_,c,d⟩ := ir r
      obtain ⟨_,g,_⟩ := e.more ls rs
      obtain ⟨_,z,t⟩ := f.more b d
      exact ⟨_,.root g a c z,t⟩
  | root e _ _ f il ir =>
    cases k with
    | pair l r =>
      obtain ⟨_,a,b⟩ := il l
      obtain ⟨_,c,d⟩ := ir r
      obtain ⟨_,g,_⟩ := e.more l r
      obtain ⟨_,z,t⟩ := f.more a c
      exact ⟨_,t,.root g b d z⟩
    | root _ l r g =>
      obtain ⟨_,a,b⟩ := il l
      obtain ⟨_,c,d⟩ := ir r
      obtain ⟨_,z,t⟩ := f.more a c
      obtain ⟨_,w,h⟩ := g.more b d
      rw [w.det z] at h
      exact ⟨_,t,h⟩

inductive Path {A B : Type} : D A B → D A B → Prop
 | refl (a : D A B) : Path a a
 | cons {x y z : D A B} : Step x y → Path y z → Path x z

theorem Path.cross (s : Path m n) (k : Step m o) : ∃ t, Step n t ∧ Path o t := by
  induction s generalizing o with
  | refl => exact ⟨_,k,.refl _⟩
  | cons s _ ih =>
    obtain ⟨_,a,b⟩ := s.diamond k
    obtain ⟨_,p,q⟩ := ih a
    exact ⟨_,p,.cons b q⟩
theorem Path.grid (s : Path m n) (k : Path m o) : ∃ t, Path n t ∧ Path o t := by
  induction s generalizing o with
  | refl => exact ⟨_,k,.refl _⟩
  | cons s _ ih =>
    obtain ⟨_,a,b⟩ := k.cross s
    obtain ⟨_,p,q⟩ := ih b
    exact ⟨_,p,.cons a q⟩

#print axioms Step.plain
#print axioms Hit.more
#print axioms Step.diamond
#print axioms Path.grid

-- p measures accessible links strictly above a position, q includes this level.
def extend (p : B → Nat) (k : Nat) : Option B → Nat
 | none => k
 | some b => p b

def best (p : B → Nat) : List B → Nat
 | [] => 0
 | b::u => max (p b) (best p u)

def level (p : B → Nat) (live : Bool) (ref : List B) :=
   if live then best p ref + 1 else 0

def OK {A B : Type} (k : Nat) (p q : B → Nat) : D A B → Prop
 | var _ => True
 | lam t => OK k q q t
 | app f t => OK k q q f ∧ OK k q q t
 | tag _ t => OK k p q t
 | box _ l r t =>
   level p l r ≤ k ∧ OK k (extend p 0) (extend q (level p l r)) t

def Below (p q : B → Nat) := ∀ b, p b ≤ q b
theorem belowRefl (p : B → Nat) : Below p p := fun _ => Nat.le_refl _
theorem belowExt {p q : B → Nat} {n y : Nat} (e : Below p q) (h : n ≤ y) :
    Below (extend p n) (extend q y) := by
  intro i;cases i with
  | none => exact h
  | some b => exact e b

theorem bmono (r : List B) {p : B → Nat} {q : E → Nat} {h : B → E}
    (m : ∀ i, q (h i) ≤ p i) : best q (r.map h) ≤ best p r := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons b r ih => simp only [List.map_cons,best];have := m b;omega

theorem lmono (l : Bool) (r : List B) {p : B → Nat} {q : E → Nat} {h : B → E}
    (m : ∀ i, q (h i) ≤ p i) : level q l (r.map h) ≤ level p l r := by
  have := bmono r m
  cases l <;> simp only [level, Bool.false_eq_true, if_true, if_false] <;> omega

variable {k : Nat} {p q : B → Nat}
theorem safeRn (x : D A B) (ok : OK k p q x) (f : A → C) (g : B → E)
    {r s : E → Nat} (a : ∀ i, r (g i) ≤ p i) (b : ∀ i, s (g i) ≤ q i) :
    OK k r s (rn f g x) := by
  induction x generalizing C E with
  | var => trivial
  | lam _ ih => exact ih ok _ _ b b
  | app _ _ l h => exact ⟨l ok.1 _ _ b b,h ok.2 _ _ b b⟩
  | tag _ _ ih => exact ih ok _ _ a b
  | box _ live ref _ ih =>
    have w := lmono live ref a
    refine ⟨Nat.le_trans w ok.1, ih ok.2 _ _ ?_ ?_⟩
    · intro i;cases i with
      | none => exact Nat.le_refl _
      | some v => exact a v
    · intro i;cases i with
      | none => exact w
      | some v => exact b v

theorem rid (x : D A B) : rn id id x = x := by
  induction x <;> simp only [rn,oid,List.map_id,id_eq, *]

theorem weaken (x : D A B) (ok : OK k p q x) {r s : B → Nat}
    (a : Below r p) (b : Below s q) : OK k r s x := by
  have := safeRn x ok id id a b
  rwa [rid] at this

theorem safePs (x : D A B) (ok : OK k p q x) (f : A → D C E) (g : B → E)
    {r s : E → Nat} (a : ∀ i, r (g i) ≤ p i) (b : ∀ i, s (g i) ≤ q i)
    (rs : Below r s) (h : ∀ i, OK k s s (f i)) : OK k r s (ps f g x) := by
  induction x generalizing C E with
  | var i => exact weaken (f i) (h i) rs (belowRefl _)
  | lam _ ih =>
    apply ih ok _ _ b b (belowRefl _)
    intro i;cases i with
    | none => trivial
    | some j => exact safeRn _ (h j) some id (belowRefl _) (belowRefl _)
  | app _ _ l t => exact ⟨l ok.1 _ _ b b (belowRefl _) h,t ok.2 _ _ b b (belowRefl _) h⟩
  | tag _ _ ih => exact ih ok _ _ a b rs h
  | box _ live ref _ ih =>
    have w := lmono live ref a
    refine ⟨Nat.le_trans w ok.1, ih ok.2 _ _ ?_ ?_ (belowExt rs (Nat.zero_le _)) ?_⟩
    · intro i;cases i with
      | none => exact Nat.le_refl _
      | some v => exact a v
    · intro i;cases i with
      | none => exact w
      | some v => exact b v
    · intro i
      exact safeRn _ (h i) id some (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

theorem Hit.keeps (s : Hit m n o) (d : Below p q)
    (l : OK k q q m) (r : OK k q q n) : OK k p q o := by
  induction s with
  | fire body a =>
    apply safePs body l (give a) id d (belowRefl _) d
    intro i;cases i with
    | none => exact r
    | some => trivial
  | relay _ _ ih => exact ih d l r
  | cross _ _ _ _ ih =>
    refine ⟨Nat.zero_le _, ih (belowExt d (Nat.le_refl 0)) ?_ ?_⟩
    · exact weaken _ l.2 (belowRefl _) (belowExt (belowRefl _) (Nat.zero_le _))
    · exact safeRn _ r id some (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

theorem Step.keeps (s : Step m n) (d : Below p q) (ok : OK k p q m) : OK k p q n := by
  induction s with
  | atom => trivial
  | under _ ih => exact ih (belowRefl _) ok
  | pair _ _ l r => exact ⟨l (belowRefl _) ok.1,r (belowRefl _) ok.2⟩
  | use _ _ ih => exact ih d ok
  | region _ _ _ _ ih => exact ⟨ok.1,ih (belowExt d (Nat.zero_le _)) ok.2⟩
  | root _ _ _ b l r => exact b.keeps d (l (belowRefl _) ok.1) (r (belowRefl _) ok.2)

theorem Path.keeps (s : Path m n) (d : Below p q) (ok : OK k p q m) : OK k p q n := by
  induction s with
  | refl => exact ok
  | cons u _ ih => exact ih (u.keeps d ok)

def ht {A : Type} : T A → Nat
 | .var _ => 1
 | .lam t => ht t + 1
 | .app f x => max (ht f) (ht x) + 1
def zero (B : Type) : B → Nat := fun _ => 0
def Covers (k : Nat) (t : D A B) := OK k (zero B) (zero B) t

theorem bestBound (r : List B) {d : Nat} (a : ∀ i, p i ≤ d) : best p r ≤ d := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons i _ ih => simp only [best];have := a i;omega

theorem initial (x : D A B) {d : Nat} (lim : d + ht (drop x) ≤ k)
    (a : ∀ i, p i ≤ d) (b : ∀ i, q i ≤ d+1) : OK k p q x := by
  induction x generalizing d with
  | var => trivial
  | lam _ ih =>
    simp only [drop,ht] at lim
    exact ih (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i))
  | app _ _ l r =>
    simp only [drop,ht] at lim
    exact ⟨l (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i)),
      r (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i))⟩
  | tag _ _ ih => exact ih lim a b
  | box i l r t ih =>
    have h : level p l r ≤ d+1 := by
      have := bestBound r a
      cases l <;> simp [level] <;> omega
    have pos : 1 ≤ ht (drop t) := by cases drop t <;> simp [ht]
    change d + ht (drop t) ≤ k at lim
    refine ⟨by omega, ih lim ?_ ?_⟩
    · intro j;cases j with
      | none => exact Nat.zero_le _
      | some v => exact a v
    · intro j;cases j with
      | none => exact h
      | some v => exact b v

theorem bounded (m : D A B) : Covers (ht (drop m)) m :=
  initial m (d:=0) (by omega) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)

theorem geometry {u' : Nat} (s : Path m n) (demand : ∀ k, Covers k n → u' ≤ k) :
    u' ≤ ht (drop m) :=
  demand _ (s.keeps (belowRefl _) (bounded m))

theorem cone {u' : Nat} (s : Path m n) (demand : ∀ a, Path n a → ∀ k, Covers k a → u' ≤ k)
    (t : Path m o) : u' ≤ ht (drop o) := by
  obtain ⟨z,l,r⟩ := s.grid t
  exact geometry r (demand z l)

#print axioms Step.keeps
#print axioms Path.keeps
#print axioms bounded
#print axioms geometry
#print axioms cone
def OKR {A B : Type} (k : Nat) (p q : B → Nat) : D A B → Prop
 | var _ => True
 | lam t => OKR k p q t
 | app f t => OKR k p q f ∧ OKR k q q t
 | tag _ t => OKR k p q t
 | box _ l r t =>
   level p l r ≤ k ∧ OKR k (extend p 0) (extend q (level p l r)) t

theorem safeRnR (x : D A B) (ok : OKR k p q x) (f : A → C) (g : B → E)
    {r s : E → Nat} (a : ∀ i, r (g i) ≤ p i) (b : ∀ i, s (g i) ≤ q i) :
    OKR k r s (rn f g x) := by
  induction x generalizing C E with
  | var => trivial
  | lam _ ih => exact ih ok _ _ a b
  | app _ _ l h => exact ⟨l ok.1 _ _ a b,h ok.2 _ _ b b⟩
  | tag _ _ ih => exact ih ok _ _ a b
  | box _ live ref _ ih =>
    have w := lmono live ref a
    refine ⟨Nat.le_trans w ok.1, ih ok.2 _ _ ?_ ?_⟩
    · intro i;cases i with
      | none => exact Nat.le_refl _
      | some v => exact a v
    · intro i;cases i with
      | none => exact w
      | some v => exact b v

theorem ridR (x : D A B) : rn id id x = x := by
  induction x <;> simp only [rn,oid,List.map_id,id_eq, *]

theorem weakenR (x : D A B) (ok : OKR k p q x) {r s : B → Nat}
    (a : Below r p) (b : Below s q) : OKR k r s x := by
  have := safeRnR x ok id id a b
  rwa [ridR] at this

theorem safePsR (x : D A B) (ok : OKR k p q x) (f : A → D C E) (g : B → E)
    {r s : E → Nat} (a : ∀ i, r (g i) ≤ p i) (b : ∀ i, s (g i) ≤ q i)
    (rs : Below r s) (h : ∀ i, OKR k s s (f i)) : OKR k r s (ps f g x) := by
  induction x generalizing C E with
  | var i => exact weakenR (f i) (h i) rs (belowRefl _)
  | lam _ ih =>
    apply ih ok _ _ a b rs
    intro i;cases i with
    | none => trivial
    | some j => exact safeRnR _ (h j) some id (belowRefl _) (belowRefl _)
  | app _ _ l t => exact ⟨l ok.1 _ _ a b rs h,t ok.2 _ _ b b (belowRefl _) h⟩
  | tag _ _ ih => exact ih ok _ _ a b rs h
  | box _ live ref _ ih =>
    have w := lmono live ref a
    refine ⟨Nat.le_trans w ok.1, ih ok.2 _ _ ?_ ?_ (belowExt rs (Nat.zero_le _)) ?_⟩
    · intro i;cases i with
      | none => exact Nat.le_refl _
      | some v => exact a v
    · intro i;cases i with
      | none => exact w
      | some v => exact b v
    · intro i
      exact safeRnR _ (h i) id some (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

theorem Hit.keepsR (s : Hit m n o) (d : Below p q)
    (l : OKR k p q m) (r : OKR k q q n) : OKR k p q o := by
  induction s with
  | fire body a =>
    apply safePsR body l (give a) id (belowRefl _) (belowRefl _) d
    intro i;cases i with
    | none => exact r
    | some => trivial
  | relay _ _ ih => exact ih d l r
  | cross _ _ _ _ ih =>
    refine ⟨Nat.zero_le _, ih (belowExt d (Nat.le_refl 0)) ?_ ?_⟩
    · exact weakenR _ l.2 (belowRefl _) (belowExt (belowRefl _) (Nat.zero_le _))
    · exact safeRnR _ r id some (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

theorem Step.keepsR (s : Step m n) (d : Below p q) (ok : OKR k p q m) : OKR k p q n := by
  induction s with
  | atom => trivial
  | under _ ih => exact ih d ok
  | pair _ _ l r => exact ⟨l d ok.1,r (belowRefl _) ok.2⟩
  | use _ _ ih => exact ih d ok
  | region _ _ _ _ ih => exact ⟨ok.1,ih (belowExt d (Nat.zero_le _)) ok.2⟩
  | root _ _ _ b l r => exact b.keepsR d (l d ok.1) (r (belowRefl _) ok.2)

theorem Path.keepsR (s : Path m n) (d : Below p q) (ok : OKR k p q m) : OKR k p q n := by
  induction s with
  | refl => exact ok
  | cons u _ ih => exact ih (u.keepsR d ok)

def htR {A : Type} : T A → Nat
 | .var _ => 1
 | .lam t => htR t
 | .app f x => max (htR f) (htR x + 1)
def zeroR (B : Type) : B → Nat := fun _ => 0
def CoversR (k : Nat) (t : D A B) := OKR k (zeroR B) (zeroR B) t

theorem bestBoundR (r : List B) {d : Nat} (a : ∀ i, p i ≤ d) : best p r ≤ d := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons i _ ih => simp only [best];have := a i;omega

theorem initialR (x : D A B) {d : Nat} (lim : d + htR (drop x) ≤ k)
    (a : ∀ i, p i ≤ d) (b : ∀ i, q i ≤ d+1) : OKR k p q x := by
  induction x generalizing d with
  | var => trivial
  | lam _ ih =>
    exact ih lim a b
  | app _ _ l r =>
    simp only [drop,htR] at lim
    exact ⟨l (d:=d) (by omega) a b,
      r (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i))⟩
  | tag _ _ ih => exact ih lim a b
  | box i l r t ih =>
    have h : level p l r ≤ d+1 := by
      have := bestBoundR r a
      cases l <;> simp [level] <;> omega
    have pos : 1 ≤ htR (drop t) := by
      suffices tpos : ∀ {A : Type}, ∀ u : T A, 1 ≤ htR u from tpos _
      intro A u;induction u <;> simp [htR] <;> omega
    change d + htR (drop t) ≤ k at lim
    refine ⟨by omega, ih lim ?_ ?_⟩
    · intro j;cases j with
      | none => exact Nat.zero_le _
      | some v => exact a v
    · intro j;cases j with
      | none => exact h
      | some v => exact b v

theorem boundedR (m : D A B) : CoversR (htR (drop m)) m :=
  initialR m (d:=0) (by omega) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)

theorem geometryR {u' : Nat} (s : Path m n) (demand : ∀ k, CoversR k n → u' ≤ k) :
    u' ≤ htR (drop m) :=
  demand _ (s.keepsR (belowRefl _) (boundedR m))

theorem coneR {u' : Nat} (s : Path m n) (demand : ∀ a, Path n a → ∀ k, CoversR k a → u' ≤ k)
    (t : Path m o) : u' ≤ htR (drop o) := by
  obtain ⟨z,l,r⟩ := s.grid t
  exact geometryR r (demand z l)

#print axioms Step.keepsR
#print axioms Path.keepsR
#print axioms boundedR
#print axioms geometryR
#print axioms coneR

theorem ready (m : D A B) (h : drop m = T.lam z) (u : D A B) :
    ∃ t, Hit m u t := by
  induction m with
  | var | app => cases h
  | lam => exact ⟨_,.fire ..⟩
  | tag b _ ih =>
    obtain ⟨_,a⟩ := ih h (tag b u)
    exact ⟨_,.relay b a⟩
  | box i l r _ ih =>
    obtain ⟨_,a⟩ := ih h (rn id some u)
    exact ⟨_,.cross i l r a⟩

theorem liftStep (m : D A B) {t : T A} (h : Par (drop m) t) :
    ∃ y, Step m y ∧ drop y = t := by
  induction m with
  | var i =>
    rw [drop] at h;cases h
    exact ⟨_,.atom _,rfl⟩
  | lam a ih =>
    rw [drop] at h
    cases h with
    | lam k =>
      obtain ⟨_,p,r⟩ := ih k
      exact ⟨_,.under p, by rw [drop,r]⟩
  | tag b _ ih =>
    obtain ⟨_,p,r⟩ := ih h
    exact ⟨_,.use b p,r⟩
  | box i l r _ ih =>
    obtain ⟨_,p,e⟩ := ih h
    exact ⟨_,.region i l r p,e⟩
  | app f a l r =>
    rw [drop] at h
    generalize e : drop f = x at h
    cases h with
    | app k j =>
      rw [← e] at k
      obtain ⟨_,a1,b1⟩ := l k
      obtain ⟨_,a2,b2⟩ := r j
      exact ⟨_,.pair a1 a2,by rw [drop,b1,b2]⟩
    | root body arg =>
      obtain ⟨_,a1,b1⟩ := l (e.symm ▸ Par.lam body)
      obtain ⟨_,a2,b2⟩ := r arg
      obtain ⟨_,start⟩ := ready f e a
      obtain ⟨_,fin,_⟩ := start.more a1 a2
      obtain ⟨_,head,v⟩ := fin.plain
      rw [b1] at head
      cases head
      exact ⟨_,.root start a1 a2 fin,by rw [v,b2]⟩

theorem liftPath (m : D A B) {t : T A} (h : Red (drop m) t) :
    ∃ y, Path m y ∧ drop y = t := by
  generalize e : drop m = x at h
  induction h generalizing m with
  | refl => exact ⟨_,.refl _,e⟩
  | step a _ ih =>
    rw [← e] at a
    obtain ⟨y,s,f⟩ := liftStep m a
    obtain ⟨_,l,r⟩ := ih y f
    exact ⟨_,.cons s l,r⟩

theorem allReducts {u' : Nat} (s : Path m n)
    (demand : ∀ a, Path n a → ∀ k, CoversR k a → u' ≤ k)
    {t : T A} (h : Red (drop m) t) : u' ≤ htR t := by
  obtain ⟨_,l,r⟩ := liftPath m h
  rw [← r];exact coneR s demand l

#print axioms liftStep
#print axioms allReducts

def ports {A B : Type} : D A B → List B
 | var _ | lam _ | app _ _ => []
 | tag i d => i :: ports d
 | box _ _ _ d => (ports d).filterMap id

def openCall (i : Nat) (f a : D A B) :=
   box i true (ports f) (app (tag none (rn id some f)) (rn id some a))

theorem fm (xs : List (Option B)) (g : B → E) :
    (xs.map (Option.map g)).filterMap id = (xs.filterMap id).map g := by
  induction xs with
  | nil => rfl
  | cons h t ih => cases h <;> simp [ih]

theorem portsRn (x : D A B) (f : A → C) (g : B → E) :
    ports (rn f g x) = (ports x).map g := by
  induction x generalizing C E <;> simp only [rn,ports,List.map_nil,List.map_cons, fm, *]

theorem portsPs (x : D A B) (e : drop x = T.lam z) (f : A → D C E) (g : B → E) :
    ports (ps f g x) = (ports x).map g := by
  induction x generalizing C E with
  | var | app => cases e
  | lam => rfl
  | tag _ _ ih => simp only [ps,ports,List.map_cons,ih e]
  | box _ _ _ _ ih => simp only [ps,ports,ih e,fm]

theorem fixed (s : Step m n) (e : drop m = T.lam z) : ports n = ports m := by
  induction s with
  | atom | pair | root => cases e
  | under => rfl
  | use _ _ ih => simp only [ports, ih e]
  | region _ _ _ _ ih => simp only [ports, ih e]

theorem openPlain (i : Nat) (x y : D A B) :
    drop (openCall i x y) = T.app (drop x) (drop y) := by
  simp only [openCall,drop,dropRn,trivialRen]

theorem openRn (i : Nat) (x y : D A B) (f : A → C) (g : B → E) :
    rn f g (openCall i x y) = openCall i (rn f g x) (rn f g y) := by
  simp only [openCall,rn,portsRn,rn_rn];rfl

theorem openPs (i : Nat) (x y : D A B) (e : drop x = T.lam z)
    (f : A → D C E) (g : B → E) :
    ps f g (openCall i x y) = openCall i (ps f g x) (ps f g y) := by
  simp only [openCall,ps,portsPs x e,ps_rn,rn_ps];rfl

theorem openSurvives (i : Nat) (s : Step m n) (e : drop m = T.lam z)
    (t : Step x y) : Step (openCall i m x) (openCall i n y) := by
  unfold openCall
  rw [fixed s e]
  exact .region _ _ _ (.pair (.use _ (s.renamed id some)) (t.renamed id some))

#print axioms openPs
#print axioms openSurvives

inductive Reaches : {A B : Type} → Nat → (B → Nat) → (B → Nat) → D A B → Prop
 | here {A B : Type} {p q : B → Nat} {n i : Nat} {r : List B} {d : D A (Option B)} :
    n ≤ best p r + 1 → Reaches n p q (box i true r d)
 | deeper {A B : Type} {p q : B → Nat} {n i : Nat} {r : List B}
      {l : Bool} {d : D A (Option B)} :
    Reaches n (extend p 0) (extend q (level p l r)) d → Reaches n p q (box i l r d)
 | through {A B : Type} {p q : B → Nat} {n : Nat} {i : B} {d : D A B} :
    Reaches n p q d → Reaches n p q (tag i d)
 | body {A B : Type} {p q : B → Nat} {n : Nat} {d : D (Option A) B} :
    Reaches n p q d → Reaches n p q (lam d)
 | left {A B : Type} {p q : B → Nat} {n : Nat} {f a : D A B} :
    Reaches n p q f → Reaches n p q (app f a)
 | right {A B : Type} {p q : B → Nat} {n : Nat} {f a : D A B} :
    Reaches n q q a → Reaches n p q (app f a)

theorem Reaches.lower {i : Nat} (s : Reaches i p q m) (b : OKR k p q m) : i ≤ k := by
  induction s with
  | here le => exact Nat.le_trans le b.1
  | deeper _ ih => exact ih b.2
  | through _ ih | body _ ih => exact ih b
  | left _ ih => exact ih b.1
  | right _ ih => exact ih b.2

theorem extract (m : D A B) (h : ¬ OKR k p q m) : Reaches (k+1) p q m := by
  induction m with
  | var => exact (h trivial).elim
  | lam _ ih => exact .body (ih h)
  | tag _ _ ih => exact .through (ih h)
  | app f _ l r =>
    by_cases g : OKR k p q f
    · exact .right (r (fun z => h ⟨g,z⟩))
    · exact .left (l g)
  | box i l r _ ih =>
    by_cases g : level p l r ≤ k
    · exact .deeper (ih (fun z => h ⟨g,z⟩))
    · cases l with
      | false => exact (g (Nat.zero_le _)).elim
      | true => exact .here (Nat.lt_of_not_ge g)

theorem backward {i : Nat} (s : Path m n)
    (visible : Reaches (i+1) (zeroR B) (zeroR B) n) :
    Reaches (i+1) (zeroR B) (zeroR B) m := by
  apply extract
  intro small
  have := visible.lower (s.keepsR (belowRefl _) small)
  omega

theorem permanent {i : Nat} (s : Path m n)
    (visible : ∀ a, Path n a → Reaches (i+1) (zeroR B) (zeroR B) a)
    {t : T A} (h : Red (drop m) t) :
    ∃ o, Path m o ∧ drop o=t ∧ Reaches (i+1) (zeroR B) (zeroR B) o ∧
      i+1 ≤ htR t := by
  obtain ⟨o,k,e⟩ := liftPath m h
  obtain ⟨a,l,r⟩ := s.grid k
  have found := backward r (visible a l)
  exact ⟨o,k,e,found,e ▸ found.lower (boundedR o)⟩

#print axioms backward
#print axioms permanent
end Link
namespace Lab
open FrontierResearch Link
inductive W : Type → Type 1 where
 | v {A : Type} : Bool → A → W A
 | l {A : Type} : Bool → W (Option A) → W A
 | a {A : Type} : Bool → W A → W A → W A
open W
variable {A B C E : Type}

def paint (b : Bool) : W A → W A
 | v c x => v (b || c) x
 | a c f x => a (b || c) f x
 | l c t => l (b || c) t
@[simp] theorem paint0 (x : W A) : paint false x = x := by cases x <;> rfl
@[simp] theorem paintPaint (x : W A) (c d : Bool) :
    paint c (paint d x) = paint (c || d) x := by
  cases x <;> simp [paint,Bool.or_assoc]

def wr {A B : Type} (r : A → B) : W A → W B
 | v b x => v b (r x)
 | l b t => l b (wr (Option.map r) t)
 | a b t u => a b (wr r t) (wr r u)
def lift (s : A → W B) : Option A → W (Option B)
 | none => v false none
 | some i => wr some (s i)
def ws {A B : Type} (s : A → W B) : W A → W B
 | v b i => paint b (s i)
 | l b t => l b (ws (lift s) t)
 | a b t u => a b (ws s t) (ws s u)
def fill (x : W A) : Option A → W A
 | none => x
 | some i => v false i

theorem wr_paint (x : W A) (b : Bool) (r : A → B) :
    wr r (paint b x) = paint b (wr r x) := by cases x <;> rfl
theorem ws_paint (x : W A) (b : Bool) (s : A → W B) :
    ws s (paint b x) = paint b (ws s x) := by
  cases x with
  | v c i => exact (paintPaint (s i) b c).symm
  | l | a => rfl
theorem wr_id (x : W A) : wr id x = x := by
  induction x <;> simp only [wr,oid,id_eq, *]

-- Observe only existence of live boxes with the chosen birth color at a position.
def view {A B : Type} (h : Nat → Bool) : D A B → W A
 | .var x => v false x
 | .lam t => l false (view h t)
 | .app u t => a false (view h u) (view h t)
 | .tag _ t => view h t
 | .box i b _ t => paint (b && h i) (view h t)

variable {h : Nat → Bool}
theorem seeRn (x : D A B) (r : A → C) (k : B → E) :
    view h (rn r k x) = wr r (view h x) := by
  induction x generalizing C E <;> simp only [view,rn,wr,wr_paint, *]
theorem seePs (x : D A B) (s : A → D C E) (k : B → E) :
    view h (ps s k x) = ws (view h ∘ s) (view h x) := by
  induction x generalizing C E with
  | var i => simp only [view,ps,ws,paint0,Function.comp_apply]
  | tag _ _ ih => exact ih _ _
  | app _ _ l r => simp only [view,ps,ws,l,r]
  | lam _ ih =>
    simp only [view,ps,ws,ih];congr 2;funext i
    cases i <;> simp [Function.comp,inc,view,lift,seeRn]
  | box _ _ _ _ ih =>
    simp only [view,ps,ws_paint,ih];congr 2;funext i
    simp [Function.comp,wk,seeRn,wr_id]

theorem seeHit {m n o : D A B} (b : Hit m n o) :
    ∃ c t, view h m = l c t ∧ view h o = ws (fill (view h n)) t := by
  induction b with
  | fire body x =>
    refine ⟨_,_,rfl,?_⟩
    rw [seePs];congr 1;funext i;cases i <;> rfl
  | relay _ _ ih => exact ih
  | cross _ _ _ _ ih =>
    obtain ⟨c,t,g,k⟩ := ih
    refine ⟨_,t,by rw [view,g];rfl,?_⟩
    simp only [view,Bool.false_and,paint0,k,seeRn,wr_id]

inductive Move : {A : Type} → W A → W A → Prop
 | left {A : Type} {m n : W A} (c : Bool) (x : W A) :
     Move m n → Move (a c m x) (a c n x)
 | right {A : Type} {m n : W A} (c : Bool) (x : W A) :
     Move m n → Move (a c x m) (a c x n)
 | under {A : Type} {m n : W (Option A)} (c : Bool) :
     Move m n → Move (l c m) (l c n)
 | beta {A : Type} (b c : Bool) (t : W (Option A)) (u : W A) :
     Move (a b (l c t) u) (paint b (ws (fill u) t))

variable {x y z : W A}
theorem unPaint (b : Bool) (x : W A) (d : Move (paint b x) y) :
    ∃ t, Move x t ∧ paint b t = y := by
  cases x with
  | v => rw [paint] at d;cases d
  | l c t =>
    rw [paint] at d
    cases d with
    | under _ k => exact ⟨_,.under c k,rfl⟩
  | a c f x =>
    rw [paint] at d
    cases d with
    | left _ _ k => exact ⟨_,.left c x k,rfl⟩
    | right _ _ k => exact ⟨_,.right c f k,rfl⟩
    | beta => exact ⟨_,.beta c _ _ _,paintPaint ..⟩
def bare {A : Type} : W A → T A
 | v _ x => .var x
 | a _ f x => .app (bare f) (bare x)
 | l _ t => .lam (bare t)

theorem barePaint (b : Bool) (x : W A) : bare (paint b x) = bare x := by cases x <;> rfl
theorem seeBare (h : Nat → Bool) (u : D A B) : bare (view h u) = drop u := by
   induction u <;> simp only [bare,view,drop,barePaint, *]

theorem realize (m : D A B) (s : Move (view h m) y) :
    ∃ o, Step m o ∧ view h o = y := by
  induction m with
  | var => rw [view] at s;cases s
  | tag b _ ih =>
    obtain ⟨_,u,f⟩ := ih s
    exact ⟨_,.use b u,f⟩
  | box i b r d ih =>
    obtain ⟨_,p,e⟩ := unPaint (b && h i) (view h d) s
    obtain ⟨_,u,f⟩ := ih p
    exact ⟨_,.region i b r u,by rw [view,f,e]⟩
  | lam d ih =>
    rw [view] at s
    cases s with
    | under _ k =>
      obtain ⟨_,u,f⟩ := ih k
      exact ⟨_,.under u,by rw [view,f]⟩
  | app f t l r =>
    rw [view] at s
    generalize z : view h f = g at s
    cases s with
    | left _ _ k =>
      rw [← z] at k
      obtain ⟨_,u,e⟩ := l k
      exact ⟨_,.pair u (.refl _),by rw [view,e]⟩
    | right _ _ k =>
      obtain ⟨_,u,e⟩ := r k
      exact ⟨_,.pair (.refl _) u,by rw [view,z,e]⟩
    | beta _ c body =>
      have fh : drop f = T.lam (bare body) := by rw [← seeBare h,z];rfl
      obtain ⟨_,b⟩ := ready f fh t
      obtain ⟨d,w,p,e⟩ := seeHit (h:=h) b
      rw [z] at p
      cases p
      exact ⟨_,.root b (.refl _) (.refl _) b, by rw [e,paint0]⟩

inductive Walk : W A → W A → Prop
 | refl (x : W A) : Walk x x
 | more {x y z : W A} : Move x y → Walk y z → Walk x z

theorem Walk.real (b : Walk x y) (m : D A B) (e : view h m = x) :
    ∃ o, Path m o ∧ view h o = y := by
  induction b generalizing m with
  | refl => exact ⟨_,.refl _,e⟩
  | more d _ ih =>
    rw [← e] at d
    obtain ⟨_,k,f⟩ := realize m d
    obtain ⟨_,t,w⟩ := ih _ f
    exact ⟨_,.cons k t,w⟩

theorem supplied {m n : D A B} (b : Path m n) (f : A → D C E) (g : B → E) :
    Path (ps f g m) (ps f g n) := by
  induction b with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (s.supplied g (fun i => .refl (f i))) ih

theorem selector (m : D A B) {i : A} (red : Red (drop m) (.var i))
    (h : Nat → Bool) (s : A → D C E) (g : B → E) :
    ∃ o b, Path (ps s g m) o ∧ view h o = paint b (view h (s i)) := by
  obtain ⟨t,p,e⟩ := liftPath m red
  have b := seeBare h t
  rw [e] at b
  obtain ⟨r,z⟩ : ∃ r, view h t = v r i := by
    cases z : view h t with
    | v r j => rw [z] at b;cases b;exact ⟨r,rfl⟩
    | l | a => rw [z] at b;cases b
  exact ⟨_,r,supplied p s g,by rw [seePs,z];rfl⟩
#print axioms Walk.real
#print axioms selector
theorem war (u : W A) (f : A → B) (g : B → C) :
    wr g (wr f u) = wr (g ∘ f) u := by
  induction u generalizing B C with
  | v => rfl
  | a _ _ _ l r => simp only [wr,l,r]
  | l _ _ ih =>
    simp only [wr,ih]
    congr 2;funext i;cases i <;> rfl
theorem was (u : W A) (f : A → B) (g : B → W C) :
    ws g (wr f u) = ws (g ∘ f) u := by
  induction u generalizing B C with
  | v => rfl
  | a _ _ _ l j => simp only [ws,wr,l,j]
  | l _ _ ih =>
    simp only [ws,wr,ih]
    congr 2;funext i;cases i <;> rfl
theorem sid (u : W A) : ws (v false) u = u := by
  induction u with
  | v b i => cases b <;> rfl
  | a _ _ _ l r => simp only [ws,l,r]
  | @l X _ _ ih =>
    have e : lift (v (A:=X) false) = v false := by funext i;cases i <;> rfl
    simp only [ws,e,ih]
theorem cancel (x y : W A) : ws (fill x) (wr some y) = y := by
  rw [was]; exact sid y

theorem Walk.thenW (b : Walk x y) (d : Walk y z) : Walk x z := by
  induction b with
  | refl => exact d
  | more s _ ih => exact .more s (ih d)
theorem Walk.L (b : Walk x y) (c : Bool) (t : W A) :
    Walk (a c x t) (a c y t) := by
  induction b with
  | refl => exact .refl _
  | more s _ ih => exact .more (.left c t s) ih
theorem Walk.R (b : Walk x y) (c : Bool) (t : W A) :
    Walk (a c t x) (a c t y) := by
  induction b with
  | refl => exact .refl _
  | more s _ ih => exact .more (.right c t s) ih
theorem Move.one (m : Move x y) : Walk x y := .more m (.refl _)
theorem beta (b c : Bool) (t : W (Option A)) (u : W A) :
    Walk (a b (l c t) u) (paint b (ws (fill u) t)) := (Move.beta ..).one

def bx (f g : Bool) (u : W A) := l f (l g (wr some (wr some u)))
theorem bx1 (u x : W A) (f g b : Bool) :
    Walk (a b (bx f g u) x) (l (b || g) (wr some u)) := by
  unfold bx
  apply (beta ..).thenW
  rw [ws,paint,was,was]
  have e : (lift (fill x) ∘ some) ∘ some = (v (A:=Option A) false ∘ some) := rfl
  rw [e,← was, sid]
  exact .refl _
theorem bx2 (u x y : W A) (f g b c : Bool) :
    Walk (a c (a b (bx f g u) x) y) (paint c u) := by
  apply ((bx1 u x f g b).L c y).thenW
  apply (beta ..).thenW
  rw [cancel]
  exact .refl _

-- Fully arbitrary labels on both selectors, dummy projections, two box
-- binders and predecessor. Applications from the caller start uncolored.
def mainCell (u : W (Option (Option A))) (i j : Bool) (x y : W A) :=
   a false (a false (l i (l j u)) (bx false false x)) (bx false false y)
def bodyOut (u : W (Option (Option A))) (x y : W A) :=
   ws (fill (bx false false y)) (ws (lift (fill (bx false false x))) u)
theorem take2 (u : W (Option (Option A))) (i j : Bool) (x y : W A) :
    Walk (mainCell u i j x y) (bodyOut u x y) := by
  unfold mainCell bodyOut
  apply ((beta ..).L _ _).thenW
  rw [paint0,ws]
  exact (by simpa only [paint0] using beta false j (ws (lift (fill (bx false false x))) u) (bx false false y))

def zBody (e f g : Bool) (p q : W (Option (Option A))) :=
    a e (a f (v g (some none)) p) q
def sBody (b e f g d k : Bool) (p q : W (Option (Option A))) (t : W A) :=
    a b (a e (a f (v g none) p) q) (bx d k (wr some (wr some t)))

theorem paintBx (u : W A) (b : Bool) : paint b (bx false false u) = bx b false u := by
  cases b <;> rfl
theorem wrws (u : W A) (f : A → W B) (r : B → C) :
    wr r (ws f u) = ws (wr r ∘ f) u := by
  induction u generalizing B C with
  | v => exact wr_paint ..
  | a _ _ _ l j => simp only [ws,wr,l,j]
  | l _ _ ih =>
    simp only [ws,wr,ih]
    congr 2;funext i
    cases i with
    | none => rfl
    | some => simp only [lift,Function.comp_apply,war];rfl
theorem commute (u : W A) (s : A → W B) :
    ws (lift s) (wr some u) = wr some (ws s u) := by
  rw [was,wrws];rfl
theorem subBx (u : W A) (d k : Bool) (s : A → W B) :
    ws s (bx d k u) = bx d k (ws s u) := by
  unfold bx
  rw [ws,ws,commute,commute]

theorem zeroCell (i j e f g : Bool) (p q : W (Option (Option A))) (x y : W A) :
    Walk (mainCell (zBody e f g p q) i j x y) (paint e x) := by
  apply (take2 ..).thenW
  unfold bodyOut zBody
  simp only [ws,lift,fill,ws_paint]
  rw [cancel,paintBx]
  exact bx2 x _ _ g false f e
theorem succCell (i j b e f g d k : Bool) (p q : W (Option (Option A))) (t x y : W A) :
    Walk (mainCell (sBody b e f g d k p q t) i j x y) (a b (paint e y) (bx d k t)) := by
  apply (take2 ..).thenW
  unfold bodyOut sBody
  simp only [ws,lift,fill,ws_paint,paintBx,subBx,commute,cancel]
  exact (bx2 y _ _ g false f e).L _ _

theorem Move.tint (s : Move x y) (b : Bool) : Move (paint b x) (paint b y) := by
  cases s with
  | left _ _ q => exact .left _ _ q
  | right _ _ q => exact .right _ _ q
  | under _ q => exact .under _ q
  | beta => rw [paint,paintPaint];exact .beta ..
theorem Walk.tint (s : Walk x y) (b : Bool) : Walk (paint b x) (paint b y) := by
  induction s with
  | refl => exact .refl _
  | more m _ ih => exact .more (m.tint _) ih

-- Any mark surrounding an entire first-order result vanishes at its read.
theorem read (b c : Bool) (x u : W A) (body : W (Option A)) (s : Walk x (l c body)) :
    Walk (a false (paint b x) u) (ws (fill u) body) := by
  apply ((s.tint b).L false u).thenW
  rw [paint]
  simpa only [paint0] using beta false (b || c) body u

#print axioms zeroCell
#print axioms succCell
#print axioms read

-- No marked subterm is lost on pulling back a lift of the predecessor.
theorem unlift (m : T A) (f : A → B) (t : W B) (e : bare t = ren f m) :
    ∃ n, wr f n = t ∧ bare n = m := by
  induction m generalizing B with
  | var i =>
    cases t with
    | l | a => cases e
    | v c j => cases e;exact ⟨v c i,rfl,rfl⟩
  | app _ _ l r =>
    cases t with
    | l | v => cases e
    | a c u v =>
      rw [bare,ren] at e
      obtain ⟨h,g⟩ := T.app.inj e
      obtain ⟨p,hp,xp⟩ := l f u h
      obtain ⟨q,hq,xq⟩ := r f v g
      exact ⟨a c p q,by rw [wr,hp,hq],by rw [bare,xp,xq]⟩
  | lam _ ih =>
    cases t with
    | v | a => cases e
    | l c u =>
      rw [bare,ren] at e
      obtain ⟨p,hp,xp⟩ := ih _ u (T.lam.inj e)
      exact ⟨l c p,by rw [wr,hp],by rw [bare,xp]⟩

def Blank {A : Type} : W A → Prop
 | v b _ => b = false
 | l b t => b = false ∧ Blank t
 | a b t u => b = false ∧ Blank t ∧ Blank u

def allMark (_ : Nat) := true
theorem noPaint (b : Bool) (x : W A) :
    Blank (paint b x) ↔ b = false ∧ Blank x := by
  cases b <;> cases x <;> simp [paint,Blank]
theorem blankZero (m : D A B) (p q : B → Nat) :
    Blank (view allMark m) ↔ OKR 0 p q m := by
  induction m with
  | var => exact iff_of_true rfl trivial
  | tag _ _ ih => exact ih _ _
  | lam _ ih => simp only [view,Blank,OKR,← ih,true_and]
  | app _ _ l r => simp only [view,Blank,OKR,← l,← r,true_and]
  | box i b ref d ih =>
    cases b <;> simp [view,allMark,noPaint,OKR,level,← ih]

def Clears (m : D A B) := ∃ n, Path m n ∧ Blank (view allMark n)
variable {m n o : D A B}
theorem clearFuture (s : Path m n) (k : Blank (view allMark m)) :
    Blank (view allMark n) :=
   (blankZero n (zeroR B) (zeroR B)).mpr
     (s.keepsR (belowRefl _) ((blankZero m _ _).mp k))
theorem Clears.after (k : Clears m) (s : Path m n) : Clears n := by
   obtain ⟨_,u,f⟩ := k
   obtain ⟨_,l,r⟩ := u.grid s
   exact ⟨_,r,clearFuture l f⟩
theorem excludes (k : Clears m) (s : Path m n)
    (permanent : ∀ t, Path n t → Reaches 1 (zeroR B) (zeroR B) t) : False := by
   obtain ⟨t,r,b⟩ := k.after s
   have e := (permanent t r).lower ((blankZero t _ _).mp b)
   omega
theorem PathClears (v : Walk (view allMark m) x) (q : Blank x) : Clears m := by
  obtain ⟨_,p,e⟩ := v.real m rfl
  exact ⟨_,p,by rw [e];exact q⟩

#print axioms unlift
#print axioms Clears.after
#print axioms excludes
#print axioms PathClears

-- Deep d k x says every node at absolute right depth >= k is marked.
def Deep {A : Type} (d k : Nat) : W A → Prop
 | v b _ => (k ≤ d → b = true)
 | l b t => (k ≤ d → b = true) ∧ Deep d k t
 | a b f x => (k ≤ d → b = true) ∧ Deep d k f ∧ Deep (d+1) k x

variable {d k r j : Nat}

theorem looser (w : Deep d k x) (h : k ≤ j) : Deep d j x := by
   induction x generalizing d with
   | v => exact fun g => w (Nat.le_trans h g)
   | l _ _ ih => exact ⟨fun g => w.1 (Nat.le_trans h g),ih w.2⟩
   | a _ _ _ l r => exact ⟨fun g => w.1 (Nat.le_trans h g),l w.2.1,r w.2.2⟩

theorem depthShift (w : Deep d k x) {u v : Nat} (h : k+u ≤ v+d) :
    Deep u v x := by
   induction x generalizing d u with
   | v => intro z;apply w;omega
   | l _ _ ih => exact ⟨fun g => w.1 (by omega),ih w.2 h⟩
   | a _ _ _ l r => exact ⟨fun g => w.1 (by omega),l w.2.1 h,r w.2.2 (by omega)⟩
theorem deepRn (w : Deep d k x) (f : A → B) : Deep d k (wr f x) := by
   induction x generalizing B d with
   | v => exact w
   | l _ _ ih => exact ⟨w.1,ih w.2 _⟩
   | a _ _ _ l r => exact ⟨w.1,l w.2.1 _,r w.2.2 _⟩
theorem paintMore (w : Deep d k x) (b : Bool) : Deep d k (paint b x) := by
   cases x with
   | v c i => intro g;rw [w g];cases b <;> rfl
   | l c t => exact ⟨fun g => by rw [w.1 g];cases b <;> rfl,w.2⟩
   | a c f u => exact ⟨fun g => by rw [w.1 g];cases b <;> rfl,w.2⟩

-- Conditional at the specific site of each bound occurrence. No bound on
-- occurrences of other variables is needed.
def Fits {A B : Type} (s : A → W B) (d k : Nat) : W A → Prop
 | v c i => Deep d k (paint c (s i))
 | l _ f => Fits (lift s) d k f
 | a _ f t => Fits s d k f ∧ Fits s (d+1) k t
theorem deepPs (w : Deep d k x) (s : A → W B) (g : Fits s d k x) :
    Deep d k (ws s x) := by
  induction x generalizing B d with
  | v => exact g
  | l _ _ ih => exact ⟨w.1,ih w.2 _ g⟩
  | a _ _ _ l r => exact ⟨w.1,l w.2.1 _ g.1,r w.2.2 _ g.2⟩

-- Only occurrences selected by p must obey the depth cap e.
def Within {A : Type} (p : A → Prop) (d e : Nat) : W A → Prop
 | v _ i => p i → d ≤ e
 | l _ f => Within (fun j => ∃ a, j = some a ∧ p a) d e f
 | a _ f t => Within p d e f ∧ Within p (d+1) e t

theorem fitBound {p : A → Prop} {e : Nat} (w : Deep d k x)
    (s : A → W B) (h : Within p d e x)
    (used : ∀ i, p i → Deep e k (s i))
    (other : ∀ i, ¬p i → ∃ j, s i = v false j) : Fits s d k x := by
  induction x generalizing B d with
  | v c i =>
    by_cases g : p i
    · exact paintMore (depthShift (used i g) (by have := h g;omega)) _
    · obtain ⟨b,t⟩ := other i g
      rw [Fits,t,paint];intro r
      rw [w r];rfl
  | l _ _ ih =>
    refine ih w.2 _ h ?_ ?_
    · intro i hx;obtain ⟨a,rfl,ha⟩ := hx
      exact deepRn (used a ha) some
    · intro i ht
      cases i with
      | none => exact ⟨_,rfl⟩
      | some a =>
        obtain ⟨z,r⟩ := other a (fun hh => ht ⟨a,rfl,hh⟩)
        rw [lift,r];exact ⟨_,rfl⟩
  | a _ _ _ l r => exact ⟨l w.2.1 _ h.1 used other,r w.2.2 _ h.2 used other⟩

theorem supplyCost (t : W (Option A)) (u : W A) (b c : Bool)
    (w : Deep d k (a b (l c t) u)) (e : Nat)
    (h : Within (fun i => i = none) d (d+e) t) :
    Deep d (k+(e-1)) (paint b (ws (fill u) t)) := by
  have n := looser w.2.1.2 (Nat.le_add_right k (e-1))
  apply paintMore
  apply deepPs n
  apply fitBound n _ h
  · intro i eq;subst i
    exact depthShift w.2.2 (by omega)
  · intro i g;cases i with
    | none => exact (g rfl).elim
    | some j => exact ⟨_,rfl⟩

theorem noCost (t : W (Option A)) (u : W A) (b : Bool)
    (w : Deep d k t) (all : ∀ f, Deep f 0 u) :
    Deep d k (paint b (ws (fill u) t)) := by
  apply paintMore
  apply deepPs w
  suffices z : ∀ (x : W (Option A)), ∃ e, Within (fun i => i=none) d e x by
    obtain ⟨e,g⟩ := z t
    apply fitBound w _ g
    · intro i a;subst i
      exact looser (all e) (Nat.zero_le _)
    · intro i a;cases i with
      | none => exact (a rfl).elim
      | some => exact ⟨_,rfl⟩
  intro t
  exact ⟨d + htR (bare t),by
    suffices v : ∀ {A : Type} (x : W A) (p : A → Prop) (d e : Nat), d + htR (bare x) ≤ e → Within p d e x from
      v t _ _ _ (by omega)
    intro A x
    induction x with
    | v => intro p d e i;intro _;omega
    | l _ _ ih => intro p d e i;exact ih _ _ _ i
    | a _ _ _ l r =>
      intro p d e i;rw [bare,htR] at i
      exact ⟨l _ _ _ (by omega),r _ _ _ (by omega)⟩⟩

#print axioms supplyCost
#print axioms noCost
end Lab

```
