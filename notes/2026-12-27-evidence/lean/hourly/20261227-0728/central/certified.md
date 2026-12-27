# certified.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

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
namespace Link
open D
variable {A B : Type} {k : Nat} {p q : B → Nat} {m n o : D A B}

-- Numerical maximum over all live boxes with the same right-edge rule.
def score {A B : Type} (p q : B → Nat) : D A B → Nat
 | var _ => 0
 | lam t | tag _ t => score p q t
 | app f a => max (score p q f) (score q q a)
 | box _ l r t =>
   max (level p l r) (score (extend p 0) (extend q (level p l r)) t)

theorem scoreOK (x : D A B) : score p q x ≤ k ↔ OKR k p q x := by
  induction x <;> simp only [score,OKR,Nat.max_le,Nat.zero_le, *]

theorem Path.scoreBound (s : Path m n) (d : Below p q) :
    score p q n ≤ score p q m :=
  (scoreOK n).mpr (s.keepsR d ((scoreOK m).mp (Nat.le_refl _)))

theorem reachesScore : Reaches (k+1) p q m ↔ k+1 ≤ score p q m := by
  constructor
  · intro s
    exact s.lower ((scoreOK m).mp (Nat.le_refl _))
  · intro a
    apply extract
    intro b
    have := (scoreOK m).mpr b
    omega
#print axioms Path.scoreBound
#print axioms reachesScore
end Link
namespace Aperture
open FrontierResearch T
variable {A B : Type}

def free (p : A → Prop) : Option A → Prop
 | none => False
 | some a => p a

def Only {A : Type} (p : A → Prop) : T A → Prop
 | var x => p x
 | app f n => Only p f ∧ Only p n
 | lam m => Only (fun x => ∀ a, x = some a → p a) m

variable {p : A → Prop} {q : B → Prop} {m n o : T A}

theorem onlyRn (m : T A) (s : Only p m) (g : A → B) (w : ∀ a, p a → q (g a)) :
    Only q (ren g m) := by
  induction m generalizing B with
  | var i => exact w i s
  | app _ _ l r => exact ⟨l s.1 _ w,r s.2 _ w⟩
  | lam _ ih =>
    apply ih s
    intro x h b e
    cases x with
    | none => cases e
    | some a => cases e;exact w a (h a rfl)
theorem onlyPs (m : T A) (s : Only p m) (g : A → T B) (w : ∀ a, p a → Only q (g a)) :
    Only q (sub g m) := by
  induction m generalizing B with
  | var i => exact w i s
  | app _ _ l r => exact ⟨l s.1 _ w,r s.2 _ w⟩
  | lam _ ih =>
    apply ih s
    intro x h
    cases x with
    | none => intro a e;cases e
    | some i =>
      apply onlyRn _ (w i (h i rfl)) some
      intro i s b e;cases e;exact s

theorem onlyMove (s : Par m n) (w : Only p m) : Only p n := by
  induction s with
  | var => exact w
  | app _ _ l r => exact ⟨l w.1,r w.2⟩
  | lam _ ih => exact ih w
  | root _ _ l r =>
    apply onlyPs _ (l w.1) (plug _)
    intro x a
    cases x with
    | none => exact r w.2
    | some j => exact a j rfl

def Clear (p : A → Prop) : T A → Prop
 | var a => ¬ p a
 | _ => True

def Quiet {A : Type} (p : A → Prop) : T A → Prop
 | var _ => True
 | lam b => Quiet (free p) b
 | app f x => Clear p f ∧ Quiet p f ∧ Quiet p x

-- Each open variable can be replaced independently. Insertions cannot refer
-- to locally bound variables, even after a copy goes underneath a binder.
inductive Mesh : {A : Type} → (A → Prop) → T A → T A → Prop
 | kept {A : Type} {p : A → Prop} {i : A} : ¬ p i → Mesh p (var i) (var i)
 | hole {A : Type} {p : A → Prop} {i : A} {t : T A} : p i → Only p t → Mesh p (var i) t
 | pair {A : Type} {p : A → Prop} {f x f' x' : T A} :
    Mesh p f f' → Mesh p x x' → Mesh p (app f x) (app f' x')
 | under {A : Type} {p : A → Prop} {m n : T (Option A)} :
    Mesh (free p) m n → Mesh p (lam m) (lam n)

theorem Mesh.rn (s : Mesh p m n) (g : A → B) (w : ∀ a, p a ↔ q (g a)) :
    Mesh q (ren g m) (ren g n) := by
  induction s generalizing B with
  | kept a => exact .kept (fun z => a ((w _).mpr z))
  | hole a b => exact .hole ((w _).mp a) (onlyRn _ b g (fun i => (w i).mp))
  | pair _ _ l r => exact .pair (l _ w) (r _ w)
  | under _ ih =>
    refine .under (ih _ ?_)
    intro i;cases i with
    | none => rfl
    | some j => exact w j

theorem Mesh.ps (s : Mesh p m n) (f g : A → T B)
    (w : ∀ a, ¬p a → Mesh q (f a) (g a))
    (v : ∀ a, p a → (∃ i, f a = var i ∧ q i) ∧ Only q (g a)) :
    Mesh q (sub f m) (sub g n) := by
  induction s generalizing B with
  | kept a => exact w _ a
  | hole a b =>
    obtain ⟨i,e,h⟩ := (v _ a).1
    rw [sub,e]
    exact .hole h (onlyPs _ b _ (fun j u => (v j u).2))
  | pair _ _ l r => exact .pair (l _ _ w v) (r _ _ w v)
  | under _ ih =>
    refine .under (ih _ _ ?_ ?_)
    · intro i h;cases i with
      | none => exact .kept h
      | some a => exact (w a h).rn some (fun _ => Iff.rfl)
    · intro i h;cases i with
      | none => cases h
      | some a =>
        obtain ⟨⟨j,e,b⟩,s⟩ := v a h
        refine ⟨⟨some j,?_,b⟩,onlyRn _ s some (fun _ z => z)⟩
        rw [up,e];rfl

theorem Mesh.beta {u v : T (Option A)} (l : Mesh (free p) u v) (r : Mesh p m n) :
    Mesh p (sub (plug m) u) (sub (plug n) v) := by
  apply l.ps
  · intro i h;cases i with
    | none => exact r
    | some j => exact .kept h
  · intro i h;cases i with
    | none => cases h
    | some j => exact ⟨⟨j,rfl,h⟩,h⟩

theorem Mesh.left {v : T (Option A)} (s : Mesh p m (lam v)) (c : Clear p m) :
    ∃ b, m = lam b ∧ Mesh (free p) b v := by
  cases s with
  | hole h => exact (c h).elim
  | under a => exact ⟨_,rfl,a⟩

theorem Mesh.project (s : Mesh p m n) (w : Quiet p m) (k : Par n o) :
    ∃ z, Par m z ∧ Mesh p z o := by
  induction s with
  | kept h => cases k;exact ⟨_,.var _,.kept h⟩
  | hole h b => exact ⟨_,.var _,.hole h (onlyMove k b)⟩
  | under _ ih =>
    cases k with
    | lam a =>
      obtain ⟨_,e,g⟩ := ih w a
      exact ⟨_,.lam e,.under g⟩
  | pair f a l r =>
    cases k with
    | app k j =>
      obtain ⟨_,b,d⟩ := l w.2.1 k
      obtain ⟨_,e,g⟩ := r w.2.2 j
      exact ⟨_,.app b e,.pair d g⟩
    | root k j =>
      obtain ⟨_,e,g⟩ := r w.2.2 j
      obtain ⟨b,h,_⟩ := f.left w.1
      subst_vars
      obtain ⟨_,v,u⟩ := l w.2.1 (.lam k)
      cases v with
      | lam v =>
        cases u with
        | under a => exact ⟨_,.root v e,a.beta g⟩

theorem Mesh.follow (s : Mesh p m n) (w : ∀ z, Red m z → Quiet p z) (k : Red n o) :
    ∃ z, Red m z ∧ Mesh p z o := by
  induction k generalizing m with
  | refl => exact ⟨_,.refl,s⟩
  | step a _ ih =>
    obtain ⟨_,d,g⟩ := s.project (w _ .refl) a
    obtain ⟨_,h,b⟩ := ih g (fun z t => w z (.step d t))
    exact ⟨_,.step d h,b⟩

#print axioms Mesh.project
#print axioms Mesh.follow

-- A position in the open skeleton includes each hole's own root but
-- never a proper descendant in an independently supplied term.
def Site {A : Type} : T A → List Bool → Prop
 | _, [] => True
 | var _, _::_ => False
 | app f _, false::l => Site f l
 | app _ a, true::l => Site a l
 | lam b, false::l => Site b l
 | lam _, true::_ => False

-- No strict ancestor application along the specified path calls an
-- outside variable on an operand containing the specified position.
def Avoid {A : Type} (p : A → Prop) : T A → List Bool → Prop
 | _, [] => True
 | var _, _::_ => False
 | app f _, false::l => Avoid p f l
 | app f a, true::l => Clear p f ∧ Avoid p a l
 | lam b, false::l => Avoid (free p) b l
 | lam _, true::_ => False

theorem Mesh.clear (s : Mesh p m n) (w : Clear p m) : Clear p n := by
  cases s with
  | kept a => exact a
  | hole a => exact (w a).elim
  | pair | under => trivial

theorem Mesh.avoid (s : Mesh p m n) (w : Quiet p m) (l : List Bool) (z : Site m l) :
    Avoid p n l := by
  induction s generalizing l with
  | kept | hole => cases l with
    | nil => simp [Avoid]
    | cons => exact False.elim z
  | pair f a i j =>
    cases l with
    | nil => trivial
    | cons b l => cases b with
      | false => exact i w.2.1 l z
      | true => exact ⟨f.clear w.1,j w.2.2 l z⟩
  | under _ ih =>
    cases l with
    | nil => trivial
    | cons b l => cases b with
      | false => exact ih w l z
      | true => exact False.elim z

theorem Mesh.barrier (s : Mesh p m n) (w : ∀ z, Red m z → Quiet p z) (k : Red n o) :
    ∃ z, Red m z ∧ Mesh p z o ∧ ∀ l, Site z l → Avoid p o l := by
  obtain ⟨z,h,t⟩ := s.follow w k
  exact ⟨z,h,t,t.avoid (w z h)⟩

#print axioms Mesh.barrier
end Aperture

```
