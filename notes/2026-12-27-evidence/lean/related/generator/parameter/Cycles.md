# Cycles.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Recurrence
import FrontierResearch.WeakHead

/-! Private check for §14. Does a common open unsolvable force the same
    weak head period after two independently chosen substitutions, supplies,
    classes and reduction histories? The abstract theorem takes block laws
    as hypotheses. The second namespace checks them for the concrete drivers.
    No algorithm for finding a head form is used. -/
namespace FrontierResearch.Cycles
open T BohmView
open WeakHead (Path)
variable {A B : Type} {m n o p q : T A} {a d j k l : Nat} {x : A}

inductive Hnf : {A : Type} → T A → Prop where
  | head {A : Type} {y : A} {t : T A} : Head y t → Hnf t
  | lam {A : Type} {t : T (Option A)} : Hnf t → Hnf (lam t)

def Uns (m : T A) := ∀ {p}, Red m p → ¬ Hnf p

theorem Uns.fwd (s : Uns m) (r : Red m n) : Uns n := fun h u => s (r.trans h) u

theorem unhead (m : T A) {r : A → B} {y : B} (h : Head y (ren r m)) :
    ∃ x, Head x m := by
  induction m with
  | var => exact ⟨_, .var⟩
  | app _ _ ih _ =>
    cases h with
    | app b =>
      obtain ⟨_,u⟩ := ih b
      exact ⟨_,.app u⟩
  | lam => cases h

theorem unh (m : T A) {r : A → B} (h : Hnf (ren r m)) : Hnf m := by
  induction m generalizing B with
  | var => exact .head .var
  | app a _ _ _ =>
    cases h with
    | head c =>
      cases c with
      | app c =>
        obtain ⟨_,u⟩ := unhead a c
        exact .head (.app u)
  | lam _ ih =>
    cases h with
    | head c => cases c
    | lam b => exact .lam (ih b)

theorem Uns.rename (s : Uns m) (r : A → B) : Uns (ren r m) := by
  intro t h u
  obtain ⟨_,w,rfl⟩ := Recurrence.unrename m h
  exact s w (unh _ u)

def fresh (m : T A) := app (ren some m) (var none)

theorem freshRed {p : T (Option A)} (r : Red (fresh m) p) :
    (∃ n, Red m n ∧ p = fresh n) ∨ ∃ b, Red m (lam b) ∧ Red b p := by
  generalize e : fresh m = y at r
  induction r generalizing m with
  | refl => exact .inl ⟨_,.refl,e.symm⟩
  | step a h ih =>
    rw [← e] at a
    unfold fresh at a
    generalize u : ren some m = c at a
    cases a with
    | app v w =>
      cases w
      rw [← u] at v
      obtain ⟨n,d,rfl⟩ := Recurrence.unrenameStep m v
      rcases ih (m := n) rfl with ⟨_,b,f⟩ | ⟨_,b,f⟩
      · exact .inl ⟨_,.step d b,f⟩
      · exact .inr ⟨_,.step d b,f⟩
    | root v w =>
      cases w
      cases m with
      | var | app => contradiction
      | lam b =>
        rw [ren] at u
        cases u
        obtain ⟨c,d,rfl⟩ := Recurrence.unrenameStep _ v
        have eq : sub (plug (var none)) (ren (Option.map some) c) = c := by
          rw [subRen]
          have aux : (fun i : Option A => plug (var none) (Option.map some i)) = T.var := by
            funext i
            cases i <;> rfl
          rw [aux,subId]
        rw [eq] at h
        exact .inr ⟨_,.step (.lam d) .refl,h⟩

theorem Uns.fresh (s : Uns m) : Uns (Cycles.fresh m) := by
  intro p h g
  rcases freshRed h with ⟨n,d,rfl⟩ | ⟨_,d,u⟩
  · cases g with
    | head c =>
      cases c with
      | app c =>
        obtain ⟨_,u⟩ := unhead n c
        exact s d (.head u)
  · exact s (.trans d (.lam u)) (.lam g)

inductive Step : Nat → T A → T A → Prop where
  | root {d : Nat} {b : T (Option A)} {t : T A} :
      d = 0 → Step d (app (lam b) t) (sub (plug t) b)
  | left {l r t : T A} {d c : Nat} :
      d = c+1 → Step c l r → Step d (app l t) (app r t)

theorem Step.erase (h : Step d m n) : WeakHead.Head m n := by
  induction h with
  | root => exact .root
  | left _ _ ih => exact .left ih

theorem Step.det (h : Step d m n) (g : Step a m p) : d = a ∧ n = p := by
  induction h generalizing a p with
  | root b =>
    cases g with
    | root e => exact ⟨b.trans e.symm,rfl⟩
    | left _ u => cases u
  | left b h ih =>
    cases g with
    | root => cases h
    | left e u =>
      obtain ⟨rfl,rfl⟩ := ih u
      exact ⟨b.trans e.symm,rfl⟩

theorem depth (h : WeakHead.Head m n) : ∃ d, Step d m n := by
  induction h with
  | root => exact ⟨_,.root rfl⟩
  | left _ ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.left rfl w⟩


/-- Project any parallel step along a weak head path. -/
theorem square (h : WeakHead.Head m n) (r : Par m p) :
    ∃ t, (p = t ∨ WeakHead.Head p t) ∧ Par n t := by
  induction h generalizing p with
  | root =>
    cases r with
    | app a b =>
      cases a with
      | lam a => exact ⟨_,.inr .root,.contract a b⟩
    | root a b => exact ⟨_,.inl rfl,.contract a b⟩
  | left h ih =>
    cases r with
    | app l r =>
      obtain ⟨_,d,g⟩ := ih l
      rcases d with rfl | d
      · exact ⟨_,.inl rfl,.app g r⟩
      · exact ⟨_,.inr (.left d),.app g r⟩
    | root => cases h

theorem along (h : Path m n) (r : Par m p) :
    ∃ t, Path p t ∧ Par n t := by
  induction h generalizing p with
  | refl => exact ⟨_,.refl,r⟩
  | step a _ ih =>
    obtain ⟨_,d,g⟩ := square a r
    obtain ⟨_,f,b⟩ := ih g
    rcases d with rfl | d
    · exact ⟨_,f,b⟩
    · exact ⟨_,.step d f,b⟩

/-- j depths strictly above the minimum, then one minimum. -/
inductive Block (a : Nat) : Nat → T A → T A → Prop where
  | last {m n : T A} : Step a m n → Block a 0 m n
  | more {j d : Nat} {m n p : T A} :
      a < d → Step d m n → Block a j n p → Block a (j+1) m p

structure Program (C : T A → Prop) (a j : Nat) : Prop where
  repeatBlock : ∀ {m}, C m → ∃ t, Block a j m t ∧ C t
  stay : ∀ {m t}, C m → Par m t → ∃ v, Path t v ∧ C v

def On (C : T A → Prop) (a : Nat) (m : T A) :=
  ∃ k t, Block a k m t ∧ C t

variable {C D : T A → Prop}

theorem Program.persist (b : Program C a j) (c : C m) (r : Red m p) :
    ∃ v, Path p v ∧ C v := by
  suffices ∀ {n}, Red n p → (∃ o, Path n o ∧ C o) → ∃ v, Path p v ∧ C v from
    this r ⟨_,.refl,c⟩
  clear r c
  intro n h
  induction h with
  | refl => exact fun u => u
  | step l _ ih =>
    rintro ⟨_,f,g⟩
    obtain ⟨_,d,u⟩ := along f l
    obtain ⟨_,e,w⟩ := b.stay g u
    exact ih ⟨_,.trans d e,w⟩

theorem Program.start (b : Program C a j) (c : C m) : On C a m :=
  ⟨_, b.repeatBlock c⟩

theorem Program.next (b : Program C a j) (c : On C a m) :
    ∃ l n, Step l m n ∧ a ≤ l ∧ On C a n := by
  obtain ⟨_,_,u,v⟩ := c
  cases u with
  | last h => exact ⟨_,_,h,Nat.le_refl _,b.start v⟩
  | more d h f => exact ⟨_,_,h,Nat.le_of_lt d,_,_,f,v⟩

theorem Program.advance (b : Program C a j) (c : On C a m) (r : Path m n) :
    On C a n := by
  induction r with
  | refl => exact c
  | step f _ ih =>
    obtain ⟨_,_,h,_,w⟩ := b.next c
    cases WeakHead.Head.det f h.erase
    exact ih w


/-- Reduce many fills to the same one-letter mask, without encoding the
    instantiation or making a common choice for two equal-looking slots. -/
theorem fill (m : T A) (s : A → T B) (x : B) (f : A → B)
    (e : ∀ i, f i = x ∨ s i = var (f i)) : Mask x (ren f m) (sub s m) := by
  induction m generalizing B with
  | var i =>
    rw [ren,sub]
    rcases e i with g | g
    · rw [g]
      exact .hide .var
    · rw [g]
      exact .var
  | app _ _ l r => exact .app (l _ _ _ e) (r _ _ _ e)
  | lam _ ih =>
    refine .lam (ih _ _ _ ?_)
    intro i
    cases i with
    | none => exact .inr rfl
    | some i =>
      rcases e i with g | g
      · exact .inl (congrArg some g)
      · rw [up,g]
        exact .inr rfl

theorem packed (m : T A) (s : A → T B) (x : B) :
    Mask x (ren (fun _ => x) m) (sub s m) :=
  fill m s x _ (fun _ => .inl rfl)

theorem plugMask {a b : T (Option A)} (h : Mask (some x) a b) (g : Mask x m n) :
    Mask x (sub (plug m) a) (sub (plug n) b) := by
  refine h.subst rfl ?_
  intro i
  cases i with
  | none => exact g
  | some => exact .var

theorem push (h : Mask x m n) (r : Par m p) : ∃ t, Par n t ∧ Mask x p t := by
  induction r with
  | var => exact ⟨_, .refl _, h⟩
  | lam _ ih =>
    cases h with
    | hide b => cases b
    | lam a =>
      obtain ⟨_,b,d⟩ := ih a
      exact ⟨_,.lam b,.lam d⟩
  | app l g ih jh =>
    cases h with
    | hide a => exact ⟨_, .refl _, .hide (a.par (.app l g))⟩
    | app a b =>
      obtain ⟨_,d,f⟩ := ih a
      obtain ⟨_,e,w⟩ := jh b
      exact ⟨_,.app d e,.app f w⟩
  | root _ _ ih jh =>
    cases h with
    | hide a => cases a with | app a => cases a
    | app a b =>
      cases a with
      | hide a => cases a
      | lam a =>
        obtain ⟨_,d,f⟩ := ih a
        obtain ⟨_,e,w⟩ := jh b
        exact ⟨_,.root d e,plugMask f w⟩

theorem pushRed (h : Mask x m n) (r : Red m p) : ∃ t, Red n t ∧ Mask x p t := by
  induction r generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,b,w⟩ := push h a
    obtain ⟨_,c,f⟩ := ih w
    exact ⟨_,.step b c,f⟩

theorem noFlow (h : Head x m) (r : Step d m n) : False := by
  induction r with
  | root => cases h with | app h => cases h
  | left _ _ ih => cases h with | app a => exact ih a

theorem across (h : Mask x m p) (r : Step d m n) :
    ∃ t, Step d p t ∧ Mask x n t := by
  induction r generalizing p with
  | root e =>
    cases h with
    | hide a => cases a with | app a => cases a
    | app a b =>
      cases a with
      | hide a => cases a
      | lam a => exact ⟨_,.root e,plugMask a b⟩
  | left e l ih =>
    cases h with
    | hide a => cases a with | app a => exact (noFlow a l).elim
    | app a b =>
      obtain ⟨_,f,g⟩ := ih a
      exact ⟨_,.left e f,.app g b⟩

theorem backStep (h : Mask x m p) (e : ¬ Head x m) (r : Step d p n) :
    ∃ t, Step d m t ∧ Mask x t n := by
  induction r generalizing m with
  | root d =>
    cases h with
    | hide a => exact (e a).elim
    | app a b =>
      cases a with
      | hide a => exact (e (.app a)).elim
      | lam a => exact ⟨_,.root d,plugMask a b⟩
  | left d _ ih =>
    cases h with
    | hide a => exact (e a).elim
    | app a b =>
      obtain ⟨_,f,g⟩ := ih a (fun c => e (.app c))
      exact ⟨_,.left d f,.app g b⟩

theorem backPath (s : Uns m) (h : Mask x m p) (r : Path p n) :
    ∃ t, Path m t ∧ Mask x t n := by
  induction r generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u⟩ := depth a
    obtain ⟨_,e,f⟩ := backStep h (fun c => s .refl (.head c)) u
    obtain ⟨_,g,w⟩ := ih (s.fwd (.step e.erase.par .refl)) f
    exact ⟨_,.step e.erase g,w⟩

theorem acrossPath (h : Mask x m p) (r : Path m n) :
    ∃ t, Path p t ∧ Mask x n t := by
  induction r generalizing p with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u⟩ := depth a
    obtain ⟨_,e,f⟩ := across h u
    obtain ⟨_,g,w⟩ := ih f
    exact ⟨_,.step e.erase g,w⟩


def Same (n p : T A) := ∃ x m, Uns m ∧ Mask x m n ∧ Mask x m p

theorem Same.symm (h : Same n p) : Same p n := by
  obtain ⟨_,_,u,v,w⟩ := h
  exact ⟨_,_,u,w,v⟩

theorem Same.step (h : Same n p) (e : Step a n o) (f : Step j p q) :
    a = j ∧ Same o q := by
  obtain ⟨_,_,u,v,w⟩ := h
  obtain ⟨_,d,t⟩ := backStep v (fun c => u .refl (.head c)) e
  obtain ⟨_,g,r⟩ := across w d
  obtain ⟨rfl,rfl⟩ := g.det f
  exact ⟨rfl,_,_,u.fwd (.step d.erase.par .refl),t,r⟩

theorem Same.advance (h : Same n p) (e : Path n o) :
    ∃ t, Path p t ∧ Same o t := by
  obtain ⟨_,_,u,v,w⟩ := h
  obtain ⟨_,d,t⟩ := backPath u v e
  obtain ⟨_,g,r⟩ := acrossPath w d
  exact ⟨_,g,_,_,u.fwd d.red,t,r⟩

theorem Same.lower (s : Same n p) (b : Program D d j)
    (u : Block a k n o) (v : On D d p) : d ≤ a := by
  induction u generalizing p with
  | last h =>
    obtain ⟨_,_,m,l,_⟩ := b.next v
    rw [(s.step h m).1]
    exact l
  | more _ h _ ih =>
    obtain ⟨_,_,m,_,l⟩ := b.next v
    exact ih (s.step h m).2 l

theorem Same.align (s : Same n p) (u : Block a k n o) (v : Block a j p q) :
    k = j ∧ Same o q := by
  induction u generalizing j p with
  | last h =>
    cases v with
    | last g => exact ⟨rfl,(s.step h g).2⟩
    | more l g _ => exact (Nat.ne_of_lt l (s.step h g).1).elim
  | more e h _ ih =>
    cases v with
    | last g => exact (Nat.ne_of_lt e (s.step h g).1.symm).elim
    | more _ g r =>
      obtain ⟨a,w⟩ := ih (s.step h g).2 r
      exact ⟨congrArg Nat.succ a,w⟩

theorem compare (c : Program C a j) (b : Program D d k)
    (s : Same n p) (u : On C a n) (v : On D d p) : a = d ∧ j = k := by
  obtain ⟨_,_,e,f⟩ := u
  obtain ⟨_,_,g,h⟩ := v
  have l := s.lower b e ⟨_,_,g,h⟩
  have r := s.symm.lower c g ⟨_,_,e,f⟩
  cases Nat.le_antisymm l r
  have t := (s.align e g).2
  obtain ⟨_,y,_⟩ := c.repeatBlock f
  obtain ⟨_,z,_⟩ := b.repeatBlock h
  exact ⟨rfl,(t.align y z).1⟩

theorem fromCommon (c : Program C a j) (b : Program D d k)
    (x : A) (s : Uns m) (u : Mask x m n) (v : Mask x m p)
    (e : Beta n o) (f : Beta p q) (g : C o) (h : D q) : a = d ∧ j = k := by
  obtain ⟨_,en,eo⟩ := churchRosser.mp e
  obtain ⟨_,fp,fq⟩ := churchRosser.mp f
  obtain ⟨_,er,ev⟩ := u.pullRed en
  obtain ⟨_,fr,fv⟩ := v.pullRed fp
  obtain ⟨_,et,ft⟩ := er.confluent fr
  obtain ⟨_,ep,eg⟩ := pushRed ev et
  obtain ⟨_,fq',fh⟩ := pushRed fv ft
  have both : Same _ _ := ⟨_,_,s.fwd (.trans er et),eg,fh⟩
  obtain ⟨_,es,ec⟩ := c.persist g (.trans eo ep)
  obtain ⟨_,ed,z⟩ := both.advance es
  obtain ⟨_,fs,fc⟩ := b.persist h ((fq.trans fq').trans ed.red)
  obtain ⟨_,fd,y⟩ := z.symm.advance fs
  exact compare c b y.symm (c.advance (c.start ec) fd) (b.start fc)


def feed (m : T A) : List (T A) → T A
  | [] => m
  | u :: us => feed (app m u) us

/-- After any extra stack there is a canonical form modulo beta for
    some alphabet of canonical states, at some base depth, with period j+1. -/
def Resident (j : Nat) (m : T A) :=
  ∀ us, ∃ (C : T A → Prop) (a : Nat) (n : T A),
    Program C a j ∧ C n ∧ Beta (feed m us) n

theorem Resident.extra (h : Resident j m) (t : T A) : Resident j (app m t) :=
  fun us => h (t :: us)

theorem Resident.equal (s : Uns m) (x : B) {σ τ : A → T B}
    (l : Resident j (sub σ m)) (r : Resident k (sub τ m)) : j = k := by
  obtain ⟨_,_,_,a,b,c⟩ := l []
  obtain ⟨_,_,_,d,e,f⟩ := r []
  exact (fromCommon a d x (s.rename (fun _ => x)) (packed m σ x)
    (packed m τ x) c f b e).2

def fillNext (σ : A → T B) (t : T B) : Option A → T B
  | none => t
  | some i => σ i

theorem applyNext (σ : A → T B) (t : T B) (m : T A) :
    sub (fillNext σ t) (fresh m) = app (sub σ m) t := by
  unfold fresh
  rw [sub,subRen]
  rfl

theorem rightStack (s : Uns m) (x : B) {σ τ : A → T B} {vs : List (T B)}
    (l : Resident j (sub σ m)) (r : Resident k (feed (sub τ m) vs)) : j = k := by
  induction vs generalizing A with
  | nil => exact Resident.equal s x l r
  | cons u _ ih =>
    apply ih (m := fresh m) (σ := fillNext σ u) (τ := fillNext τ u) s.fresh
    · rw [applyNext]
      exact l.extra u
    · rw [applyNext]
      exact r

theorem onePeriod (s : Uns m) (x : B) {σ τ : A → T B} {us vs : List (T B)}
    (l : Resident j (feed (sub σ m) us)) (r : Resident k (feed (sub τ m) vs)) :
    j = k := by
  induction us generalizing A vs with
  | nil => exact rightStack s x l r
  | cons u _ ih =>
    cases vs with
    | nil => exact (rightStack s x r l).symm
    | cons v w =>
      apply ih (m := fresh m) (σ := fillNext σ u) (τ := fillNext τ v) (vs := w) s.fresh
      · rw [applyNext]
        exact l
      · rw [applyNext]
        exact r

#print axioms freshRed
#print axioms Program.persist
#print axioms fromCommon
#print axioms onePeriod

end FrontierResearch.Cycles

namespace FrontierResearch.Cycles
open T BohmView
open WeakHead (Path)
variable {A B : Type} {m n o p q : T A} {a d j k l : Nat} {x : A}

theorem Step.add (h : Step d m n) (us : List (T A)) :
    Step (d + us.length) (feed m us) (feed n us) := by
  induction us generalizing d m n with
  | nil => exact h
  | cons _ us ih =>
    rw [List.length_cons,← Nat.add_assoc, Nat.add_right_comm]
    exact ih (.left rfl h)

theorem Block.add (h : Block a j m n) (us : List (T A)) :
    Block (a + us.length) j (feed m us) (feed n us) := by
  induction h with
  | last u => exact .last (u.add us)
  | more d u _ ih => exact .more (Nat.add_lt_add_right d _) (u.add us) ih

theorem Block.path (h : Block a j m n) : Path m n := by
  induction h with
  | last u => exact .step u.erase .refl
  | more _ u _ ih => exact .step u.erase ih

theorem feedAppend (m : T A) (us vs : List (T A)) :
    feed m (us ++ vs) = feed (feed m us) vs := by
  induction us generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Curried first-order application trees with slots numbered downwards. -/
inductive E where
  | sym (j : Nat)
  | ap (l r : E)

local infixl:70 " ◇ " => E.ap

def eval (ρ : Nat → T A) : E → T A
  | .sym i => ρ i
  | .ap u v => app (eval ρ u) (eval ρ v)

def addSlot (ρ : Nat → T A) (k : Nat) (m : T A) (i : Nat) :=
  if i = k then m else ρ i

def extend (ρ : Nat → T A) (k : Nat) : Nat → T (Option A) :=
  addSlot (fun i => ren some (ρ i)) k (var none)

def cur {A : Type} (e : E) (ρ : Nat → T A) : Nat → T A
  | 0 => eval ρ e
  | k+1 => lam (cur e (extend ρ k) k)

theorem subEval (e : E) (ρ : Nat → T A) (σ : A → T B) :
    sub σ (eval ρ e) = eval (fun i => sub σ (ρ i)) e := by
  induction e with
  | sym => rfl
  | ap _ _ ih jh => rw [eval,sub,ih,jh]; rfl

theorem subCur (e : E) (ρ : Nat → T A) (k : Nat) (σ : A → T B) :
    sub σ (cur e ρ k) = cur e (fun i => sub σ (ρ i)) k := by
  induction k generalizing A B with
  | zero => exact subEval _ _ _
  | succ k ih =>
    rw [cur,cur,sub,ih]
    congr 2
    funext i
    unfold extend addSlot
    by_cases h : i = k
    · simp only [h, if_true, sub, up]
    · simp only [h, if_false, subRen, up, renSub]

theorem curStep (e : E) (ρ : Nat → T A) (k : Nat) (t : T A) :
    Step 0 (app (cur e ρ (k+1)) t) (cur e (addSlot ρ k t) k) := by
  have eq : sub (plug t) (cur e (extend ρ k) k) = cur e (addSlot ρ k t) k := by
    rw [subCur]
    congr 1
    funext i
    unfold extend addSlot
    by_cases h : i = k
    · simp only [h, if_true, sub, plug]
    · simp only [h, if_false, cancel]
  rw [← eq, cur]
  exact .root rfl

def putAll (ρ : Nat → T A) : List (T A) → Nat → T A
  | [] => ρ
  | u :: us => putAll (addSlot ρ us.length u) us

theorem supplied (e : E) (ρ : Nat → T A) (u : T A) (us : List (T A)) :
    Block 0 us.length (feed (cur e ρ (us.length+1)) (u :: us))
      (eval (putAll ρ (u :: us)) e) := by
  induction us generalizing ρ u with
  | nil => exact .last (curStep e ρ 0 u)
  | cons v us ih =>
    have h := (curStep e ρ (v :: us).length u).add (v :: us)
    rw [Nat.zero_add] at h
    exact .more (Nat.succ_pos _) h (ih _ _)


def Ok (h : Nat) : E → Prop
  | .sym i => i < h
  | .ap u v => Ok h u ∧ Ok h v

theorem neat {e : E} {h : Nat} {ρ : Nat → T A} (g : Ok h e)
    (w : ∀ i, i < h → ∃ x, ρ i = var x) : Rigid (eval ρ e) ∧ ∃ x, Head x (eval ρ e) := by
  induction e with
  | sym i =>
    obtain ⟨_,u⟩ := w i g
    rw [eval,u]
    exact ⟨by intro m d; cases d; rfl,_,.var⟩
  | ap v _ ih jh =>
    obtain ⟨r,_,y⟩ := ih g.1
    obtain ⟨l,_⟩ := jh g.2
    refine ⟨?_,_,.app y⟩
    intro m d
    rw [eval] at d ⊢
    generalize u : eval ρ v = t at d r y ⊢
    cases d with
    | app a b => rw [r a,l b]
    | root => cases y

theorem neatCur {h : Nat} {e : E} (g : Ok h e) (ρ : Nat → T A) (k : Nat)
    (w : ∀ i, k ≤ i → i < h → ∃ x, ρ i = var x) : Rigid (cur e ρ k) := by
  induction k generalizing A with
  | zero => exact (neat g (fun i z => w i (Nat.zero_le i) z)).1
  | succ k ih =>
    refine rigidLam (ih (extend ρ k) ?_)
    intro i hi gi
    unfold extend addSlot
    by_cases u : i = k
    · rw [if_pos u]; exact ⟨_,rfl⟩
    · obtain ⟨_,d⟩ := w i (by omega) gi
      simp only [if_neg u,d]
      exact ⟨_,rfl⟩

def I : T A := lam (var none)
def start : Nat → T A := fun _ => I
def powerE (l p : E) : Nat → E
  | 0 => p
  | r+1 => l ◇ powerE l p r
def power (l p : T A) : Nat → T A
  | 0 => p
  | r+1 => app l (power l p r)

theorem powerOk {l p : E} {h : Nat} (a : Ok h l) (b : Ok h p) (r : Nat) :
    Ok h (powerE l p r) := by
  induction r with
  | zero => exact b
  | succ _ ih => exact ⟨a,ih⟩

theorem powerEval (ρ : Nat → T A) (l p : E) (r : Nat) :
    eval ρ (powerE l p r) = power (eval ρ l) (eval ρ p) r := by
  induction r with
  | zero => rfl
  | succ _ ih => rw [powerE,eval,ih]; rfl

theorem delay (us : List (T A)) (h : 0 < us.length)
    (g : Block 0 k (feed m us) n) (r : Nat) :
    Block 0 (k+r) (feed (power I m r) us) n := by
  induction r with
  | zero => exact g
  | succ r ih =>
    have u : Step 0 (power I m (r+1)) (power I m r) := .root rfl
    have v := u.add us
    rw [Nat.zero_add] at v
    exact .more h v ih

theorem iPar (p : Par (I : T A) n) : n = I := by
  cases p with
  | lam h => cases h; rfl

theorem shorten (r : Nat) (s : Rigid m) (p : Par (power I m r) n) :
    ∃ k, n = power I m k := by
  induction r generalizing n with
  | zero => exact ⟨0,s p⟩
  | succ r ih =>
    cases p with
    | app a b =>
      obtain ⟨j,rfl⟩ := ih b
      rw [iPar a]
      exact ⟨j+1,rfl⟩
    | root a b =>
      cases a
      exact ih b


/-- The actual two normal halves. Symbols 9 down to 0 in the front use
    p q l e s d b i X T. Symbols 7 down to 0 in the back omit X,T. -/
def headE (r : Nat) (p q l e s d b i X t : E) :=
  powerE l p r ◇ p ◇ q ◇ l ◇ e ◇ s ◇ d ◇ b ◇ i ◇ X ◇ t

def downE (p q l e s d b i : E) :=
  q ◇ p ◇ q ◇ l ◇ e ◇ s ◇ d ◇ b ◇ i

def frontE (r : Nat) :=
  let p := E.sym 9
  let q := E.sym 8
  let l := E.sym 7
  let e := E.sym 6
  let s := E.sym 5
  let d := E.sym 4
  let b := E.sym 3
  let i := E.sym 2
  let X := E.sym 1
  let t := E.sym 0
  let st := headE r p q l e s d b
  let dn := downE p q l e s d b
  st i (b ◇ (e ◇ i)) (st (s ◇ i) X (dn (s ◇ i)) ◇ t)

def backE (r : Nat) :=
  let p := E.sym 7
  let q := E.sym 6
  let l := E.sym 5
  let e := E.sym 4
  let s := E.sym 3
  let d := E.sym 2
  let b := E.sym 1
  let i := E.sym 0
  let st := headE r p q l e s d b
  let dn := downE p q l e s d b
  st (s ◇ i) (b ◇ (e ◇ (d ◇ i))) (dn (s ◇ i)) ◇ dn i

def R (r : Nat) : T A := cur (frontE r) start 10
def Q (r : Nat) : T A := cur (backE r) start 8

theorem frontOk (r : Nat) : Ok 10 (frontE r) := by
  have g : Ok 10 (powerE (.sym 7) (.sym 9) r) :=
    powerOk (by rw [Ok]; decide) (by rw [Ok]; decide) r
  simp only [frontE,headE,downE,Ok,g]
  decide

theorem backOk (r : Nat) : Ok 8 (backE r) := by
  have g : Ok 8 (powerE (.sym 5) (.sym 7) r) :=
    powerOk (by rw [Ok]; decide) (by rw [Ok]; decide) r
  simp only [backE,headE,downE,Ok,g]
  decide

theorem rigidR (r : Nat) : Rigid (R r : T A) :=
  neatCur (frontOk r) start 10 (by intro i h u; omega)

theorem rigidQ (r : Nat) : Rigid (Q r : T A) :=
  neatCur (backOk r) start 8 (by intro i h u; omega)

def front (r c : Nat) (q e s d b i X t : T A) :=
  feed (power I (R r) c) [R r,q,I,e,s,d,b,i,X,t]

def back (r : Nat) (q e s d b i : T A) :=
  feed q [R r,q,I,e,s,d,b,i]

def next (r : Nat) (q e s d b i X t : T A) :=
  front r r q e s d b i (app b (app e i))
    (app (front r r q e s d b (app s i) X (back r q e s d b (app s i))) t)

theorem full (r : Nat) (q e s d b i X t : T A) :
    Block 0 9 (front r 0 q e s d b i X t) (next r q e s d b i X t) := by
  have h := supplied (frontE r) start (R r) [q,I,e,s,d,b,i,X,t]
  simp only [frontE,headE,downE,eval,powerEval] at h
  exact h

theorem rear (r : Nat) (e s d b i : T A) :
    Block 0 7 (back r (Q r) e s d b i)
      (app (front r r (Q r) e s d b (app s i) (app b (app e (app d i)))
        (back r (Q r) e s d b (app s i))) (back r (Q r) e s d b i)) := by
  have h := supplied (backE r) start (R r) [Q r,I,e,s,d,b,i]
  simp only [backE,headE,downE,eval,powerEval] at h
  exact h

theorem edge (r c : Nat) (q e s d b i X t : T A) :
    Block 0 (9+c) (front r c q e s d b i X t) (next r q e s d b i X t) :=
  delay [R r,q,I,e,s,d,b,i,X,t] (Nat.succ_pos _)
    (m := R r) (full r q e s d b i X t) c


def Can (r k : Nat) (m : T A) :=
  ∃ (q e s d b i X t : T A) (us : List (T A)),
    us.length = k ∧ m = feed (front r r q e s d b i X t) us

theorem done (r : Nat) (q e s d b i X t : T A) (us : List (T A)) :
    Can r us.length (feed (next r q e s d b i X t) us) :=
  ⟨_,_,_,_,_,_,_,_,_,rfl,rfl⟩

theorem peel {v : T A} (h : Par (app (app m n) o) v) :
    ∃ l w, Par (app m n) l ∧ Par o w ∧ v = app l w := by
  cases h with
  | app a b => exact ⟨_,_,a,b,rfl⟩

theorem stackCut (us : List (T A)) (h : Par (feed (app m n) us) p) :
    ∃ (v : T A) (ts : List (T A)), Par (app m n) v ∧ ts.length = us.length ∧ p = feed v ts := by
  induction us generalizing m n with
  | nil => exact ⟨_,[],h,rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨_,ts,f,g,rfl⟩ := ih h
    obtain ⟨l,w,a,_,rfl⟩ := peel f
    exact ⟨l,w :: ts,a,congrArg Nat.succ g,rfl⟩

theorem driver (r : Nat) (p : T A)
    (h : Par (app (power I (R r) r) (R r)) p) :
    (∃ c, p = app (power I (R r) c) (R r)) ∨
    WeakHead.Head (app (R r) (R r)) p := by
  cases r with
  | succ k =>
    obtain ⟨_,_,a,b,rfl⟩ := peel h
    obtain ⟨_,rfl⟩ := shorten (k+1) (rigidR _) a
    rw [rigidR _ b]
    exact .inl ⟨_,rfl⟩
  | zero =>
    have h' : Par (app (R 0) (R 0)) p := h
    have aux {u : T (Option A)} {v : T A} (a : Rigid (lam u)) (b : Rigid v)
        (f : Par (app (lam u) v) p) :
        p = app (lam u) v ∨ WeakHead.Head (app (lam u) v) p := by
      cases f with
      | app g y => exact .inl (by rw [a g,b y])
      | root g y =>
        have w := a (.lam g)
        cases w
        rw [b y]
        exact .inr .root
    rcases aux (rigidR _) (rigidR _) h' with u | f
    · exact .inl ⟨0,u⟩
    · exact .inr f

theorem headFeed (h : WeakHead.Head m n) (us : List (T A)) :
    WeakHead.Head (feed m us) (feed n us) := by
  obtain ⟨_,u⟩ := depth h
  exact (u.add us).erase

theorem Block.skip (h : Block a j m n) (u : WeakHead.Head m o) : Path o n := by
  cases h with
  | last v =>
    cases u.det v.erase
    exact .refl
  | more _ v r =>
    cases u.det v.erase
    exact r.path

theorem oneReturn (r : Nat) (q e s d b i X t : T A) (h : Par (front r r q e s d b i X t) p) :
    ∃ q' e' s' d' b' i' X' t', Path p (next r q' e' s' d' b' i' X' t') := by
  obtain ⟨_,t',h1,_,rfl⟩ := peel h
  obtain ⟨_,X',h2,_,rfl⟩ := peel h1
  obtain ⟨_,i',h3,_,rfl⟩ := peel h2
  obtain ⟨_,b',h4,_,rfl⟩ := peel h3
  obtain ⟨_,d',h5,_,rfl⟩ := peel h4
  obtain ⟨_,s',h6,_,rfl⟩ := peel h5
  obtain ⟨_,e',h7,_,rfl⟩ := peel h6
  obtain ⟨_,I',h8,f,rfl⟩ := peel h7
  obtain ⟨u,q',h9,_,rfl⟩ := peel h8
  rw [iPar f]
  refine ⟨q',e',s',d',b',i',X',t',?_⟩
  rcases driver r u h9 with ⟨c,rfl⟩ | v
  · exact (edge r c q' e' s' d' b' i' X' t').path
  · exact (full r q' e' s' d' b' i' X' t').skip
      (headFeed v [q',I,e',s',d',b',i',X',t'])

theorem pathFeed (h : Path m n) (us : List (T A)) : Path (feed m us) (feed n us) := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact .step (headFeed a us) ih

theorem canon (r k : Nat) : Program (A := A) (Can r k) k (9+r) := by
  constructor
  · rintro _ ⟨q,e,s,d,b,i,X,t,us,rfl,rfl⟩
    have h := (edge r r q e s d b i X t).add us
    rw [Nat.zero_add] at h
    exact ⟨_,h,done _ _ _ _ _ _ _ _ _ _⟩
  · rintro _ _ ⟨q,e,s,d,b,i,X,t,us,rfl,rfl⟩ h
    obtain ⟨_,vs,f,g,rfl⟩ := stackCut us h
    obtain ⟨_,_,_,_,_,_,_,_,v⟩ := oneReturn r q e s d b i X t f
    rw [← g]
    exact ⟨_,pathFeed v _,done _ _ _ _ _ _ _ _ _ _⟩


theorem betaFeed (h : Beta m n) (us : List (T A)) : Beta (feed m us) (feed n us) := by
  induction us generalizing m n with
  | nil => exact h
  | cons _ _ ih => exact ih (.app h .refl)

theorem atStage (r : Nat) (q e s d b i X t : T A) (us : List (T A))
    (h : Beta m (feed (front r r q e s d b i X t) us)) : Resident (9+r) m := by
  intro vs
  have g := betaFeed h vs
  rw [← feedAppend] at g
  exact ⟨_,_,_,canon _ _,⟨_,_,_,_,_,_,_,_,_,rfl,rfl⟩,g⟩

theorem subI (σ : A → T B) : sub σ I = I := rfl
theorem subR (σ : A → T B) (r : Nat) : sub σ (R r) = R r := by
  unfold R
  rw [subCur]
  rfl

theorem subPower (σ : A → T B) (r c : Nat) :
    sub σ (power I (R r) c) = power I (R r) c := by
  induction c with
  | zero => exact subR σ r
  | succ _ ih => rw [power,sub,subI,ih]; rfl

theorem subFeed (σ : A → T B) (us : List (T A)) :
    sub σ (feed m us) = feed (sub σ m) (us.map (sub σ)) := by
  induction us generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem subFront (σ : A → T B) (r : Nat) (q e s d b i X t : T A) :
    sub σ (front r r q e s d b i X t) =
      front r r (sub σ q) (sub σ e) (sub σ s) (sub σ d) (sub σ b) (sub σ i)
        (sub σ X) (sub σ t) := by
  unfold front
  rw [subFeed,subPower]
  simp only [List.map_cons, List.map_nil, subI, subR]

theorem subBeta (σ : A → T B) (h : Beta m n) : Beta (sub σ m) (sub σ n) := by
  obtain ⟨_,g,f⟩ := churchRosser.mp h
  apply churchRosser.mpr
  exact ⟨_,Red.map (f := sub σ) (fun d => d.subst (fun _ => .refl _)) g,
    Red.map (f := sub σ) (fun d => d.subst (fun _ => .refl _)) f⟩

/-- All auxiliary data can vary. In particular q need not be Q r. -/
def Hit (r : Nat) (m : T A) :=
  ∃ (B : Type) (σ : A → T B) (us vs : List (T B)) (q e s d b i X t : T B),
    Beta (feed (sub σ m) us) (feed (front r r q e s d b i X t) vs)

theorem Hit.special {r : Nat} (h : Hit r m) :
    ∃ (σ : A → T Unit) (us : List (T Unit)), Resident (9+r) (feed (sub σ m) us) := by
  obtain ⟨B,σ,us,vs,q,e,s,d,b,i,X,t,g⟩ := h
  have f := subBeta (fun _ => var ()) g
  rw [subFeed,subSub,subFeed,subFront] at f
  exact ⟨_,_,atStage _ _ _ _ _ _ _ _ _ _ f⟩

theorem uniqueHit (s : Uns m) (u : Hit j m) (v : Hit k m) : j = k := by
  obtain ⟨_,_,a⟩ := u.special
  obtain ⟨_,_,b⟩ := v.special
  exact Nat.add_left_cancel (onePeriod s () a b)

#print axioms full
#print axioms rear
#print axioms canon
#print axioms uniqueHit
end FrontierResearch.Cycles

```
