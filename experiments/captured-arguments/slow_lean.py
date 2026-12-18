"""Check arbitrary words, periodic descent, holding and directed cost on stdin."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

prefix = StringIO()
with redirect_stdout(prefix):
    runpy.run_path(str(Path(__file__).with_name("carried_lean.py")))
print(prefix.getvalue().split("#print axioms pullStep")[0])

print(r"""-- Recover arbitrary incomparable state words, including nested binders.
namespace Words
theorem renSize (m : T A) (r : A → B) : nodes (ren r m) = nodes m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ ih jh => simp only [ren, nodes, ih, jh]
  | lam _ ih => simp only [ren, nodes, ih]

inductive Part : {A : Type} → T A → T A → Prop where
  | here {A : Type} {m : T A} : Part m m
  | left {A : Type} {m u v : T A} : Part m u → Part m (app u v)
  | right {A : Type} {m u v : T A} : Part m v → Part m (app u v)
  | down {A : Type} {m : T A} {u : T (Option A)} : Part (ren some m) u → Part m (lam u)

theorem Part.size (h : Part m n) : nodes m ≤ nodes n := by
  induction h with
  | here => exact Nat.le_refl _
  | left _ ih | right _ ih => rw [nodes]; omega
  | down _ ih => rw [renSize] at ih; rw [nodes]; omega

theorem Part.fill (h : Part m n) (f : A → T B) : Part (sub f m) (sub f n) := by
  induction h generalizing B with
  | here => exact .here
  | left _ ih => exact .left (ih _)
  | right _ ih => exact .right (ih _)
  | down _ ih =>
    apply Part.down
    have d := ih (up f)
    rw [subRen] at d
    rw [renSub]
    exact d

def Apart (u v : T B) := (Part u v → u = v) ∧ (Part v u → v = u)
theorem Apart.upward (h : Apart p q) (s : B) : Apart (ren some p) (ren some q) := by
  constructor
  · intro a
    have b := a.fill (plug (var s))
    rw [cancel, cancel] at b
    exact congrArg _ (h.1 b)
  · intro a
    have b := a.fill (plug (var s))
    rw [cancel, cancel] at b
    exact congrArg _ (h.2 b)

def ForWord (s : B) (v : T B) (f : A → T B) :=
  Uses s v ∧ (∀ b, v ≠ lam b) ∧ ∀ i, (∃ x, x ≠ s ∧ f i = var x) ∨ f i = v

theorem ForWord.shift (h : ForWord s p f) : ForWord (some s) (ren some p) (up f) := by
  refine ⟨(usesRename _ some (fun {_ _} => Option.some.inj)).mpr h.1, ?_, ?_⟩
  · intro b d
    cases p with
    | lam => exact h.2.1 _ rfl
    | var | app => cases d
  intro i
  cases i with
  | none => exact .inl ⟨_, by simp, rfl⟩
  | some i =>
    rcases h.2.2 i with ⟨x, e, k⟩|e
    · exact .inl ⟨some x, fun c => e (Option.some.inj c), by rw [up,k]; rfl⟩
    · exact .inr (by rw [up,e])

theorem found (m : T A) (h : ForWord s p f) (u : Uses s (sub f m)) : Part p (sub f m) := by
  induction m generalizing B with
  | var i =>
    rcases h.2.2 i with ⟨x, e, k⟩|e
    · rw [sub,k] at u
      exact False.elim (e (Eq.symm u))
    · rw [sub,e]; exact .here
  | app _ _ ih jh =>
    rcases u with l|r
    · exact .left (ih h l)
    · exact .right (jh h r)
  | lam _ ih => exact .down (ih h.shift u)

theorem noApp {u v : T A} (hf : ForWord s p f) (hg : ForWord s q g)
    (e : Part q p → q = p) (i : A) : f i ≠ sub g (app u v) := by
  intro d
  rcases hf.2.2 i with ⟨_,_,h⟩|h
  · rw [h,sub] at d; cases d
  rw [h,sub] at d
  have k := hf.1
  rw [d] at k
  have l : Part q p := by
    rw [d]
    exact found (app u v) hg k
  have eq := congrArg nodes ((e l).trans d)
  rw [nodes] at eq
  rcases k with a|b
  · have z := (found u hg a).size
    omega
  · have z := (found v hg b).size
    omega

theorem noLam (hf : ForWord s p f) (i : A) (b : T (Option B)) : f i ≠ lam b := by
  rcases hf.2.2 i with ⟨_,_,h⟩|h
  · rw [h]; intro e; cases e
  · rw [h]; exact hf.2.1 b

theorem fullDecode (m n : T A) (c : ForWord s p f) (d : ForWord s q g) (a : Apart p q)
    (l : ∀ i j, f i = g j → i = j) (e : sub f m = sub g n) :
    m = n ∧ ∀ i, Uses i m → f i = g i := by
  induction m generalizing B with
  | var j =>
    cases n with
    | var k =>
      have b := l j k e
      subst k
      exact ⟨rfl, fun i h => by rw [show i = j from h]; exact e⟩
    | app => exact False.elim (noApp c d a.2 j e)
    | lam => exact False.elim (noLam c j _ e)
  | app u v ih jh =>
    cases n with
    | var i => exact False.elim (noApp d c a.1 i e.symm)
    | app w r =>
      obtain ⟨rfl, h⟩ := ih w c d a l (T.app.inj e).1
      obtain ⟨rfl, b⟩ := jh r c d a l (T.app.inj e).2
      exact ⟨rfl, fun i hu => Or.elim hu (h i) (b i)⟩
    | lam => cases e
  | lam u ih =>
    cases n with
    | var i => exact False.elim (noLam d i _ e.symm)
    | app => cases e
    | lam v =>
      have j : ∀ i k, up f i = up g k → i = k := by
        intro i k h
        cases i <;> cases k
        · rfl
        · rename_i k
          simp only [up] at h
          generalize g k = t at h
          cases t <;> cases h
        · rename_i i
          simp only [up] at h
          generalize f i = t at h
          cases t <;> cases h
        · exact congrArg some (l _ _ (recoverRename s h))
      obtain ⟨rfl,h⟩ := ih v c.shift d.shift (a.upward s) j (T.lam.inj e)
      exact ⟨rfl, fun i hu => recoverRename s (h (some i) hu)⟩

theorem larger (m : T A) (i : A) (e : Uses i m) (h : 1 < nodes (f i)) :
    nodes m < nodes (sub f m) := by
  induction m generalizing B with
  | var x =>
    rw [show x = i from Eq.symm e,sub,nodes]
    exact h
  | app u v ih jh =>
    rw [sub,nodes,nodes]
    rcases e with a|b
    · have w := ih i a h
      have t := sizeSub v f
      omega
    · have w := jh i b h
      have t := sizeSub u f
      omega
  | lam _ ih =>
    rw [sub,nodes,nodes]
    have d : 1 < nodes (up f (some i)) := by rw [up,renSize]; exact h
    exact Nat.add_lt_add_left (ih _ e d) _

-- Even when the words have several occurrences of s or contain other binders.
theorem fullMeet {u v : T B} {Y Z : T Unit} (needed : ∀ M, Red Y M → Uses () M)
    (l : Rigid u) (r : Rigid v) (i : Uses s u) (j : Uses s v) (w : 1 < nodes u)
    (a : Apart u v)
    (p₁ : Red (sub (fun _ => u) Y) p)
    (p₂ : Red (sub (fun _ => v) Z) p) :
    u = v ∧ ∃ M, Red Y M ∧ Red Z M ∧ nodes M < nodes p := by
  obtain ⟨M, b, c⟩ := pull Y (fun _ => l) p₁
  obtain ⟨N, d, g⟩ := pull Z (fun _ => r) p₂
  have cu : ForWord s u (fun _ : Unit => u) := ⟨i,l.2,fun _ => .inr rfl⟩
  have cv : ForWord s v (fun _ : Unit => v) := ⟨j,r.2,fun _ => .inr rfl⟩
  obtain ⟨rfl, h⟩ := fullDecode M N cu cv a (fun _ _ _ => rfl) (c.symm.trans g)
  refine ⟨h () (needed M b), _, b, d, ?_⟩
  rw [c]
  exact larger M () (needed M b) w
end Words

namespace Cycles
open Injective (it Periodic itCongr itAdd cancelPeriodic)

variable {h F t u : Closed}

theorem commute (h t : Closed) (n : Nat) : it h n (app h t) = app h (it h n t) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [it, ih]; rfl

theorem next (p : Periodic h t) : Periodic h (app h t) := by
  obtain ⟨n,r⟩ := p
  exact ⟨n,by rw [commute]; exact .app .refl r⟩

theorem each (p : Periodic h t) (n : Nat) : Periodic h (it h n t) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact next ih

-- The premise is on TWO independent paths, with no direction from w back to M.
-- An equality of periodic images leads to an equality of the original labels.
theorem inject {U : Closed → T Unit}
    (need : ∀ t, Periodic h t → ∀ M, Red (U t) M → Uses () M)
    (split : ∀ t u W, Periodic h t → Periodic h u →
      Red (U t) W → Red (U u) W → Beta t u ∨
      ∃ (a b w : T Bool), Rigid a ∧ Rigid b ∧ Uses false a ∧ Uses false b ∧
        1 < nodes a ∧ Words.Apart a b ∧
        Red (sub (fun _ => a) (U (app h t))) w ∧
        Red (sub (fun _ => b) (U (app h u))) w ∧ nodes w ≤ nodes W)
    (pt : Periodic h t) (pu : Periodic h u) (e : Beta (U t) (U u)) : Beta t u := by
  obtain ⟨W,l,r⟩ := churchRosser.mp e
  suffices ∀ n : Nat, ∀ t u w, nodes w < n → Periodic h t → Periodic h u →
      Red (U t) w → Red (U u) w → Beta t u by
    exact this (nodes W+1) _ _ W (by omega) pt pu l r
  intro n
  induction n with
  | zero => intro _ _ w z; omega
  | succ n ih =>
    intro t u w z pt pu l r
    rcases split t u w pt pu l r with b|⟨a,b,v,i,j,p,q,c,g,x,y,d⟩
    · exact b
    obtain ⟨_,M,i,j,k⟩ := Words.fullMeet (need _ (next pt)) i j p q c g x y
    exact cancelPeriodic pt pu (ih _ _ M (by omega) (next pt) (next pu) i j)

variable {V : Closed → Closed}

theorem reverse (e : ∀ t, Beta (app F (V (app h t))) (V t)) (t : Closed) (n : Nat) :
    Beta (it F n (V (it h n t))) (V t) := by
  induction n generalizing t with
  | zero => exact .refl
  | succ n ih =>
    have a := ih (app h t)
    rw [commute] at a
    exact (Beta.app (Beta.refl (m := F)) a).trans (e t)

theorem period (e : ∀ t, Beta (app F (V (app h t))) (V t))
    (r : ∀ t u, Beta t u → Beta (V t) (V u))
    {k : Nat} (a : Beta (it h k t) t) : Beta (it F k (V t)) (V t) :=
  (itCongr .refl _ (r _ _ a.symm)).trans (reverse e t k)

theorem image (e : ∀ t, Beta (app F (V (app h t))) (V t))
    (r : ∀ t u, Beta t u → Beta (V t) (V u))
    (pt : Periodic h t) : Periodic F (V t) := by
  obtain ⟨n,b⟩ := pt
  exact ⟨n, period e r b⟩

theorem samePeriods (e : ∀ t, Beta (app F (V (app h t))) (V t))
    (r : ∀ t u, Beta t u → Beta (V t) (V u))
    (inj : ∀ t u, Periodic h t → Periodic h u → Beta (V t) (V u) → Beta t u)
    (pt : Periodic h t) (n : Nat) :
    Beta (it F n (V t)) (V t) ↔ Beta (it h n t) t := by
  refine ⟨fun a => ?_, period e r⟩
  have p := image e r (each pt n)
  have q := image e r pt
  have d := (reverse e t n).trans a.symm
  suffices ∀ n, ∀ x y, Periodic F x → Periodic F y →
      Beta (it F n x) (it F n y) → Beta x y by
    exact inj _ _ (each pt n) pt (this _ _ _ p q d)
  intro k
  induction k with
  | zero => exact fun _ _ _ _ j => j
  | succ k ih =>
    intro x y i j b
    exact ih x y i j (cancelPeriodic (each i k) (each j k) b)

end Cycles

namespace Replay
-- A reduct in each image suffices, also under binders.
theorem parallelImages (m : T A) (a : ∀ i, Red (f i) (g i)) :
    Red (sub f m) (sub g m) := by
  induction m generalizing B with
  | var => exact a _
  | app _ _ l r => exact .app (l a) (r a)
  | lam _ ih =>
    apply Red.lam
    apply ih
    rintro (_ | x)
    · exact .refl
    · exact Red.map (f := ren some) (fun p => p.rename some) (a x)

theorem inst {m n : T A} (a : Red m n) (b : ∀ i, Red (f i) (g i)) :
    Red (sub f m) (sub g n) := by
  have p := a.map (f := sub f) (fun t => t.subst (fun _ => .refl _))
  exact p.trans (parallelImages _ b)

-- This gives an actual path at the original label when r has been advanced.
theorem supplied {m n : T (Option A)} {t v : T A} (a : Red m n) (b : Red t v) :
    Red (sub (plug t) m) (sub (plug v) n) := by
  apply inst a
  rintro (_|x)
  · exact b
  · exact .refl

-- The key type may be infinite. The actual term uses only finitely many names.
variable {J : Type}
def put (d : J → T A) : Sum A J → T A
  | .inl x => var x
  | .inr j => d j
def thaw (d : J → T A) (drop : J → Bool) : Sum A J → T (Sum A J)
  | .inl x => var (.inl x)
  | .inr j => if drop j then ren Sum.inl (d j) else var (.inr j)

structure Record (A J : Type) where
  term : T (Sum A J)
  first : J → T A
  now : J → T A
  progress : ∀ j, Red (first j) (now j)

def held (r : Record A J) := sub (put r.first) r.term
def actual (r : Record A J) := sub (put r.now) r.term

inductive Move : Record A J → Record A J → Prop where
  | outside (r : Record A J) {y : T (Sum A J)} (a : Red r.term y) :
      Move r {r with term := y}
  | copy (r : Record A J) (k : J → J) (y : T (Sum A J))
      (a : r.term = ren (Sum.map id k) y) (v : J → T A)
      (b : ∀ j, Red (r.now (k j)) (v j)) :
      Move r ⟨y, fun j => r.first (k j), v, fun j => (r.progress _).trans (b j)⟩
  | prune (r : Record A J) (drop : J → Bool) :
      Move r {r with term := sub (thaw r.now drop) r.term}

theorem one {r z : Record A J} (a : Move r z) :
    Red (held r) (held z) ∧ Red (actual r) (actual z) := by
  cases a with
  | outside h =>
    exact ⟨inst h (fun _ => .refl), inst h (fun _ => .refl)⟩
  | copy k y e v b =>
    simp only [held, actual, e, subRen]
    constructor
    · apply parallelImages
      rintro (_|_) <;> exact .refl
    · apply parallelImages
      rintro (x|j)
      · exact .refl
      · exact b j
  | prune drop =>
    have fi (t : J → T A) (c : ∀ j, Red (t j) (r.now j)) :
        Red (sub (put t) r.term) (sub (put t) (sub (thaw r.now drop) r.term)) := by
      rw [subSub]
      apply parallelImages
      rintro (x|j)
      · exact .refl
      · simp only [thaw]
        split
        · rw [subRen]
          change Red (t j) (sub var (r.now j))
          rw [subId]
          exact c j
        · exact .refl
    exact ⟨fi _ r.progress, fi _ (fun _ => .refl)⟩

inductive Path : Record A J → Record A J → Prop where
  | done {r : Record A J} : Path r r
  | step {r y z : Record A J} : Move r y → Path y z → Path r z

theorem replay {r z : Record A J} (a : Path r z) (start : r.first = r.now) :
    Red (actual r) (held z) ∧ Red (held z) (actual z) := by
  have h : Red (held r) (held z) := by
    clear start
    induction a with
    | done => exact .refl
    | step e _ ih => exact (one e).1.trans ih
  unfold held at h
  rw [start] at h
  refine ⟨h,parallelImages _ ?_⟩
  rintro (x|j)
  · exact .refl
  · exact z.progress j
end Replay

namespace Price
open Directed.Budget
variable {Paid : T A → Nat → Prop} {Weight : T A → Nat → Prop} {K : Nat}

def Travels (Paid : T A → Nat → Prop) : Prop :=
  ∀ {m n : T A} {q : Nat}, Paid m q → Par m n → ∃ v, Red n v ∧ Paid v (q+1)

theorem moves (step : Travels Paid) {q j : Nat} (c : Paid m q) (h : Rounds j m n) :
    ∃ v, Red n v ∧ Paid v (q+j) := by
  induction j generalizing m n q with
  | zero => cases h; exact ⟨_,.refl,c⟩
  | succ i ih =>
    cases h with
    | more a b =>
      obtain ⟨w,d,e⟩ := step c a
      obtain ⟨v,f,g⟩ := rectangle b d
      obtain ⟨u,l,p⟩ := ih e f
      exact ⟨u,g.trans l,by rw [show q+(i+1) = q+1+i by omega]; exact p⟩

def Least (Paid Weight : T A → Nat → Prop) (r m : T A) (p q : Nat) :=
  Weight r p ∧ Red r m ∧ Paid m q ∧
  ∀ s n j k, Weight s j → Red s n → Paid n k → q+p ≤ k+j

theorem minimum {p q : Nat} (a : Weight m p) (r : Red m n) (c : Paid n q) :
    ∃ x y i j, Least Paid Weight x y i j := by
  suffices ∀ b : Nat, ∀ m n p q, q+p ≤ b → Weight m p → Red m n → Paid n q →
      ∃ x y i j, Least Paid Weight x y i j from this _ m n p q (Nat.le_refl _) a r c
  intro b
  induction b with
  | zero =>
    intro m n p q l h w k
    exact ⟨_,_,_,_,h,w,k,fun _ _ _ _ _ _ _ => by omega⟩
  | succ b ih =>
    intro m n p q l h w k
    by_cases ex : ∃ s z v u, u+v ≤ b ∧ Weight s v ∧ Red s z ∧ Paid z u
    · obtain ⟨s,z,v,u,g,e,d,f⟩ := ex
      exact ih _ _ _ _ g e d f
    refine ⟨_,_,_,_,h,w,k,?_⟩
    intro s n j u x y z
    have d : ¬u+j ≤ b := fun t => ex ⟨_,_,_,_,t,x,y,z⟩
    omega

-- Each certificate pays for all live choices. j can be any depth.
theorem weighted (step : Travels Paid) {r y z : T A} {p q u j i v : Nat}
    (minim : Least Paid Weight r m p q) (child : Paid y u) (cost : u + j*K ≤ q)
    (tag : Weight z v) (link : Compare i y z) : j*K + p ≤ i + v := by
  obtain ⟨_,b,a⟩ := link
  obtain ⟨_,d,f⟩ := moves (Paid := Paid) step child b
  have h := minim.2.2.2 _ _ _ _ tag (a.trans d) f
  omega

theorem againstOld (step : Travels Paid) {r y z w : T A} {p q u j i v : Nat}
    (minim : Least Paid Weight r m p q) (child : Paid y u) (cost : u + j*K ≤ q)
    (old : Compare v z r) (later : Red z w) (link : Compare i y w) : j*K ≤ i + v := by
  have h := weighted (Paid := Paid) step minim child cost minim.1 (link.right (old.left later))
  omega
end Price

#print axioms Words.Part.fill
#print axioms Words.fullDecode
#print axioms Words.larger
#print axioms Words.fullMeet
#print axioms Cycles.inject
#print axioms Cycles.reverse
#print axioms Cycles.image
#print axioms Cycles.samePeriods
#print axioms Replay.supplied
#print axioms Replay.one
#print axioms Replay.replay
#print axioms Price.moves
#print axioms Price.minimum
#print axioms Price.weighted
#print axioms Price.againstOld
end Carried
""")
