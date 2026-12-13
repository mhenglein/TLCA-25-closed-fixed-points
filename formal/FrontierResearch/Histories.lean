import FrontierResearch.Data
import FrontierResearch.Tail

/-! Orbit components, using closed β alone.
    A search may run forever. Each individual test is a finite computation. -/
namespace FrontierResearch.Histories
open T Data D
open Injective (it itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
variable {F A B X Y Z : Closed} {P Q : Closed → Prop}

def Meet (F X Y : Closed) := ∃ i j, Beta (it F i X) (it F j Y)
def Repeats (F X : Closed) := ∃ i j, Beta (it F i X) (it F (i+(j+1)) X)
def Back (F : Closed) (x : Nat → Closed) := ∀ k, Beta (F ·ₗ x (k+1)) (x k)

theorem meets (e : Beta X Y) (F : Closed) : Meet F X Y := ⟨0,0,e⟩

theorem Meet.symm (h : Meet F X Y) : Meet F Y X := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem Meet.trans (h : Meet F X Y) (g : Meet F Y Z) : Meet F X Z := by
  obtain ⟨i,j,u⟩ := h
  obtain ⟨k,m,v⟩ := g
  refine ⟨i+k,m+j,?_⟩
  rw [itAdd,itAdd]
  apply Beta.trans (itCongr .refl k u)
  rw [← itAdd, Nat.add_comm j k, itAdd]
  exact itCongr .refl j v

theorem Meet.iter (F X : Closed) (n : Nat) : Meet F X (it F n X) := ⟨n,0,.refl⟩

theorem meetFixed (a : Fixed F A) (b : Fixed F B) (e : Meet F A B) : Beta A B := by
  obtain ⟨i,j,u⟩ := e
  exact (Tail.fixedIter a i).symm.trans (u.trans (Tail.fixedIter b j))

theorem Repeats.back (h : Repeats F Y) (n : Nat) (e : Beta Y (it F n X)) :
    Repeats F X := by
  obtain ⟨i,j,g⟩ := h
  refine ⟨n+i,j,?_⟩
  rw [Nat.add_assoc, itAdd, itAdd F n (i+(j+1))]
  exact (itCongr .refl i e).symm.trans (g.trans (itCongr .refl _ e))

theorem repeatsOfMeet (a : Fixed F A) (h : Meet F X A) : Repeats F X := by
  obtain ⟨i,j,u⟩ := h
  have b := u.trans (Tail.fixedIter a j)
  exact ⟨i,0,b.trans (a.symm.trans (.app .refl b.symm))⟩

theorem Back.history {x : Nat → Closed} (h : Back F x) (i j : Nat) :
    Beta (it F j (x (i+j))) (x i) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    rw [Nat.add_succ i j, Nat.add_comm j 1, itAdd F 1]
    exact (itCongr .refl j (h (i+j))).trans ih

theorem Back.twice {x : Nat → Closed} (h : Back F x) (i : Nat) :
    Tail.twiceDeep F (x i) :=
  fun n => ⟨x (i+n),h.history i n,fun m => ⟨_,h.history (i+n) m⟩⟩

/-- One finite tree is enough to witness a positive answer. -/
def Search (P : Closed → Prop) := ∃ f : D → D → D,
  Build (pack2 f) ∧ ∀ X, P X ↔ ∃ s, f (syntaxOf X) s = z

theorem emptySearch : Search (fun _ => False) := by
  refine ⟨fun _ _ => p z z,.fixed _,fun _ => ⟨False.elim,?_⟩⟩
  rintro ⟨_,h⟩; cases h

theorem Search.union (u : Search P) (v : Search Q) : Search (fun X => P X ∨ Q X) := by
  obtain ⟨f,b,h⟩ := u
  obtain ⟨g,c,j⟩ := v
  refine ⟨fun x s => pick (f x s) z (g x s),.casesD b (.fixed _) c,?_⟩
  intro X
  dsimp only
  rw [h,j]
  constructor
  · rintro (⟨s,e⟩ | ⟨s,e⟩)
    · exact ⟨s,by rw [e]; rfl⟩
    · exact ⟨s,by rw [e]; cases f (syntaxOf X) s <;> rfl⟩
  · rintro ⟨s,e⟩
    cases a : f (syntaxOf X) s with
    | z => exact .inl ⟨s,a⟩
    | p _ _ => rw [a] at e; exact .inr ⟨s,e⟩

/-- A test is safe for a fallback if even a late switch prevents
    the hit that caused it, on every representative of the initial value. -/
def Safe (F A : Closed) (P : Closed → Prop) :=
  ∀ n X, Beta X (it F n A) → ¬ P X

/-- A complete enumeration of finite certificates. -/
structure Listing where
  advance : D → D
  nextBuild : Build advance
  decode : D → D
  decodeBuild : Build decode
  word : Nat → D
  start : word 0 = z
  step : ∀ n, word (n+1) = advance (word n)
  covers : ∀ d, ∃ n, decode (word n) = d

theorem avoid (L : Listing) (p₀ : Search P) (q₀ : Search Q) (a : Safe F A P)
    (b : Safe F B Q) : ∃ x, Back F x ∧ ¬ P (x 0) ∧ ¬ Q (x 0) := by
  obtain ⟨f,hf,h⟩ := p₀
  obtain ⟨g,hg,k⟩ := q₀
  let u := fun t s => f t (L.decode s)
  let v := fun t s => g t (L.decode s)
  have u' : Build (pack2 u) := hf.two (.left .input) (L.decodeBuild.after (.right .input))
  have v' : Build (pack2 v) := hg.two (.left .input) (L.decodeBuild.after (.right .input))
  obtain ⟨x,e⟩ := diagonal F A B u' v' L.nextBuild L.word L.start L.step
  let X := x 0
  have one (i : Nat) (d : Beta X (it F i (x i))) :
      u (syntaxOf X) (L.word i) ≠ z ∧ v (syntaxOf X) (L.word i) ≠ z ∧
      Beta (F ·ₗ x (i+1)) (x i) := by
    have t := e i
    change Beta (x i) (action F A B _ (u (syntaxOf X) _) (v (syntaxOf X) _)) at t
    cases w : u (syntaxOf X) (L.word i) with
    | z =>
      rw [w] at t
      exact (a i X (d.trans (itCongr .refl i t)) ((h X).mpr ⟨_,w⟩)).elim
    | p _ _ =>
      rw [w] at t
      cases j : v (syntaxOf X) (L.word i) with
      | z =>
        rw [j] at t
        exact (b i X (d.trans (itCongr .refl i t)) ((k X).mpr ⟨_,j⟩)).elim
      | p _ _ =>
        rw [j] at t
        exact ⟨D.noConfusion, D.noConfusion, t.symm⟩
  have prefixEq (i : Nat) : Beta X (it F i (x i)) := by
    induction i with
    | zero => exact .refl
    | succ j ih =>
      rw [Nat.add_comm j 1, itAdd F 1, Nat.add_comm 1 j]
      exact ih.trans (itCongr .refl j (one j ih).2.2.symm)
  refine ⟨x,fun n => (one n (prefixEq n)).2.2,?_,?_⟩
  · intro bad
    obtain ⟨s,w⟩ := (h X).mp bad
    obtain ⟨n,rfl⟩ := L.covers s
    exact (one n (prefixEq n)).1 w
  · intro bad
    obtain ⟨s,w⟩ := (k X).mp bad
    obtain ⟨n,rfl⟩ := L.covers s
    exact (one n (prefixEq n)).2.1 w

def Family (F : Closed) (P : Closed → Prop) : Prop :=
  ∃ x : Nat → Nat → Closed,
    (∀ i, Back F (x i)) ∧ (∀ i, ¬ P (x i 0)) ∧
    ∀ i j, Meet F (x i 0) (x j 0) → i = j

/-- The exclusion list is stored as a single finite search.
    A must never be part of an excluded component. -/
structure Pool (F A : Closed) where
  used : Closed → Prop
  find : Search used
  safe : Safe F A used

theorem families (L : Listing) (s : ∀ Y, Search (fun X => Meet F X Y))
    (w : Search Q) (b : Safe F B Q) (a : ∀ X, Meet F X A → Q X) :
    Family F Q := by
  have step (C : Pool F A) := avoid L C.find w C.safe b
  let x := fun C => Classical.choose (step C)
  have ok (C : Pool F A) : Back F (x C) ∧ ¬ C.used (x C 0) ∧ ¬ Q (x C 0) :=
    Classical.choose_spec (step C)
  have free (C : Pool F A) : Safe F A (fun Y => Meet F Y (x C 0)) := by
    intro n Y e link
    exact (ok C).2.2 (a _ (link.symm.trans ((meets e F).trans (Meet.iter F A n).symm)))
  let more := fun C : Pool F A => Pool.mk (fun Y => C.used Y ∨ Meet F Y (x C 0))
    (C.find.union (s _)) (fun n Y e t => t.elim (C.safe n Y e) (free C n Y e))
  let pools : Nat → Pool F A := Nat.rec ⟨fun _ => False,emptySearch,fun _ _ _ => id⟩
    (fun _ C => more C)
  have keep (i j : Nat) (h : i < j) (Y) (u : Meet F Y (x (pools i) 0)) :
      (pools j).used Y := by
    induction j with
    | zero => cases h
    | succ j ih =>
      change (pools j).used Y ∨ Meet F Y (x (pools j) 0)
      by_cases v : i = j
      · subst j; exact .inr u
      exact .inl (ih (by omega))
  refine ⟨fun i => x (pools i),fun i => (ok _).1,fun i => (ok _).2.2,?_⟩
  intro i j h
  rcases Nat.lt_trichotomy i j with p | p | p
  · exact ((ok (pools j)).2.1 (keep i j p _ h.symm)).elim
  · exact p
  exact ((ok (pools i)).2.1 (keep j i p _ h)).elim

theorem safeOther (d : ¬ Meet F B A) : Safe F B (fun Y => Meet F Y A) :=
  fun n _ e h => d ((Meet.iter F B n).trans ((meets e.symm F).trans h))

theorem safeRepeat (d : ¬ Repeats F B) : Safe F B (Repeats F) :=
  fun n _ e h => d (h.back n e)

/-- Starting points in different components give disjoint whole paths. -/
theorem Back.meet {x : Nat → Closed} (h : Back F x) (i j : Nat) :
    Meet F (it F j (x i)) (x 0) := by
  have e := h.history 0 i
  rw [Nat.zero_add] at e
  exact (Meet.iter F _ j).symm.trans ⟨i,0,e⟩

theorem disjoint {x y : Nat → Closed} (a : Back F x) (b : Back F y)
    {i j m n : Nat} (e : Beta (it F i (x m)) (it F j (y n))) :
    Meet F (x 0) (y 0) :=
  (a.meet m i).symm.trans ((meets e F).trans (b.meet n j))

theorem distinctTimes (h : ¬ Repeats F X) {i j : Nat}
    (e : Beta (it F i X) (it F j X)) : i = j := by
  rcases Nat.lt_trichotomy i j with a | a | a
  · exact (h ⟨i,j-i-1,by rw [show i+(j-i-1+1) = j by omega]; exact e⟩).elim
  · exact a
  exact (h ⟨j,i-j-1,by rw [show j+(i-j-1+1) = i by omega]; exact e.symm⟩).elim

/-- The position i−m is written as a difference of naturals.
    Equality at different positions implies a forward repetition. -/
theorem Back.noRepeat {x : Nat → Closed} (a : Back F x) (d : ¬ Repeats F (x 0))
    {i j m n : Nat} (e : Beta (it F i (x m)) (it F j (x n))) : i+n = j+m := by
  have u := a.history 0 m
  have v := a.history 0 n
  rw [Nat.zero_add] at u v
  have t := itCongr (Beta.refl (m := F)) (m+n) e
  rw [← itAdd,← itAdd,show i+(m+n) = m+(i+n) by omega,
    show j+(m+n) = n+(j+m) by omega,itAdd F m (i+n),itAdd F n (j+m)] at t
  exact distinctTimes d ((itCongr .refl (i+n) u).symm.trans
    (t.trans (itCongr .refl (j+m) v)))

theorem allPositions (h : Family F (Repeats F)) :
    ∃ x : Nat → Nat → Closed, (∀ i, Back F (x i)) ∧
      ∀ a b i j m n, Beta (it F i (x a m)) (it F j (x b n)) → a = b ∧ i+n = j+m := by
  obtain ⟨x,f,g,d⟩ := h
  refine ⟨x,f,?_⟩
  intro a b i j m n e
  have u := d a b (disjoint (f a) (f b) e)
  subst b
  exact ⟨rfl,(f a).noRepeat (g a) e⟩

/-! Finite programs for powers and for composing proof searches. -/
def power (f : D) : D → D → D
  | z, x => x
  | p _ b, x => p f (power f b x)

def depth : D → Nat
  | z => 0
  | p _ b => depth b + 1

theorem depthUnary (k : Nat) : depth (unary k) = k := by
  induction k with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem powerBuild (f : D) : Build (pack2 (power f)) := by
  apply Build.tree _ r r (fun t => p f (r (r t)))
  · exact .input
  · exact .right .input
  · exact .right .input
  · exact .pair (.fixed _) (.right (.right .input))
  · intro _ _ _
    rfl

theorem powerCode (F X : Closed) (d : D) :
    power (syntaxOf F) d (syntaxOf X) = syntaxOf (it F (depth d) X) := by
  induction d with
  | z => rfl
  | p a b _ ih => rw [power,ih]; rfl

end FrontierResearch.Histories
