import FrontierResearch.EnumData
import FrontierResearch.Scripts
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

/-- If all complete histories meet a fixed point, disjoint histories
    do give different fixed classes. This premise is not automatic. -/
def AllEnd (F : Closed) :=
  ∀ x : Nat → Closed, Back F x → ∃ Z, Fixed F Z ∧ Meet F (x 0) Z

theorem fixedFromFamily (h : Family F Q) (a : AllEnd F) : Infinite F := by
  obtain ⟨x,b,_,d⟩ := h
  let z := fun i => Classical.choose (a (x i) (b i))
  have t (i : Nat) : Fixed F (z i) ∧ Meet F (x i 0) (z i) :=
    Classical.choose_spec (a (x i) (b i))
  exact ⟨z,fun i => (t i).1,fun i j e =>
    d i j ((t i).2.trans ((meets e F).trans (t j).2.symm))⟩

theorem noRepeatOutside (u : Injective.OneToOne F) (d : ∀ X, ¬ Beta (F ·ₗ X) B) :
    ¬ Repeats F B := by
  rintro ⟨m,n,e⟩
  rw [Nat.add_comm,itAdd] at e
  have cancel (k : Nat) {x y} (w : Beta (it F k x) (it F k y)) : Beta x y := by
    induction k with
    | zero => exact w
    | succ j ih => exact ih (u _ _ w)
  exact d (it F n B) (cancel m e).symm

/-- No encoded output is Ω. One side can only be an abstraction after
    unfolding, the other can only be the original application. -/
theorem outsideLift (C F X : Closed) : ¬ Beta (Injective.lift C F ·ₗ X) Factor.omegaTerm := by
  intro e
  obtain ⟨t,r,s⟩ := churchRosser.mp ((Injective.unfoldLift C F X).symm.trans e)
  have forms {m : T (Option Empty)} {y} (h : Red (lam m) y) : ∃ b, y = lam b := by
    generalize d : lam m = w at h
    induction h generalizing m with
    | refl => exact ⟨_,d.symm⟩
    | step a _ ih =>
      cases d
      cases a with
      | lam g => exact ih rfl
  obtain ⟨b,m⟩ := forms r
  rw [Factor.omegaControl.2.1 _ s] at m
  cases m

theorem constantNoFamily (A : Closed) : ¬ Family (const A) Q := by
  rintro ⟨x,_,_,d⟩
  cases d 0 1 ⟨1,1,(constApply _ _).trans (constApply _ _).symm⟩

theorem identityEnds : AllEnd ident :=
  fun x _ => ⟨x 0,identFixed _,meets .refl _⟩

/-- A finite certificate compares two terms. No runtime equality decision
    about an entire class is required. -/
structure Compare where
  verify : D → D
  build : Build verify
  correct : ∀ X Y : Closed,
    Beta X Y ↔ ∃ s, verify (p (p (syntaxOf X) (syntaxOf Y)) s) = z

/-- A witness supplies two exponents and a conversion. -/
theorem meetSearch (C : Compare) (F Y : Closed) : Search (fun X => Meet F X Y) := by
  let f := syntaxOf F
  let check := fun x s => C.verify (p (p
    (power f (l (l s)) x) (power f (r (l s)) (syntaxOf Y))) (r s))
  refine ⟨check,C.build.after (.pair (.pair
    ((powerBuild f).two (.left (.left (.right .input))) (.left .input))
    ((powerBuild f).two (.right (.left (.right .input))) (.fixed _)))
    (.right (.right .input))),?_⟩
  intro X
  constructor
  · rintro ⟨i,j,e⟩
    obtain ⟨t,b⟩ := (C.correct _ _).mp e
    exact ⟨p (p (unary i) (unary j)) t,by
      simp only [check,l,r,f,powerCode,depthUnary]; exact b⟩
  · rintro ⟨s,b⟩
    simp only [check,f,powerCode] at b
    exact ⟨_,_,(C.correct _ _).mpr ⟨_,b⟩⟩

theorem repeatSearch (C : Compare) (F : Closed) : Search (Repeats F) := by
  let f := syntaxOf F
  let check := fun x s =>
    let y := power f (l (l s)) x
    C.verify (p (p y (power f (ns (r (l s))) y)) (r s))
  have y : Build (fun d => power f (l (l (r d))) (l d)) :=
    (powerBuild f).two (.left (.left (.right .input))) (.left .input)
  refine ⟨check,C.build.after (.pair (.pair y
    ((powerBuild f).two (.pair (.fixed _) (.right (.left (.right .input)))) y))
    (.right (.right .input))),?_⟩
  intro X
  constructor
  · rintro ⟨i,j,e⟩
    rw [itAdd] at e
    obtain ⟨t,b⟩ := (C.correct _ _).mp e
    refine ⟨p (p (unary i) (unary j)) t,?_⟩
    simp only [check,l,r,f,powerCode,depthUnary,ns,depth]
    exact b
  · rintro ⟨s,b⟩
    simp only [check,f,powerCode,ns,depth] at b
    refine ⟨depth (l (l s)),depth (r (l s)),?_⟩
    rw [itAdd]
    exact (C.correct _ _).mpr ⟨r s,b⟩

def Ends (F X : Closed) := ∃ Z, Fixed F Z ∧ Meet F X Z

theorem endsIff (F X : Closed) : Ends F X ↔ ∃ i, Fixed F (it F i X) := by
  constructor
  · rintro ⟨Z,h,i,j,u⟩
    have e := u.trans (Tail.fixedIter h j)
    exact ⟨i,(Beta.app .refl e).trans (h.trans e.symm)⟩
  rintro ⟨i,h⟩
  exact ⟨_,h,Meet.iter F X i⟩

theorem endsSearch (C : Compare) (F : Closed) : Search (Ends F) := by
  let f := syntaxOf F
  let check := fun x s =>
    let y := power f (l s) x
    C.verify (p (p (p f y) y) (r s))
  have y : Build (fun d => power f (l (r d)) (l d)) :=
    (powerBuild f).two (.left (.right .input)) (.left .input)
  refine ⟨check,C.build.after (.pair (.pair (.pair (.fixed _) y) y) (.right (.right .input))),?_⟩
  intro X
  rw [endsIff]
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨t,b⟩ := (C.correct _ _).mp e
    exact ⟨p (unary i) t,by simp only [check,l,r,f,powerCode,depthUnary]; exact b⟩
  · rintro ⟨s,b⟩
    simp only [check,f,powerCode] at b
    exact ⟨depth (l s),(C.correct _ _).mpr ⟨r s,b⟩⟩

theorem safeEnds (d : ¬ Ends F B) : Safe F B (Ends F) := by
  rintro n X e ⟨Z,h,g⟩
  exact d ⟨Z,h,((Meet.iter F B n).trans (meets e.symm F)).trans g⟩

section WithSearch
variable (L : Listing) (C : Compare)
include L C

theorem fromTwo (a : Fixed F A) (b : Fixed F B) (d : ¬ Beta A B) :
    Family F (fun X => Meet F X A) :=
  families L (meetSearch C F) (meetSearch C F A)
    (safeOther (B := B) (fun e => d (meetFixed a b e.symm))) (A := A) (fun _ => id)

theorem wheneverSettled (h : AllEnd F) : Unique F ∨ Infinite F := by
  by_cases u : Unique F
  · exact .inl u
  right
  apply Classical.byContradiction
  intro d
  apply u
  refine ⟨point F,pointFixed _,fun X w => ?_⟩
  exact Classical.byContradiction (fun ne =>
    d (fixedFromFamily (fromTwo L C w (pointFixed F) ne) h))

theorem finiteCase (a : ¬ Unique F) (b : ¬ Infinite F) : Family F (Ends F) := by
  have e : ∃ X, ¬ Ends F X := by
    apply Classical.byContradiction
    intro d
    have h : AllEnd F := fun x _ => Classical.byContradiction fun u => d ⟨x 0,u⟩
    exact (wheneverSettled L C h).elim a b
  obtain ⟨B,w⟩ := e
  exact families L (meetSearch C F) (endsSearch C F) (safeEnds w)
    (A := point F) (fun _ t => ⟨_,pointFixed F,t⟩)

theorem fromRay (h : ¬ Repeats F B) : Family F (Repeats F) :=
  families L (meetSearch C F) (repeatSearch C F) (safeRepeat h)
    (A := point F) (fun _ => repeatsOfMeet (pointFixed F))

end WithSearch

/-- A cycle need not end at a fixed point. -/
theorem swapControl : ∃ X, Repeats Injective.swap X ∧ ¬ Ends Injective.swap X := by
  obtain ⟨X,e,d⟩ := Injective.twoCycle
  refine ⟨X,⟨0,1,e.symm⟩,?_⟩
  intro b
  obtain ⟨k,h⟩ := (endsIff _ _).mp b
  have p := Injective.times (m := 2) e k
  rw [Nat.two_mul,itAdd] at p
  have g := (Tail.fixedIter h k).symm.trans p
  exact d ((Beta.app .refl g.symm).trans (h.trans g))

/-- Conditional only in this example, as in C010. A constant downstairs
    has a unique periodic class even after passing to the injective lift. -/
theorem onlyPeriod {C : Closed} (r : Injective.Realizes C) (Z : Closed) :
    ∃ X, Fixed (Injective.lift C (const Z)) X ∧
      ∀ Y, Injective.Periodic (Injective.lift C (const Z)) Y → Beta Y X := by
  obtain ⟨x,e,_,u⟩ := Injective.liftPeriod (n := 0) r (constApply Z Z)
  refine ⟨x,e,?_⟩
  rintro Y ⟨i,h⟩
  apply u Y ⟨i,h⟩
  exact (Injective.forth h).symm.trans (constApply Z _)

/-! Discharge both search interfaces. Each equality certificate consists of
    two scripts ending at the very same coded term. -/
def listing : Listing where
  advance := EnumData.nextWord
  nextBuild := EnumData.nextBuild
  decode := EnumData.decode
  decodeBuild := EnumData.decodeBuild
  word := EnumData.word
  start := rfl
  step _ := rfl
  covers := EnumData.covers

def comparison : Compare where
  verify d := EnumData.eqD (Scripts.run (l (r d)) (l (l d)))
    (Scripts.run (r (r d)) (r (l d)))
  build := EnumData.eqBuild.two
    (Scripts.runBuild.two (.left (.right .input)) (.left (.left .input)))
    (Scripts.runBuild.two (.right (.right .input)) (.right (.left .input)))
  correct := by
    intro X Y
    constructor
    · intro b
      obtain ⟨Z,u,v⟩ := churchRosser.mp b
      obtain ⟨s,h⟩ := Scripts.runComplete u
      obtain ⟨t,j⟩ := Scripts.runComplete v
      exact ⟨p s t,(EnumData.eq_ok _ _).mpr (h.trans j.symm)⟩
    · rintro ⟨s,e⟩
      obtain ⟨M,u,h⟩ := Scripts.runSound (l s) X
      obtain ⟨N,v,j⟩ := Scripts.runSound (r s) Y
      have eq := syntaxInj (h.symm.trans (((EnumData.eq_ok _ _).mp e).trans j))
      subst N
      exact churchRosser.mpr ⟨_,u,v⟩

/-! Theorems for closed β. No assumptions about search or coding. -/
theorem twoFixed (a : Fixed F A) (b : Fixed F B) (d : ¬ Beta A B) :
    Family F (fun X => Meet F X A) :=
  fromTwo listing comparison a b d

theorem criterion (h : AllEnd F) : Unique F ∨ Infinite F :=
  wheneverSettled listing comparison h

theorem necessary (a : ¬ Unique F) (b : ¬ Infinite F) : Family F (Ends F) :=
  finiteCase listing comparison a b

theorem wandering (d : ¬ Repeats F B) : Family F (Repeats F) :=
  fromRay listing comparison d

theorem properInjection (u : Injective.OneToOne F) (d : ∀ X, ¬ Beta (F ·ₗ X) B) :
    Family F (Repeats F) := wandering (noRepeatOutside u d)

theorem liftControl {C : Closed} (r : Injective.Realizes C) (Z : Closed) :
    let H := Injective.lift C (const Z)
    (∃ X, Fixed H X ∧ ∀ Y, Injective.Periodic H Y → Beta Y X) ∧ Family H (Repeats H) :=
  ⟨onlyPeriod r Z,properInjection (Injective.injective r _) (outsideLift _ _)⟩

theorem identityControl : Family ident (fun X => Meet ident X ident) :=
  twoFixed (identFixed ident) (identFixed (witness 1)) (fun e => by
    cases witnessDistinct 0 1 e)

end FrontierResearch.Histories
