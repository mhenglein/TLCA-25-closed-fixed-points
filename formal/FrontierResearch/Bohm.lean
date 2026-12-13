import FrontierResearch.BohmSeed

/-! If two closed solutions admit different finite observations,
    there are infinitely many closed fixed classes. -/
namespace FrontierResearch.Bohm
open T Factor BohmView BohmSeed
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {m n : T A} {e : Program} {i j : Nat}

theorem betaSub {s t : A → T B} (a : ∀ x, Beta (s x) (t x)) (m : T A) :
    Beta (sub s m) (sub t m) := by
  induction m generalizing B with
  | var x => exact a x
  | app _ _ l r => exact .app (l a) (r a)
  | lam _ ih =>
    apply Beta.lam
    apply ih
    intro x
    cases x with
    | none => exact .refl
    | some u => exact weaken (a u) some

theorem subFill (s : A → T B) (m n : T A) (t : T Bool) :
    sub s (sub (fill m n) t) = sub (fill (sub s m) (sub s n)) t := by
  rw [subSub]
  have h : (fun x => sub s (fill m n x)) = fill (sub s m) (sub s n) := by
    funext x; cases x <;> rfl
  rw [h]

theorem betaFill {p q : T A} (a : Beta m n) (b : Beta p q) (t : T Bool) :
    Beta (sub (fill m p) t) (sub (fill n q) t) := by
  apply betaSub
  intro x
  cases x with
  | false => exact a
  | true => exact b

/-- Cut the remaining recursion off at K z after k layers. -/
def nest (e : Program) (i : Nat) (z : T A) : Nat → T A
  | 0 => const z
  | k+1 => layer e i (nest e i z k)

theorem nestSub (e : Program) (i k : Nat) (z : T A) (s : A → T B) :
    sub s (nest e i z k) = nest e i (sub s z) k := by
  induction k with
  | zero => rw [nest,const,sub,shift]; rfl
  | succ k ih => rw [nest,layerSub,ih]; rfl

theorem nestFixed {X : Closed} (h : Fixed (later e) X) (i k : Nat) :
    Beta (nest e i X k) (const X) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    exact (constCongr (emitCongr e (.app ih (.refl (m := tag i))))).trans (fixedLayer h i).symm

theorem nestChain (e : Program) (i : Nat) (z : T A) {k N : Nat} (h : k ≤ N) :
    Chain e i id (fun d => nest e i z (N-d)) k := by
  intro d p
  change Beta (nest e i z (N-d)) (layer e i (nest e i z (N-(d+1))))
  have w : N-d = (N-(d+1))+1 := by omega
  rw [w,nest]
  exact .refl

theorem trackSub {D : Type} {f : A → B} {g : Nat → B} {s : D → T A} {t : D → T B}
    (h : ∀ x, Track e i f g (s x) (t x)) (m : T D) :
    Track e i f g (sub s m) (sub t m) := by
  induction m generalizing A B with
  | var x => exact h x
  | app _ _ ih jh => exact .ap (ih h) (jh h)
  | lam _ ih =>
    apply Track.abs
    apply ih
    intro x
    cases x with
    | none => exact .sym _
    | some u => exact (h u).rename (u := some) (v := some) (fun _ => rfl) (fun _ => rfl)

def closedIn (m : Closed) : T A := ren Empty.elim m

theorem closedSub (m : Closed) (s : A → T B) :
    sub s (closedIn m) = closedIn m := by
  rw [closedIn,subRen,closedIn,renAsSub]
  have eq : (fun x : Empty => s (Empty.elim x)) = (fun x => var (Empty.elim x)) := by
    funext x; cases x
  rw [eq]

theorem closedSelf (m : Closed) : (closedIn m : Closed) = m := by
  rw [closedIn,renAsSub]
  have e : (fun x : Empty => var (Empty.elim x)) = @var Empty := by funext x; cases x
  rw [e,subId]

theorem nestLift {X : Closed} (h : Fixed (later e) X) (i N : Nat) :
    Beta (nest e i (closedIn X : T A) N) (closedIn (const X)) := by
  have w := weaken (nestFixed h i N) (Empty.elim : Empty → A)
  rw [renAsSub,nestSub,← renAsSub] at w
  exact w

variable {X Y : Closed} {t : T Bool} {v : View Empty}

theorem cutRight (h : Reads (sub (fill X (seed e j)) t) v) :
    ∃ k, ∀ N, k ≤ N → ∀ z : T Bool,
      Observes Empty.elim (sub (fill (closedIn X) (nest e j z N)) t) v := by
  have u : Track e j Empty.elim id (sub (fill X (seed e j)) t)
      (sub (fill (closedIn X) (var 0)) t) := by
    apply trackSub
    intro a
    cases a with
    | false => exact Track.plain X
    | true => exact .token 0
  obtain ⟨k,b⟩ := u.transfer h
  refine ⟨k,?_⟩
  intro N hN z
  have a := b _ (nestChain e j z hN)
  rw [subFill,closedSub,sub,Nat.sub_zero] at a
  exact a

theorem cutLeft (h : Reads (sub (fill (seed e i) X) t) v) :
    ∃ k, ∀ N, k ≤ N → ∀ z : T Bool,
      Observes Empty.elim (sub (fill (nest e i z N) (closedIn X)) t) v := by
  have u : Track e i Empty.elim id (sub (fill (seed e i) X) t)
      (sub (fill (var 0) (closedIn X)) t) := by
    apply trackSub
    intro a
    cases a with
    | false => exact .token 0
    | true => exact Track.plain X
  obtain ⟨k,b⟩ := u.transfer h
  refine ⟨k,?_⟩
  intro N hN z
  have a := b _ (nestChain e i z hN)
  rw [subFill,closedSub,sub,Nat.sub_zero] at a
  exact a

def cut (e : Program) (i j N : Nat) (t : T Bool) :=
  sub (fill (nest e i (var false) N) (nest e j (var true) N)) t

theorem cutSub (e : Program) (i j N : Nat) (t : T Bool) (x y : T A) :
    sub (fill x y) (cut e i j N t) =
      sub (fill (nest e i x N) (nest e j y N)) t := by
  rw [cut,subFill,nestSub,nestSub]; rfl

def Recovers (e : Program) (i j : Nat) (t : T Bool) : Prop :=
  ∀ Z, Fixed (later e) Z →
    Beta (sub (fill (const Z) (seed e j)) t) Z ∧
    Beta (sub (fill (seed e i) (const Z)) t) Z

theorem openCut (h : Recovers e i j t) (hx : Fixed (later e) X) (a : Reads X v) :
    ∃ N, Observes Empty.elim (cut e i j N t) v := by
  obtain ⟨u,w⟩ := h X hx
  obtain ⟨k,p⟩ := cutRight (Observes.beta a u.symm)
  obtain ⟨l,q⟩ := cutLeft (Observes.beta a w.symm)
  let N := max k l
  have left : Mask false (cut e i j N t)
      (sub (fill (closedIn X) (var true)) (cut e i j N t)) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have right : Mask true (cut e i j N t)
      (sub (fill (var false) (closedIn X)) (cut e i j N t)) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  refine ⟨N,twoAxes left right ?_ ?_ (by decide) (fun x => nomatch x) (fun x => nomatch x)⟩
  · rw [cutSub]
    exact (p N (Nat.le_max_left ..) (var true)).beta
      (betaFill (nestLift hx i N).symm .refl _)
  · rw [cutSub]
    exact (q N (Nat.le_max_right ..) (var false)).beta
      (betaFill .refl (nestLift hx j N).symm _)

theorem recoverCut (h : Recovers e i j t) (hy : Fixed (later e) Y) (N : Nat) :
    Beta (sub (fill Y (loop e j)) (cut e i j N t)) Y := by
  rw [cutSub]
  exact (betaFill (nestFixed hy i N)
    ((nestFixed (loopFixed e j) j N).trans (seedConst e j).symm) t).trans (h Y hy).1

theorem observeOther (h : Recovers e i j t) (hx : Fixed (later e) X)
    (hy : Fixed (later e) Y) (a : Reads X v) : Reads Y v := by
  obtain ⟨N,d⟩ := openCut h hx a
  exact (d.instantiate (s := fill Y (loop e j)) (g := id)
    (fun x => nomatch x)).beta (recoverCut h hy N)

/-- A collision forces every pair of fixed points to agree on all finite views. -/
theorem collisionViews (eq : Beta (loop e i) (loop e j)) (ne : i ≠ j)
    (hx : Fixed (later e) X) (hy : Fixed (later e) Y) : SameViews X Y := by
  obtain ⟨t,h⟩ := collision eq ne
  exact fun _ => ⟨observeOther h hx hy, observeOther h hy hx⟩

theorem distinctViewsLater (hx : Fixed (later e) X) (hy : Fixed (later e) Y)
    (ne : ¬ SameViews X Y) : Infinite (later e) := by
  refine ⟨loop e,loopFixed e,?_⟩
  intro i j h
  by_cases a : i = j
  · exact a
  · exact (ne (collisionViews h a hx hy)).elim

/-! ## Transport a finite observation across the encoding in C003. -/
def vmap {A B : Type} (f : A → B) : View A → View B
  | .hole => .hole
  | .sym x => .sym (f x)
  | .ap l r => .ap (vmap f l) (vmap f r)
  | .abs b => .abs (vmap (Option.map f) b)

theorem exposedMap (v : View A) (f : A → B) : Exposed (vmap f v) ↔ Exposed v := by
  induction v generalizing B with
  | hole | abs => constructor <;> intro h <;> cases h
  | sym => exact ⟨fun _ => .sym _,fun _ => .sym _⟩
  | ap _ _ ih _ =>
    constructor
    · intro h; cases h with | ap a => exact .ap ((ih f).mp a)
    · intro h; cases h with | ap a => exact .ap ((ih f).mpr a)

theorem seeMap (v : View A) (f : A → B) (m : T B) :
    See none id m (vmap f v) ↔ See none f m v := by
  induction v generalizing B with
  | hole => exact ⟨fun _ => .skip,fun _ => .skip⟩
  | sym => constructor <;> intro h <;> cases h <;> exact .sym
  | ap _ _ ih jh =>
    constructor
    · intro h
      cases h with
      | ap d l r => exact .ap ((exposedMap _ f).mp d) ((ih _ _).mp l) ((jh _ _).mp r)
    · intro h
      cases h with
      | ap d l r => exact .ap ((exposedMap _ f).mpr d) ((ih _ _).mpr l) ((jh _ _).mpr r)
  | abs _ ih =>
    have eq : Option.map (@id B) = id := by funext i; cases i <;> rfl
    constructor
    · intro h
      cases h with
      | abs b =>
        rw [eq] at b
        exact .abs ((ih _ _).mp b)
    · intro h
      cases h with
      | abs b =>
        apply See.abs
        rw [eq]
        exact (ih _ _).mpr b

def packedView (v : View Empty) : View Empty :=
  .abs (.ap (.sym none) (vmap some v))

theorem packedReads (X : Closed) (v : View Empty) :
    Reads (pack X) (packedView v) ↔ Reads X v := by
  constructor
  · rintro ⟨_,r,h⟩
    cases h with
    | abs b =>
      have eq : Option.map (@id Empty) = id := by funext i; cases i <;> rfl
      rw [eq] at b
      cases b with
      | @ap _ _ _ _ _ z _ _ _ l a =>
        cases l
        have h1 := ((seeMap v some z).mp a).instantiate (s := plug ident) (g := id)
          (fun x => nomatch x)
        have h2 : Beta (pack X ·ₗ ident) X := by
          apply Beta.trans Beta.root
          rw [sub,cancel]
          exact .root
        have h3 : Beta (pack X ·ₗ ident) (sub (plug ident) z) :=
          (Beta.app r.sound .refl).trans (Beta.root.trans Beta.root)
        exact Observes.beta ⟨_,.refl,h1⟩ (h3.symm.trans h2)
  · rintro ⟨z,r,h⟩
    have a : See none some (ren some z) v := by
      rw [renAsSub]
      exact h.instantiate (fun _ => rfl)
    have b : Red (pack X) (pack z) :=
      .lam (.app .refl (r.map (fun d => d.rename some)))
    refine ⟨_,b, .abs ?_⟩
    have eq : Option.map (@id Empty) = id := by funext i; cases i <;> rfl
    rw [eq]
    exact .ap (.sym _) .sym ((seeMap _ _ _).mpr a)

variable {F : Closed}

/-- A difference of finite observations suffices for pairwise separation. -/
theorem distinctViews (hx : Fixed F X) (hy : Fixed F Y) (ne : ¬ SameViews X Y) :
    Infinite F := by
  apply infiniteBack
  apply distinctViewsLater (packFixed hx) (packFixed hy)
  intro h
  apply ne
  intro v
  rw [← packedReads X,← packedReads Y]
  exact h _

/-- The normal-point theorem of Intrigila and Biasone. -/
theorem normalPoint (hx : Fixed F X) (n : normal X = true) : Unique F ∨ Infinite F := by
  by_cases many : Infinite F
  · exact .inr many
  left
  refine ⟨X,hx,?_⟩
  intro Y hy
  apply normalDetermines _ n
  by_cases s : SameViews Y X
  · exact s
  · exact (many (distinctViews hy hx s)).elim

theorem normalizablePoint (hx : Fixed F X) (h : Beta X Y) (n : normal Y = true) :
    Unique F ∨ Infinite F :=
  normalPoint ((Beta.app .refl h.symm).trans (hx.trans h)) n

/-! ## Boundary checks. -/
theorem omegaRigid : Rigid omegaTerm := fun h => omegaControl.2.1 _ (.step h .refl)

theorem omegaOnlyHole {v : View Empty} (a : Reads omegaTerm v) : v = .hole := by
  obtain ⟨_,r,h⟩ := a
  rw [omegaRigid.eq r] at h
  cases h with
  | skip => rfl
  | ap e l _ =>
    obtain ⟨_,d⟩ := l.headed e
    cases d

/-- An abstraction over a divergent body is visible. Neither term has
    a head normal form. The identity fixes both. -/
theorem visibleBinder : ¬ SameViews omegaTerm (const omegaTerm) := by
  intro h
  have a : Reads (const omegaTerm) (.abs .hole) := ⟨_,.refl,.abs .skip⟩
  cases omegaOnlyHole ((h _).mpr a)

theorem useVisibleBinder : Infinite ident :=
  distinctViews (identFixed _) (identFixed _) visibleBinder

theorem omegaAppRigid : Rigid (omegaTerm ·ₗ omegaTerm) := by
  intro _ h
  cases h with
  | app a b => rw [omegaRigid a,omegaRigid b]

theorem omegaAppOnlyHole {v : View Empty} (a : Reads (omegaTerm ·ₗ omegaTerm) v) :
    v = .hole := by
  obtain ⟨_,r,h⟩ := a
  rw [omegaAppRigid.eq r] at h
  cases h with
  | skip => rfl
  | ap e l _ =>
    obtain ⟨x,_⟩ := l.headed e
    exact nomatch x

/-- Finite observations cannot replace β-conversion in the question. -/
theorem sameViewsNotBeta :
    Fixed ident omegaTerm ∧ Fixed ident (omegaTerm ·ₗ omegaTerm) ∧
    SameViews omegaTerm (omegaTerm ·ₗ omegaTerm) ∧ ¬ Beta omegaTerm (omegaTerm ·ₗ omegaTerm) := by
  refine ⟨identFixed _,identFixed _,?_,?_⟩
  · intro v
    constructor
    · intro h; rw [omegaOnlyHole h]; exact ⟨_,.refl,.skip⟩
    · intro h; rw [omegaAppOnlyHole h]; exact ⟨_,.refl,.skip⟩
  · intro h
    have e := rigidBeta omegaRigid omegaAppRigid h
    cases (T.app.inj e).1

end FrontierResearch.Bohm
