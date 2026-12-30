# Arity.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Supply
open Reset Reset.Word Reset.Tree DirectMeaning
def rs : Nat → List Bool
 | 0 => []
 | n+1 => false :: rs n

inductive Shot (s : Tree) : Nat → Tree → Prop
 | start {x : Tree} : Trace s x → Shot s 0 x
 | more {n : Nat} {b : Word} {f t : Tree} (a : Word) (x : Tree) :
     Shot s n (lam b f) → Trace (fire a b f x) t → Shot s (n+1) t
def Armed (s : Tree) (n : Nat) : Prop := ∃ b f, Shot s n (lam b f) ∧ ¬ Miss 0 f

variable {s : Tree} {z : Nat}
theorem advance {n : Nat} {x y : Tree} (a : Shot s n x) (t : Trace x y) :
    Shot s n y := by
  have comp {b c d : Tree} (l : Trace b c) (r : Trace c d) : Trace b d := by
    induction r with
    | refl => exact l
    | rename i j _ ih => exact .rename i j ih
    | supply v w i _ ih => exact .supply v w i ih
    | prefixWord w _ ih => exact .prefixWord w ih
    | inside _ q ih => exact .inside ih q
  cases a with
  | start h => exact .start (comp h t)
  | more a x l r => exact .more a x l (comp r t)

def GoodW (s : Tree) (z : Nat) (w : Word) :=
    ∀ n p, Via w (p ++ (true :: rs n)) z → Armed s n
def Acts (s : Tree) (z : Nat) (t : Tree) : Prop :=
    GoodW s z (root t) ∧ ∀ n, Via (root t) (rs n) z → Shot s n t
abbrev AllAct (s : Tree) (z : Nat) := AtNodes (Acts s z)

theorem atTop {t : Tree} (h : AllAct s z t) : Acts s z t := by
  cases t with
  | v => exact h
  | lam | app => exact h.1

theorem pair {a b : Word} (l : GoodW s z a) (r : GoodW s z b) :
    GoodW s z (cat a b) := fun n p h => Or.elim h (l n p) (r n p)

theorem passes {t u : Tree} (r : Trace t u) (h : Acts s z t) (eq : root u = root t) :
    Acts s z u := by
  unfold Acts;rw [eq]
  exact ⟨h.1,fun n v => advance (h.2 n v) r⟩

theorem raising (n d : Nat) {t : Tree} (h : AllAct s z t) :
    AllAct s z (lift n d t) := by
  have top (t : Tree) (d : Nat) (a : Acts s z t) :=
    passes (.rename n d (.refl t)) a (liftRoot n d t)
  induction t generalizing d with
  | v => exact top _ _ h
  | lam _ _ ih => exact ⟨top _ _ h.1,ih _ h.2⟩
  | app _ _ _ l r => exact ⟨top _ _ h.1,l _ h.2.1,r _ h.2.2⟩

theorem adding {t : Tree} {w : Word} (h : AllAct s z t) (g : GoodW s z w)
    (contrib : ∀ n, Via w (rs n) z → Shot s n (put w t)) :
    AllAct s z (put w t) := by
  have a := atTop h
  have step : Acts s z (put w t) := by
    unfold Acts; rw [putRoot]
    exact ⟨pair g a.1,fun n v => Or.elim v (contrib n)
      (fun r => advance (a.2 n r) (.prefixWord w (.refl _)))⟩
  cases t with
  | v => exact step
  | lam | app => exact ⟨step,h.2⟩

theorem inserting {x t : Tree} {b : Word} (d : Nat)
    (hx : AllAct s z x) (h : AllAct s z t)
    (use : ¬ Miss d t → GoodW s z (wrap true b)) :
    AllAct s z (sub x b d t) := by
  induction t generalizing d with
  | v w i =>
    have get (n : Nat) (p : Via w (rs n) z) :=
      advance (h.2 n p) (.supply x b d (.refl (v w i)))
    simp only [sub] at get ⊢
    split <;> rename_i eq
    · simp [eq] at get
      apply adding (raising d 0 hx) (pair h.1 (use (fun m => m eq)))
      intro n e
      rcases e with e | ⟨l,ee,_⟩
      · exact get n e
      · cases n <;> simp [rs] at ee
    · simp [eq] at get; exact ⟨h.1,get⟩
  | lam _ _ ih =>
    exact ⟨passes (.supply x b d (.refl _)) h.1 rfl,ih _ h.2 use⟩
  | app _ _ _ l r =>
    exact ⟨passes (.supply x b d (.refl _)) h.1 rfl,
      l _ h.2.1 (fun m => use (fun e => m e.1)),
      r _ h.2.2 (fun m => use (fun e => m e.2))⟩

theorem wrapGood {b : Word} {k : Bool} (wb : GoodW s z b)
    (top : k = true → ∀ n, Via b (rs n) z → Armed s n) :
    GoodW s z (wrap k b) := by
  rintro n p ⟨l,e,h⟩
  cases p with
  | nil => simp at e; exact top e.1 n (e.2.symm ▸ h)
  | cons i p => simp at e; exact wb n p (e.2.symm ▸ h)

theorem step {x y : Tree} (r : Reset.Red (fun _ => True) x y)
    (h : AllAct s z x) : AllAct s z y := by
  induction r with
  | beta a b f x _ =>
    have btop : Acts s z (lam b f) := h.2.1.1
    have old := inserting (b := b) 0 h.2.2 h.2.1.2
      (fun nf => wrapGood btop.1 (fun _ n h => ⟨b,f,btop.2 n h,nf⟩))
    apply adding old (pair h.1.1 (wrapGood btop.1 (by simp)))
    intro n p
    rcases p with p | ⟨l,e,hb⟩
    · exact advance (h.1.2 n p) (.inside (.refl _) (.beta _ _ _ _ trivial))
    · cases n with
      | zero => cases e
      | succ n =>
        simp [rs] at e
        exact .more a x (btop.2 n (e.symm ▸ hb)) (.refl _)
  | under a sr ih =>
    exact ⟨passes (.inside (.refl _) (.under a sr)) h.1 rfl,ih h.2⟩
  | left a t sr ih =>
    exact ⟨passes (.inside (.refl _) (.left a t sr)) h.1 rfl,ih h.2.1,h.2.2⟩
  | right a t sr ih =>
    exact ⟨passes (.inside (.refl _) (.right a t sr)) h.1 rfl,h.2.1,ih h.2.2⟩

theorem traceAll {x y : Tree} (r : Star (fun _ => True) x y)
    (h : AllAct s z x) : AllAct s z y := by
  induction r with
  | refl => exact h
  | snoc _ r ih => exact step r ih

open FrontierResearch
def feed : Closed → List Closed → Closed
 | t, [] => t
 | t, a::as => feed (.app t a) as

theorem feedRed {x y : Closed} (r : FrontierResearch.Red x y)
    (l : List Closed) : FrontierResearch.Red (feed x l) (feed y l) := by
  induction l generalizing x y with
  | nil => exact r
  | cons _ _ ih => exact ih (r.app .refl)

theorem spine {n : Nat} {t : Tree} (r : Shot s n t) (env : Nat → Closed) :
    ∃ (src : Nat → Closed) (l : List Closed), l.length=n ∧
      FrontierResearch.Red (feed (read src s) l) (read env t) := by
  induction r generalizing env with
  | start h =>
    obtain ⟨src,red⟩ := realize h env
    exact ⟨src,[],rfl,red⟩
  | @more k b f y a x _ tr ih =>
    obtain ⟨mid,last⟩ := realize tr env
    obtain ⟨src,l,len,red⟩ := ih mid
    have fireStep := interpret mid (Reset.Red.beta a b f x trivial)
    have result : FrontierResearch.Red (.app (read mid (lam b f)) (read mid x)) (read env y) :=
      .step fireStep last
    have e (u v : Closed) (L : List Closed) : feed u (L++[v]) = T.app (feed u L) v := by
      induction L generalizing u with
      | nil => rfl
      | cons _ _ i => exact i _
    refine ⟨src,l++[read mid x],by simp [len],?_⟩
    rw [e]
    exact (red.app .refl).trans result

theorem required {t : Tree} {n : Nat} {p : List Bool} (a : Acts s z t)
    (h : Via (root t) (p++(true::rs n)) z) :
    ∃ (src : Nat → Closed) (l : List Closed) (w : Word) (f : Tree),
      l.length=n ∧ (¬ Miss 0 f) ∧
      FrontierResearch.Red (feed (read src s) l) (read (fun _ => T.lam (T.var none) : Nat → Closed) (lam w f)) := by
  obtain ⟨w,f,sh,nf⟩ := a.1 n p h
  obtain ⟨src,l,sz,red⟩ := spine sh (fun _ => T.lam (T.var none))
  exact ⟨src,l,w,f,sz,nf,red⟩

theorem windowRoom (n b q B : Nat) (size : 2 ≤ n)
    (room : 2*n^3+9+q+(n*B)*(2*n^3+9) < 8*b) :
    n*B < (8*b-(9+q+8))/8 := by
  have : 8 ≤ n^3 := Nat.pow_le_pow_left size 3
  rw [Nat.mul_add] at room
  omega

#print axioms traceAll
#print axioms required
#print axioms windowRoom
end Supply

namespace Supply
open Reset
-- A finite input labelled by direct numbers, with z assigned uniquely to s.
theorem freshAll {s x : Tree} {z : Nat} (h : Tracked z s x) (g : All (Flat z) x) :
    AllAct s z x := by
  have top {t : Tree} (tracked : AtRoot z s t) (flat : Flat z (root t)) : Acts s z t := by
    constructor
    · intro n p a
      have := flat _ a
      cases p <;> simp at this
    · intro n a
      cases n with
      | zero => exact .start (tracked a)
      | succ _ => have := flat _ a;cases this
  induction x with
  | v => exact top h g
  | lam _ _ ih => exact ⟨top h.1 g.1,ih h.2 g.2⟩
  | app _ _ _ l r => exact ⟨top h.1 g.1,l h.2.1 g.2.1,r h.2.2 g.2.2⟩

#print axioms freshAll
end Supply

namespace RepeatExit
theorem spineAllowance {n i p q : Nat} (large : 47 ≤ n)
    (idx : 2^n ≤ i+1) (bits : p+q ≤ n) :
    let N := 2*n^3
    let B := 2^(n/2)
    N+p+q+8+(n*B)*(N+p) < 8*(i/2-2*n*B) ∧ i/2+2*p+q+4 < i := by
  dsimp only
  have h4 := Nat.mul_le_mul_right (2^(n/2)) (fourth n (by omega))
  rw [←Nat.pow_add, Nat.sub_add_cancel (show n/2 ≤ n by omega)] at h4
  have hx := Vertical.powBound n (by omega)
  have c := Nat.mul_le_mul_left n (show 47 ≤ n by omega)
  have d := Nat.mul_le_mul_left (n^2) (show 47 ≤ n by omega)
  have f := Nat.mul_le_mul_left (n^3) (show 47 ≤ n by omega)
  have hB : 1 ≤ 2^(n/2) := Nat.pow_pos (by decide)
  have base : 2*n^3+n ≤ n^4/2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at *
    omega
  have a := Nat.mul_le_mul_left (n*2^(n/2)) (show p ≤ n by omega)
  have e := Nat.mul_le_mul_right (2^(n/2)) (show 2*n^2 ≤ n^4 by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at c d f ⊢
    omega)
  have g := Nat.mul_le_mul_left (n^4) hB
  have p1 : n*2^(n/2)*(2*n^3) = 2*(n^4*2^(n/2)) := by
    rw [show n^4 = n^3*n by rfl]
    ac_rfl
  have p2 : n*2^(n/2)*n = n^2*2^(n/2) := by rw [Nat.pow_two];ac_rfl
  rw [Nat.mul_add (n*2^(n/2)),p1]
  rw [p2] at a
  rw [Nat.mul_assoc] at e
  have space : 8*n ≤ 2^n := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at c d
    omega
  have h3 : n^3 = n*n*n := by simp [Nat.pow_succ]
  have extra := Nat.mul_le_mul_left (n*2^(n/2)) (show 47 ≤ n by omega)
  rw [Nat.mul_assoc 2 n (2^(n/2))]
  rw [←h3] at hx
  omega


#print axioms spineAllowance
end RepeatExit

```
