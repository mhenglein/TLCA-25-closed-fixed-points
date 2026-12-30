# readback.lean

Historical Lean input for coordinator/chain-proof. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- C0. Does a root history discrepancy contaminate the selected word or
   survive at a proper exit after a beta script? Can one and the same
   reset sequence specialize to a sequence offset by one whole block?
   Plain de Bruijn syntax with a history on every node. No assertion
   of a paid address in a reading of the installed list. -/
namespace WordChain
set_option autoImplicit false
variable {A B : Type}

-- A constructor tree for nonempty words. Brackets have two kinds.
-- Flattening join k u b v gives (flatten u) k[flatten b] (flatten v).
inductive W (A : Type) where
  | src : A → W A
  | join : Bool → W A → W A → W A → W A

def W.hom (f : A → W B) : W A → W B
  | src a => f a
  | join k u b v => join k (u.hom f) (b.hom f) (v.hom f)

inductive T (A : Type) where
  | leaf : W A → Nat → T A
  | abs : W A → T A → T A
  | app : W A → T A → T A → T A
open T
def top : T A → W A
  | leaf w _ | abs w _ | app w _ _ => w
def set (v : W A) : T A → T A
  | leaf _ i => leaf v i
  | abs _ t => abs v t
  | app _ s t => app v s t
def mark (k : Bool) (x b : W A) (t : T A) := set (.join k x b (top t)) t

def lift (n d : Nat) : T A → T A
  | leaf w i => leaf w (if i < d then i else i+n)
  | abs w t => abs w (lift n (d+1) t)
  | app w s t => app w (lift n d s) (lift n d t)
def ins (b : W A) (v : T A) (d : Nat) : T A → T A
  | leaf w i =>
    if i = d then mark true w b (lift d 0 v)
    else leaf w (if i < d then i else i-1)
  | abs w t => abs w (ins b v (d+1) t)
  | app w s t => app w (ins b v d s) (ins b v d t)
def relab (f : A → W B) : T A → T B
  | leaf w i => leaf (w.hom f) i
  | abs w t => abs (w.hom f) (relab f t)
  | app w s t => app (w.hom f) (relab f s) (relab f t)
theorem rm (f : A → W B) (k : Bool) (a b : W A) (t : T A) :
    relab f (mark k a b t) = mark k (a.hom f) (b.hom f) (relab f t) := by
  cases t <;> rfl
theorem rl (f : A → W B) (n d : Nat) (t : T A) :
    relab f (lift n d t) = lift n d (relab f t) := by
  induction t generalizing d <;> simp_all [lift, relab]
theorem ri (f : A → W B) (b : W A) (v : T A) (d : Nat) (t : T A) :
    relab f (ins b v d t) = ins (b.hom f) (relab f v) d (relab f t) := by
  induction t generalizing d with
  | leaf w i =>
    by_cases h : i = d
    · simp [ins, relab, h, rm, rl]
    · simp [ins, relab, h]
  | _ => simp_all [ins, relab]

abbrev Path := List Bool
inductive Step : T A → Path → W A → T A → Prop where
  | here (a b : W A) (t v : T A) :
      Step (app a (abs b t) v) [] b (mark false a b (ins b v 0 t))
  | left {s t : T A} {r : Path} {b : W A} (a : W A) (v : T A) :
      Step s r b t → Step (app a s v) (false :: r) b (app a t v)
  | right {s t : T A} {r : Path} {b : W A} (a : W A) (v : T A) :
      Step s r b t → Step (app a v s) (true :: r) b (app a v t)
  | under {s t : T A} {r : Path} {b : W A} (a : W A) :
      Step s r b t → Step (abs a s) (false :: r) b (abs a t)

theorem Step.map {s t : T A} {r : Path} {b : W A} (h : Step s r b t) (f : A → W B) :
    Step (relab f s) r (b.hom f) (relab f t) := by
  induction h with
  | here a b u v => rw [rm,ri]; exact .here _ _ _ _
  | left a v _ ih => exact .left _ _ ih
  | right a v _ ih => exact .right _ _ ih
  | under a _ ih => exact .under _ ih

theorem over (a b c d : W A) (t : T A) :
    mark false d b t = set (.join false d b (top t)) (mark false a c t) := by
  cases t <;> rfl
theorem Step.reset {s t : T A} {r : Path} {b : W A} (h : Step s r b t) (u : W A) :
    ∃ v, Step (set u s) r b (set v t) := by
  cases h with
  | here a b m v =>
    refine ⟨.join false u b (top (ins b v 0 m)), ?_⟩
    rw [← over]
    exact .here _ _ _ _
  | left _ _ h => exact ⟨u, .left _ _ h⟩
  | right _ _ h => exact ⟨u, .right _ _ h⟩
  | under _ h => exact ⟨u, .under _ h⟩

inductive Run : T A → List Path → List (W A) → T A → Prop where
  | nil (s : T A) : Run s [] [] s
  | more {s t v : T A} {r : Path} {b : W A} {rs : List Path} {bs : List (W A)} :
      Step s r b t → Run t rs bs v → Run s (r::rs) (b::bs) v
theorem Run.map {s t : T A} {r : List Path} {bs : List (W A)} (h : Run s r bs t)
    (f : A → W B) : Run (relab f s) r (bs.map (W.hom f)) (relab f t) := by
  induction h with
  | nil => exact .nil _
  | more h _ ih => exact .more (h.map f) ih
theorem Run.reset {s t : T A} {r : List Path} {bs : List (W A)} (h : Run s r bs t)
    (u : W A) : ∃ v, Run (set u s) r bs (set v t) := by
  induction h generalizing u with
  | nil => exact ⟨u, .nil _⟩
  | more h _ ih =>
    obtain ⟨v,hv⟩ := h.reset u
    obtain ⟨w,hw⟩ := ih v
    exact ⟨w, .more hv hw⟩

def pick : Path → T A → Option (T A)
  | [], t => some t
  | false::r, abs _ t | false::r, app _ t _ | true::r, app _ _ t => pick r t
  | _::_, _ => none
theorem pick_map (f : A → W B) (r : Path) (t : T A) :
    pick r (relab f t) = (pick r t).map (relab f) := by
  induction r generalizing t with
  | nil => rfl
  | cons i r ih => cases i <;> cases t <;> simp [relab, pick, ih]

-- The direction and tail of the exit force it to be strictly internal.
structure Plan where
  script : List Path
  dir : Bool
  tail : Path
def Block (p : Plan) (s : T A) (bs : List (W A)) (t : T A) :=
  ∃ v, Run s p.script bs v ∧ pick (p.dir::p.tail) v = some t

variable {p : Plan} {s t : T A} {bs : List (W A)}
theorem Block.reset (h : Block p s bs t) (u : W A) : Block p (set u s) bs t := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨w,hw⟩ := hv.reset u
  refine ⟨_, hw, ?_⟩
  have eq : pick (p.dir::p.tail) (set w v) = pick (p.dir::p.tail) v := by
    cases v <;> cases p.dir <;> rfl
  exact eq.trans he
theorem Block.map (h : Block p s bs t) (f : A → W B) :
    Block p (relab f s) (bs.map (W.hom f)) (relab f t) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨_,hv.map f,?_⟩
  rw [pick_map,he]; rfl

theorem Step.det {s t v : T A} {r : Path} {b c : W A}
    (h : Step s r b t) (g : Step s r c v) : b = c ∧ t = v := by
  induction h generalizing c v with
  | here => cases g; exact ⟨rfl,rfl⟩
  | left _ _ _ ih | right _ _ _ ih | under _ _ ih =>
    cases g
    obtain ⟨rfl,rfl⟩ := ih (by assumption)
    exact ⟨rfl,rfl⟩

theorem Run.det {s t v : T A} {r : List Path} {b c : List (W A)}
    (h : Run s r b t) (g : Run s r c v) : b = c ∧ t = v := by
  induction h generalizing c v with
  | nil => cases g; exact ⟨rfl,rfl⟩
  | more h _ ih =>
    cases g with
    | more k l =>
      obtain ⟨rfl,rfl⟩ := h.det k
      obtain ⟨rfl,rfl⟩ := ih l
      exact ⟨rfl,rfl⟩

theorem Block.det {v : T A} {cs : List (W A)}
    (h : Block p s bs t) (g : Block p s cs v) : bs = cs ∧ t = v := by
  obtain ⟨_,hr,he⟩ := h
  obtain ⟨_,gr,ge⟩ := g
  obtain ⟨rfl,rfl⟩ := hr.det gr
  exact ⟨rfl,Option.some.inj (he.symm.trans ge)⟩

-- Specialization after a fresh reset, including every individual operator,
-- the payment word at any index, and the complete subterm at the exit.
theorem through (u : Nat → T A) (w : Nat → List (W A)) (f : A → W B)
    (y : Nat → T B) (v : Nat → List (W B)) (z : W B)
    (hu : ∀ n, Block p (u n) (w n) (u (n+1)))
    (hy : ∀ n, Block p (y n) (v n) (y (n+1)))
    (start : relab f (u 0) = set z (y 0)) (n : Nat) :
    (w n).map (W.hom f) = v n ∧ relab f (u (n+1)) = y (n+1) := by
  induction n with
  | zero =>
    have h := (hu 0).map f
    rw [start] at h
    exact h.det ((hy 0).reset z)
  | succ n ih =>
    have h := (hu (n+1)).map f
    rw [ih.2] at h
    exact h.det (hy (n+1))

theorem offset (u : Nat → T A) (w : Nat → List (W A)) (a b : A → W B)
    (y : Nat → T B) (v : Nat → List (W B)) (z z' : W B)
    (hu : ∀ n, Block p (u n) (w n) (u (n+1)))
    (hy : ∀ n, Block p (y n) (v n) (y (n+1)))
    (ha : relab a (u 0) = set z' (y 1)) (hb : relab b (u 0) = set z (y 0)) (n : Nat) :
    (w n).map (W.hom a) = v (n+1) ∧ (w n).map (W.hom b) = v n ∧
    relab a (u (n+1)) = y (n+2) ∧ relab b (u (n+1)) = y (n+1) := by
  have left := through u w a (fun k => y (k+1)) (fun k => v (k+1)) z' hu
    (fun k => hy (k+1)) ha n
  have right := through u w b y v z hu hy hb n
  exact ⟨left.1,right.1,left.2,right.2⟩

theorem excess (m limit : Nat) (hm : 2 ≤ m) : ∃ j : Nat, limit + j < (j + 1)*m := by
  refine ⟨limit,?_⟩
  have h := Nat.mul_le_mul_left (limit+1) hm
  omega

#print axioms offset
#print axioms excess
end WordChain


#check WordChain.Block.reset
#check WordChain.offset
#check WordChain.excess

```
