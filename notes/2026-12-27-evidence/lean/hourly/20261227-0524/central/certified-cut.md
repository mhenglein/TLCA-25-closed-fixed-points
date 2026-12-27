# certified-cut.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
import Std
namespace H0220

-- Number of extra levels which one split may cost beyond the one matched input.
def step (p : Nat) := (p+7)/8 - 1
def slots (S n : Nat) := 2^S * 2^(n/2)
def cap (h d b p : Nat) := h+d+1+b*step p

-- The true trial index covers this many different caps.
theorem room {S n i p d : Nat} (bits : 5*S+4*p+11 ≤ n) (index : 2^n ≤ i+1)
    (hd : d ≤ p) :
    d+1+slots S n * step p + (p+7)/8 < i+2 := by
  have sm : step p ≤ p := by unfold step; omega
  have big : 1 ≤ slots S n := by
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have small : slots S n * 2^p * 4 ≤ 2^n := by
    unfold slots
    rw [← Nat.pow_add, ← Nat.pow_add, show 4=2^2 by decide, ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have h1 := Nat.mul_le_mul_left (slots S n) sm
  have h2 := Nat.mul_le_mul_left (slots S n) (show p+1 ≤ 2^p from Nat.lt_two_pow_self)
  have h3 := Nat.mul_le_mul_right (p+1) big
  rw [Nat.one_mul] at h3
  have h4 := Nat.mul_le_mul_left (slots S n) (show p ≤ p+1 by omega)
  omega

theorem under {S n i p d h b : Nat} (bits : 5*S+4*p+11 ≤ n) (index : 2^n ≤ i+1)
    (hd : d ≤ p) (ib : b < slots S n) :
    cap h d b p + (p+7)/8 < h+i+2 := by
  have h0 := room bits index hd
  have h1 := Nat.mul_le_mul_right (step p) (Nat.le_of_lt ib)
  unfold cap
  omega

-- r is the earliest visible mismatch at a cap C. l is the length of its
-- particular reading. t is the number of openings at the FIRST split.
-- The two transfer premises are the one-position shift, for this cap
-- and for the next cap. No transport of an unrelated shortest reading.
theorem pressure {r l C p t h i next : Nat}
    (pos : 1 ≤ r) (covered : l ≤ C) (cost : t ≤ (p+7)/8)
    (gap : C + (p+7)/8 < h+i+2)
    (print : r=1 → h+i+2 ≤ l+t)
    (old : 1 < r → l+t ≤ C+1 → r ≤ r-1)
    (moved : 1 < r → l+t ≤ C+step p+1 → next ≤ r-1) :
    1 < r ∧ 2 ≤ t ∧ C < l+step p ∧ next < r := by
  have hr : r ≠ 1 := by intro eq; have := print eq; omega
  have hi : 1 < r := by omega
  specialize old hi
  specialize moved hi
  unfold step at *
  omega

def freq (z : Nat) (xs : List Nat) := xs.countP (fun n => n==z)
def total : Nat → List Nat → Nat
 | 0, _ => 0
 | k+1, xs => total k xs + freq k xs

theorem add (k a : Nat) (xs : List Nat) :
    total k (a::xs) = total k xs + if a < k then 1 else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, total, ih, freq, List.countP_cons, freq]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> omega

theorem size (k : Nat) (xs : List Nat) (ok : ∀ z ∈ xs, z < k) :
    total k xs = xs.length := by
  induction xs with
  | nil =>
    clear ok
    induction k with
    | zero => rfl
    | succ k ih => simp [total, ih, freq]
  | cons a xs ih =>
    have h := ok a (by simp)
    have h' := ih (fun z hz => ok z (by simp [hz]))
    simp [add,h,h']

theorem bounded (k lim : Nat) (xs : List Nat)
    (small : ∀ z, z < k → freq z xs ≤ lim) :
    total k xs ≤ k*lim := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun z hz => small z (by omega))) (small k (by omega))

theorem common (S n : Nat) (xs : List Nat) (len : xs.length = slots S n)
    (codes : ∀ z ∈ xs, z < 2^S) :
    ∃ z, z < 2^S ∧ 2^(n/2) ≤ freq z xs := by
  apply Classical.byContradiction
  intro no
  have h (z : Nat) (hz : z < 2^S) : freq z xs ≤ 2^(n/2)-1 := by
    have low : ¬ 2^(n/2) ≤ freq z xs := fun ge => no ⟨z,hz,ge⟩
    omega
  have sm := bounded _ _ xs h
  rw [size _ xs codes, len, slots] at sm
  have pos : 0 < 2^(n/2) := Nat.pow_pos (by decide)
  have := Nat.mul_lt_mul_of_pos_left (show 2^(n/2)-1 < 2^(n/2) by omega)
    (show 0 < 2^S from Nat.pow_pos (by decide))
  omega

-- Each earlier marker is a print from the other presentation.
-- Both projections must finish the prefix of 9 activations.
theorem conflict {h i C r l t steps : Nat}
    (c : C+2 < h+i+2) (lcap : l ≤ C) (deep : 2 ≤ r)
    (floorHit : h+i+1+r ≤ l+t)
    (serial : 8*t ≤ steps+7) :
    2 ≤ t ∧ 9 ≤ steps := by omega

#print axioms under
#print axioms pressure
#print axioms common
#print axioms conflict
end H0220
-- Append to Cost.lean for a single stdin input.
namespace Marker
open H0220
-- Project to the top-level R entries of a node word, by binder charge.
def lastHeavy (b : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun c z => if b < z then z else c) 0

theorem light {b : Nat} {xs : List Nat} (h : ∀ z ∈ xs, z ≤ b) (c : Nat) :
    xs.foldl (fun a z => if b < z then z else a) c = c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have i := h x (by simp)
    simp only [List.foldl_cons, if_neg (by omega : ¬ b < x)]
    exact ih (fun z hz => h z (by simp [hz]))

-- The word at the endpoint persists as a whole subword. No matter
-- where the preimage occurrence is inside it, its right part is light.
theorem decode {b m : Nat} {left right : List Nat}
    (big : b < m) (small : ∀ z ∈ right, z ≤ b) :
    lastHeavy b (left ++ (m :: right)) = m := by
  simp only [lastHeavy, List.foldl_append, List.foldl_cons, if_pos big]
  exact light small m

-- One decodable word per site, arbitrary accidental matches elsewhere.
theorem many (k : Nat) (f : Nat → Nat) (xs : List Nat)
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (cover : ∀ i, i < k → f i ∈ xs) :
    k ≤ xs.length := by
  induction k generalizing xs with
  | zero => omega
  | succ k ih =>
    have old : ∀ i, i < k → f i ∈ xs.erase (f k) := by
      intro i hi
      have ne : f i ≠ f k := Nat.ne_of_lt (strict i k hi (by omega))
      exact (List.mem_erase_of_ne ne).mpr (cover i (by omega))
    have low := ih (xs.erase (f k)) (fun i j a b => strict i j a (by omega)) old
    have mem := cover k (by omega)
    rw [List.length_erase_of_mem mem] at low
    have nz := List.length_pos_of_mem mem
    omega

theorem size (k b : Nat) (f : Nat → Nat) (hosts : List (List Nat))
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (high : ∀ i, i < k → b < f i)
    (origin : ∀ i, i < k → ∃ l r, l ++ (f i :: r) ∈ hosts ∧ ∀ z ∈ r, z ≤ b) :
    k ≤ hosts.length := by
  have cov : ∀ i, i < k → f i ∈ hosts.map (lastHeavy b) := by
    intro i hi
    obtain ⟨l,r,hm,hl⟩ := origin i hi
    exact List.mem_map.mpr ⟨_,hm,decode (high i hi) hl⟩
  simpa using many k f _ strict cov

theorem far {r p h i d t l S n : Nat} (bits : 5*S+4*p+11 ≤ n) (index : 2^n ≤ i+1)
    (hd : d ≤ p) (budget : 9 ≤ p) (print : h+i+1+r ≤ l+t)
    (depth : l ≤ h+d+1) (clock : 8*t ≤ r*p+7) :
    slots S n < r := by
  have room' := room bits index hd
  apply Nat.lt_of_not_ge
  intro small
  have cap := Nat.mul_le_mul_right (step p) small
  have round := Nat.mul_le_mul_left r (show p ≤ 8*(step p + 1) by unfold step; omega)
  rw [← Nat.mul_assoc,Nat.mul_comm r 8,Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at round
  omega

theorem window {n S : Nat} (hn : 10 ≤ n) : n < slots S n := by
  have aux (m : Nat) (hl : 5 ≤ m) : 2*m+1 < 2^m := by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k=4
      · subst k; decide
      · specialize ih (by omega)
        rw [Nat.pow_succ]
        omega
  have low := aux (n/2) (by omega)
  have := Nat.mul_le_mul_right (2^(n/2)) (show 1 ≤ 2^S from Nat.pow_pos (by decide))
  unfold slots
  omega

#print axioms decode
#print axioms size
#print axioms far
#print axioms window
end Marker
namespace Origin
-- Keep only top-level R tokens, measuring the binder charge and
-- whether the special letter is directly inside. All later new tokens
-- have bit false because the letter is already enclosed.
abbrev W := List (Nat × Bool)
def costs (w : W) := w.map Prod.fst
def Price (b m : Nat) (hosts : List (List Nat)) :=
  ∃ l r, l ++ (m :: r) ∈ hosts ∧ ∀ z ∈ r, z ≤ b

-- Every directly marked heavy occurrence followed only by light
-- entries has a matching paying node already in the written hosts.
def covered (hosts : List (List Nat)) (w : W) : Prop :=
  ∀ (l : W) (m : Nat) (r : W) (b : Nat),
  w = l ++ (m,true) :: r → (∀ z ∈ costs r, z ≤ b) → Price b m hosts

theorem node {hosts : List (List Nat)} {w : W} (h : costs w ∈ hosts) :
    covered hosts w := by
  intro l m r b eq light
  subst w
  exact ⟨costs l,costs r, by simpa [costs] using h, light⟩

theorem clean (hosts : List (List Nat)) (w : W) (free : ∀ a ∈ w, a.2=false) :
    covered hosts w := by
  intro l m r b eq _
  subst w
  have := free (m,true) (by simp)
  contradiction

theorem combine {hosts : List (List Nat)} {x y : W}
    (a : covered hosts x) (c : covered hosts y) :
    covered hosts (x ++ y) := by
  intro l m r b eq light
  have cut : ∀ (u v : W), u ++ y = v ++ (m,true)::r →
      (∃ pre rest, u=pre ++ (m,true)::rest ∧ r=rest ++ y) ∨
      (∃ pre, y=pre ++ (m,true)::r) := by
    intro u
    induction u with
    | nil => intro v e; exact Or.inr ⟨v,e⟩
    | cons t u ih =>
      intro v e
      cases v with
      | nil =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at e
        exact Or.inl ⟨[],u,by simp [e.1],e.2.symm⟩
      | cons s v =>
        simp only [List.cons_append,List.cons.injEq] at e
        rcases ih v e.2 with ⟨pre,rest,p,q⟩ | last
        · exact Or.inl ⟨t::pre,rest,by simp [p],q⟩
        · exact Or.inr last
  rcases cut x l eq with ⟨pre,rest,p,q⟩ | ⟨pre,p⟩
  · apply a pre m rest b p
    intro z hz
    apply light z
    rw [q]
    simp only [costs,List.map_append,List.mem_append]
    exact Or.inl hz
  · exact c pre m r b p light

-- Reuse any word as many times as needed; discard any words.
inductive Generated (hosts : List (List Nat)) : W → Prop
 | saved (w : W) : costs w ∈ hosts → Generated hosts w
 | blank (w : W) : (∀ a ∈ w, a.2=false) → Generated hosts w
 | cat {x y : W} : Generated hosts x → Generated hosts y → Generated hosts (x ++ y)

theorem origin {hosts : List (List Nat)} {w : W} (g : Generated hosts w) :
    covered hosts w := by
  induction g with
  | saved _ h => exact node h
  | blank w h => exact clean _ w h
  | cat _ _ h k => exact combine h k

theorem count (k b : Nat) (f : Nat → Nat) (hosts : List (List Nat))
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (high : ∀ i, i < k → b < f i)
    (paid : ∀ i, i < k → ∃ l r : W,
      Generated hosts (l ++ (f i,true)::r) ∧ (∀ z ∈ costs r, z ≤ b)) :
    k ≤ hosts.length := by
  apply Marker.size k b f hosts strict high
  intro i hi
  obtain ⟨l,r,g,h⟩ := paid i hi
  exact origin g l (f i) r b rfl h

theorem exit {h i d r l t v n : Nat} (depth : l ≤ h+d+1)
    (floorHit : h+i+1+r ≤ l+t) (cost : t-1 ≤ v)
    (slack : n+d < i) (pos : 1 ≤ r) :
    i+r ≤ v+d+1 ∧ n+(r-1) < v := by omega
#print axioms count
#print axioms exit
end Origin
namespace Transfer
open Origin
-- hot is true only for the fresh letter directly at this word's top
-- level. trace keeps only top-level R brackets with the charge of
-- their contents and the direct hot-bit of those contents.
structure Lab where
  hot : Bool
  trace : W

def glue (a b : Lab) : Lab := ⟨a.hot || b.hot, a.trace ++ b.trace⟩
def emit (a : Lab) (n : Nat) : Lab := ⟨false,[(n,a.hot)]⟩
-- An A prefix has no projected R token and encloses all its own letters.

inductive Tree where
  | v (w : Lab) (i : Nat)
  | lam (w : Lab) (body : Tree)
  | app (w : Lab) (fn arg : Tree)
open Tree

def put (a : Lab) : Tree → Tree
  | v w i => v (glue a w) i
  | lam w t => lam (glue a w) t
  | app w f t => app (glue a w) f t

def lift (n d : Nat) : Tree → Tree
  | v w i => v w (if i < d then i else i+n)
  | lam w t => lam w (lift n (d+1) t)
  | app w f t => app w (lift n d f) (lift n d t)

def sub (x : Tree) (d : Nat) : Tree → Tree
  | v w i => if i=d then put w (lift d 0 x) else v w (if i < d then i else i-1)
  | lam w t => lam w (sub x (d+1) t)
  | app w f t => app w (sub x d f) (sub x d t)

-- Allow arbitrary charges on newly created tokens.
inductive Red : Tree → Tree → Prop
 | beta (a b : Lab) (f x : Tree) (n : Nat) :
    Red (app a (lam b f) x) (put (glue a (emit b n)) (sub x 0 f))
 | under {f g : Tree} (a : Lab) : Red f g → Red (lam a f) (lam a g)
 | left {f g : Tree} (a : Lab) (x : Tree) : Red f g → Red (app a f x) (app a g x)
 | right {f g : Tree} (a : Lab) (x : Tree) : Red f g → Red (app a x f) (app a x g)
inductive Star : Tree → Tree → Prop
 | refl (a : Tree) : Star a a
 | snoc {a b c : Tree} : Star a b → Red b c → Star a c

variable {H : List (List Nat)}
def Valid (H : List (List Nat)) (w : Lab) := w.hot=false ∧ Generated H w.trace
def OK (H : List (List Nat)) : Tree → Prop
 | v w _ => Valid H w
 | lam w t => Valid H w ∧ OK H t
 | app w f x => Valid H w ∧ OK H f ∧ OK H x

theorem merge {a b : Lab} (ha : Valid H a) (hb : Valid H b) : Valid H (glue a b) :=
  ⟨by simp [glue,ha.1,hb.1], .cat ha.2 hb.2⟩

theorem cleanR {a : Lab} (ha : Valid H a) (n : Nat) : Valid H (emit a n) :=
  ⟨rfl, .blank _ (by simp [emit,ha.1])⟩

theorem pref {a : Lab} (ha : Valid H a) {t : Tree} (h : OK H t) : OK H (put a t) := by
  cases t with
  | v => exact merge ha h
  | lam => exact ⟨merge ha h.1,h.2⟩
  | app => exact ⟨merge ha h.1,h.2⟩

theorem raiseAll (n d : Nat) {t : Tree} (h : OK H t) : OK H (lift n d t) := by
  induction t generalizing d with
  | v => exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a b => exact ⟨h.1,a _ h.2.1,b _ h.2.2⟩

theorem insert {x : Tree} (hx : OK H x) (d : Nat) {t : Tree} (h : OK H t) :
    OK H (sub x d t) := by
  induction t generalizing d with
  | v w i =>
    simp only [sub]; split
    · exact pref h (raiseAll _ _ hx)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a b => exact ⟨h.1,a _ h.2.1,b _ h.2.2⟩

theorem advance {x y : Tree} (s : Red x y) (h : OK H x) : OK H y := by
  induction s with
  | beta a b f x n =>
    exact pref (merge h.1 (cleanR h.2.1.1 n)) (insert h.2.2 0 h.2.1.2)
  | under _ _ ih => exact ⟨h.1,ih h.2⟩
  | left _ _ _ ih => exact ⟨h.1,ih h.2.1,h.2.2⟩
  | right _ _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem transfer {x y : Tree} (s : Star x y) (h : OK H x) : OK H y := by
  induction s with
  | refl => exact h
  | snoc _ r ih => exact advance r ih
#print axioms transfer

inductive Has (w : Lab) : Tree → Prop
 | token (i : Nat) : Has w (v w i)
 | binder (t : Tree) : Has w (lam w t)
 | application (u v : Tree) : Has w (app w u v)
 | deeper {t : Tree} (u : Lab) : Has w t → Has w (lam u t)
 | lhs {t : Tree} (u : Lab) (x : Tree) : Has w t → Has w (app u t x)
 | rhs {t : Tree} (u : Lab) (x : Tree) : Has w t → Has w (app u x t)

theorem readAt {w : Lab} {t : Tree} (a : Has w t) (h : OK H t) : Valid H w := by
  induction a with
  | token => exact h
  | binder => exact h.1
  | application => exact h.1
  | deeper _ _ ih => exact ih h.2
  | lhs _ _ _ ih => exact ih h.2.1
  | rhs _ _ _ ih => exact ih h.2.2

-- Separate replays, same underlying list of word costs. No common-origin
-- injectivity premise and no common length bound for the continuations.
theorem hostBound (k b : Nat) (f : Nat → Nat)
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (high : ∀ i, i < k → b < f i)
    (paid : ∀ i, i < k → ∃ (x y : Tree) (w : Lab) (l r : W),
      OK H x ∧ Star x y ∧ Has w y ∧ w.trace = l ++ (f i,true)::r ∧
      (∀ z ∈ costs r, z ≤ b)) : k ≤ H.length := by
  apply Origin.count k b f H strict high
  intro i hi
  obtain ⟨x,y,w,l,r,init,steps,atY,eq,low⟩ := paid i hi
  have g := (readAt atY (transfer steps init)).2
  rw [eq] at g
  exact ⟨l,r,g,low⟩
#print axioms hostBound
end Transfer
-- Concatenate after the previous four stdin inputs, which also
-- provide Marker.many, Transfer.hostBound and Origin.count.
namespace Branch
open Transfer Origin

-- The marked root occurrences share one chosen route. Choose the permissible
-- source positions once. Each independent marked replay uses their cost
-- traces only. Omitted subterms can be replaced by a blank variable.
theorem oneRoute (k b : Nat) (f : Nat → Nat) (H : List (List Nat)) (cap : Nat)
    (strict : ∀ i j, i < j → j < k → f i < f j)
    (high : ∀ i, i < k → b < f i)
    (paid : ∀ i, i < k → ∃ (x y : Tree) (w : Lab) (l r : W),
      OK H x ∧ Star x y ∧ Has w y ∧ w.trace = l ++ (f i,true)::r ∧
      (∀ z ∈ costs r, z ≤ b))
    (route : H.length ≤ cap) : k ≤ cap :=
  Nat.le_trans (hostBound k b f strict high paid) route

-- p numbers a pre-step site and copies p counts its used descendants,
-- including the first copy. cold p is true when arbitrary duplication
-- of this site is charged, false at a protected site.
def used (copies : Nat → Nat) (p : Nat) := if copies p = 0 then 0 else 1
def openUnit (cold : Nat → Bool) (p : Nat) := if cold p then 1 else 0
def total (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | l+1 => total f l + f l

theorem transferCount (copies : Nat → Nat) (cold : Nat → Bool) (k n : Nat)
    (bound : ∀ p, p < n → copies p ≤ if cold p then k else 1) :
    total copies n ≤ total (used copies) n + (k-1)*total (openUnit cold) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    specialize ih (fun p hp => bound p (by omega))
    have step := bound n (by omega)
    rw [total,total,total,Nat.mul_add]
    unfold used openUnit at ih ⊢
    cases e : cold n <;> simp [e] at step ⊢ <;> split <;> omega

theorem localCost (n k after before o : Nat) (copies : Nat → Nat) (cold : Nat → Bool)
    (count : after = total copies n)
    (origin : total (used copies) n ≤ before)
    (sites : total (openUnit cold) n ≤ o)
    (bound : ∀ p, p < n → copies p ≤ if cold p then k else 1) :
    after ≤ before + (k-1)*o := by
  have up := transferCount copies cold k n bound
  have := Nat.mul_le_mul_left (k-1) sites
  omega

theorem chain (f price : Nat → Nat) (n : Nat)
    (step : ∀ j, j < n → f (j+1) ≤ f j + price j) :
    f n ≤ f 0 + total price n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    specialize ih (fun j hj => step j (by omega))
    rw [total]
    have := step n (by omega)
    omega

-- Distinct paths from x to u_(r−1) and from the submitted list
-- exterior to the exit. These are inequalities on the cost sums.
theorem both {n r i d old list left right : Nat}
    (gap : n+1 < r) (room : n+d < i)
    (oldLow : r-1 ≤ old) (listLow : i+r ≤ list+d+1)
    (oldUp : old ≤ n+left) (listUp : list ≤ n+right) :
    r-1-n ≤ left ∧ 0 < left ∧ r ≤ right ∧ i+r-1-d-n ≤ right := by
  omega

#print axioms oneRoute
#print axioms transferCount
#print axioms localCost
#print axioms chain
#print axioms both
end Branch
namespace Vertical

-- An exact prefix R ++ periodic-stream segment is tracked at a leaf.
-- One edge erases a matching alpha suffix and appends a compatible
-- beta suffix. Once the depth is small, stop.
inductive Back {V : Type} (E : V → V → Nat → Nat → Prop)
    (cut : Nat) : Nat → V → Nat → Prop
 | done {k v d} : d ≤ cut → Back E cut k v d
 | step {k v u d d' a b} : E v u a b → d + b = d' + a →
     Back E cut k u d' → Back E cut (k+1) v d

-- An edge v→u has adjusted loss a−b−8. No positive cycle admits
-- a potential on vertices bounding every adjusted loss.
theorem telescoping {V : Type} (E : V → V → Nat → Nat → Prop)
    (w : V → Nat) (N : Nat) (lim : ∀ v, w v ≤ N)
    (bellman : ∀ v u a b, E v u a b → w v + a ≤ w u + b + 8)
    {k cut d : Nat} {v : V} (h : Back E cut k v d) :
    w v + d ≤ N+cut+8*k := by
  induction h with
  | @done k v d small => have := lim v; omega
  | step edge loss _ ih =>
    have := bellman _ _ _ _ edge
    omega

theorem noBound {V : Type} (E : V → V → Nat → Nat → Prop)
    (w : V → Nat) (N p q i delta r t : Nat)
    (lim : ∀ v, w v ≤ N)
    (room : N+p+q+8*delta < 8*i)
    (pos : 1 ≤ r) (starts : i+r ≤ t+delta)
    (v : V) (path : Back E (p+q+1) (r-1) v (1+8*(t-1))) :
    ¬ (∀ v u a b, E v u a b → w v + a ≤ w u + b + 8) := by
  intro be
  have := telescoping E w N lim be path
  omega

theorem powBound (n : Nat) (h : 16 ≤ n) : n*n*n+n+1 < 2^n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases small : k=15
    · subst k; decide
    specialize ih (by omega)
    have h1 := Nat.mul_le_mul_right k (show 16 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right (k*k) (show 16 ≤ k by omega)
    rw [← Nat.mul_assoc k k k] at h2
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
      Nat.pow_succ]
    omega

theorem room {p q i n delta m : Nat} (bits : p+q ≤ n) (n0 : 16 ≤ n)
    (index : 2^n ≤ i+1) (far : 8*delta ≤ p) (period : m ≤ n) :
    8*m*n*p+p+q+8*delta < 8*i := by
  have hi := powBound n n0
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_right n period) (show p ≤ n by omega)
  have slack : p+q+8*delta ≤ 2*n := by omega
  -- Strengthen the small linear margin using delta ≤ p/8.
  have spare := Nat.mul_le_mul_left 8 hp
  rw [Nat.mul_assoc 8 m n, Nat.mul_assoc 8 (m*n) p]
  omega
#print axioms telescoping
#print axioms noBound
#print axioms room
end Vertical
namespace Nine

-- d is full path length including the outer R. s is the desired
-- starting phase measured from after this R. Track backwards.
def credit (s d : Nat) : Nat := ((s+1)%8 + 8 - d%8) % 8

def hit (s d' a b : Nat) : Nat :=
  if a = 9 ∧ b = 0 ∧ d' % 8 = (s + 1) % 8 then 1 else 0

theorem step (d d' a b s : Nat) (size : a ≤ 9)
    (loss : d + b = d' + a) :
    d + credit s d ≤ d' + credit s d' + 8 + 8 * hit s d' a b := by
  have aligned (l : Nat) : ∃ n : Nat, l + credit s l = (s+1)%8 + 8*n := by
    refine ⟨l/8+1-(((s+1)%8+8-l%8)/8), ?_⟩
    unfold credit
    omega
  obtain ⟨x,hx⟩ := aligned d
  obtain ⟨y,hy⟩ := aligned d'
  have hi (l : Nat) : credit s l ≤ 7 := by unfold credit; omega
  have he : credit s d' = 0 → d' % 8 = (s+1)%8 := by
    unfold credit; omega
  have hh := hi d
  unfold hit
  split <;> omega

inductive Walk (cut s : Nat) : Nat → Nat → Nat → Prop
 | stop {k d} : d ≤ cut → Walk cut s k d 0
 | move {d d' a b k c} : a ≤ 9 → d + b = d' + a →
     Walk cut s k d' c → Walk cut s (k+1) d (c + hit s d' a b)

theorem count {s cut k d c : Nat} (h : Walk cut s k d c) :
    d + credit s d ≤ cut + 7 + 8*k + 8*c := by
  induction h with
  | stop small => unfold credit; omega
  | @move d d' a b k c size loss _ ih =>
    have := step d d' a b s size loss
    omega

theorem frequency {s q r t i delta c : Nat}
    (walk : Walk (9+q+1) s (r-1) (1+8*(t-1)) c)
    (pos : 1 ≤ r) (starts : i+r ≤ t+delta) :
    (8*(i-delta) - (9+q)) / 8 ≤ c := by
  have := count walk
  omega
#print axioms step
#print axioms frequency
end Nine
namespace Reset

-- Ordered words, concatenation kept as a tree. Bool distinguishes A and R.
inductive Word where
 | leaf (n : Nat)
 | cat (u v : Word)
 | wrap (b : Bool) (u : Word)
open Word

def subst (g : Nat → Word) : Word → Word
 | leaf n => g n
 | cat u v => cat (subst g u) (subst g v)
 | wrap b u => wrap b (subst g u)

def Via : Word → List Bool → Nat → Prop
 | leaf n, l, k => l = [] ∧ k = n
 | cat u v, l, k => Via u l k ∨ Via v l k
 | wrap b u, l, k => ∃ a, l = b::a ∧ Via u a k

theorem factor (g : Nat → Word) (w : Word) (l : List Bool) (x : Nat) :
    Via (subst g w) l x ↔
      ∃ (z : Nat) (f a : List Bool), Via w f z ∧ Via (g z) a x ∧ l = f ++ a := by
  induction w generalizing l with
  | leaf n =>
    constructor
    · intro h; exact ⟨n,[],l,⟨rfl,rfl⟩,h,rfl⟩
    · rintro ⟨z,f,a,⟨rfl,rfl⟩,r,rfl⟩; exact r
  | cat u v i j =>
    rw [subst,Via,i,j]
    constructor
    · rintro (⟨z,f,a,h,r,e⟩ | ⟨z,f,a,h,r,e⟩)
      · exact ⟨z,f,a,Or.inl h,r,e⟩
      · exact ⟨z,f,a,Or.inr h,r,e⟩
    · rintro ⟨z,f,a,h,r,e⟩
      rcases h with h | h
      · exact .inl ⟨z,f,a,h,r,e⟩
      · exact .inr ⟨z,f,a,h,r,e⟩
  | wrap b u ih =>
    rw [subst,Via]
    constructor
    · rintro ⟨t,rfl,h⟩
      obtain ⟨z,f,a,g',r,rfl⟩ := (ih t).mp h
      exact ⟨z,b::f,a,⟨f,rfl,g'⟩,r,rfl⟩
    · rintro ⟨z,f,a,h,r,rfl⟩
      obtain ⟨t,rfl,h⟩ := h
      exact ⟨t++a,rfl,(ih _).mpr ⟨z,t,a,h,r,rfl⟩⟩

def HasTop (w : Word) := ∃ x, Via w [] x
def Good (K : List Bool → Nat → Prop) (q : Nat) (w : Word) :=
  ∀ l x, Via w l x → q < l.length → K l x
def Low (q : Nat) (w : Word) := ∀ l x, Via w l x → l.length < q

-- A route in the alpha word can be changed to any response, even if
-- many original sites have identical images in the beta labeling.
theorem replace {p q : Nat} {K : List Bool → Nat → Prop}
    (alpha beta : Nat → Word) (w : Word)
    (bound : ∀ z, Low (p+1) (alpha z))
    (top : ∀ z, HasTop (beta z)) (safe : Good K q (subst beta w))
    (l : List Bool) (x : Nat) (h : Via (subst alpha w) l x)
    (big : p+q+1 < l.length) :
    ∃ (z : Nat) (f a : List Bool), l = f++a ∧ a.length ≤ p ∧ q+1 < f.length ∧
        Via (alpha z) a x ∧ HasTop (beta z) ∧
        ∀ b y, Via (beta z) b y → K (f++b) y := by
  obtain ⟨z,f,a,r,ra,rfl⟩ := (factor alpha w l x).mp h
  have ha := bound z a x ra
  rw [List.length_append] at big
  refine ⟨z,f,a,rfl,by omega,by omega,ra,top z,?_⟩
  intro b y hb
  apply safe _ _ ((factor beta w _ _).mpr ⟨z,f,b,r,hb,rfl⟩)
  rw [List.length_append]; omega

variable {K : List Bool → Nat → Prop} {q : Nat}
theorem merge {a b : Word} (ha : Good K q a) (hb : Good K q b) :
    Good K q (cat a b) := by
  intro l x h n; rcases h with h|h
  · exact ha l x h n
  · exact hb l x h n
theorem emit (b : Bool) {w : Word} (h : Low q w) : Good K q (wrap b w) := by
  rintro _ x ⟨l,rfl,r⟩ big
  have := h l x r; simp only [List.length_cons] at big; omega
#print axioms factor
#print axioms replace

inductive Tree where
  | v (w : Word) (i : Nat)
  | lam (w : Word) (body : Tree)
  | app (w : Word) (fn arg : Tree)
open Tree

def put (a : Word) : Tree → Tree
  | v w i => v (cat a w) i
  | lam w t => lam (cat a w) t
  | app w f t => app (cat a w) f t

def lift (n d : Nat) : Tree → Tree
  | v w i => v w (if i < d then i else i+n)
  | lam w t => lam w (lift n (d+1) t)
  | app w f t => app w (lift n d f) (lift n d t)

def sub (x : Tree) (b : Word) (d : Nat) : Tree → Tree
  | v w i => if i=d then put (cat w (wrap true b)) (lift d 0 x)
      else v w (if i < d then i else i-1)
  | lam w t => lam w (sub x b (d+1) t)
  | app w f t => app w (sub x b d f) (sub x b d t)

def fire (a b : Word) (f x : Tree) :=
  put (cat a (wrap false b)) (sub x b 0 f)

inductive Red (P : Word → Prop) : Tree → Tree → Prop
 | beta (a b : Word) (f x : Tree) : P b →
    Red P (app a (lam b f) x) (fire a b f x)
 | under {f g : Tree} (a : Word) : Red P f g → Red P (lam a f) (lam a g)
 | left {f g : Tree} (a : Word) (x : Tree) : Red P f g → Red P (app a f x) (app a g x)
 | right {f g : Tree} (a : Word) (x : Tree) : Red P f g → Red P (app a x f) (app a x g)
inductive Star (P : Word → Prop) : Tree → Tree → Prop
 | refl (a : Tree) : Star P a a
 | snoc {a b c : Tree} : Star P a b → Red P b c → Star P a c

def All (P : Word → Prop) : Tree → Prop
 | v w _ => P w
 | lam w t => P w ∧ All P t
 | app w f x => P w ∧ All P f ∧ All P x

variable {P : Word → Prop}
theorem pref {a : Word} (ha : Good K q a) {t : Tree} (h : All (Good K q) t) :
    All (Good K q) (put a t) := by
  cases t with
  | v => exact merge ha h
  | lam => exact ⟨merge ha h.1,h.2⟩
  | app => exact ⟨merge ha h.1,h.2⟩

theorem raiseAll (n d : Nat) {t : Tree} (h : All P t) : All P (lift n d t) := by
  induction t generalizing d with
  | v => exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a b => exact ⟨h.1,a _ h.2.1,b _ h.2.2⟩

theorem insert {x : Tree} (hx : All (Good K q) x) {b : Word} (hb : Low q b)
    (d : Nat) {t : Tree} (h : All (Good K q) t) :
    All (Good K q) (sub x b d t) := by
  induction t generalizing d with
  | v w i =>
    simp only [sub]; split
    · exact pref (merge h (emit true hb)) (raiseAll _ _ hx)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a c => exact ⟨h.1,a _ h.2.1,c _ h.2.2⟩

theorem advance {x y : Tree} (s : Red (Low q) x y) (h : All (Good K q) x) :
    All (Good K q) y := by
  induction s with
  | beta a b f x low =>
    exact pref (merge h.1 (emit false low)) (insert h.2.2 low 0 h.2.1.2)
  | under _ _ ih => exact ⟨h.1,ih h.2⟩
  | left _ _ _ ih => exact ⟨h.1,ih h.2.1,h.2.2⟩
  | right _ _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem preserve {x y : Tree} (s : Star (Low q) x y) (h : All (Good K q) x) :
    All (Good K q) y := by
  induction s with
  | refl => exact h
  | snoc _ r ih => exact advance r ih

variable (g : Nat → Word)
def relabel : Tree → Tree
 | v w i => v (subst g w) i
 | lam w t => lam (subst g w) (relabel t)
 | app w f t => app (subst g w) (relabel f) (relabel t)

theorem putMap (a : Word) (t : Tree) :
  relabel g (put a t) = put (subst g a) (relabel g t) := by cases t <;> rfl

theorem liftMap (n d : Nat) (t : Tree) :
  relabel g (lift n d t) = lift n d (relabel g t) := by
  induction t generalizing d <;> simp_all [lift,relabel]

theorem subMap (x : Tree) (b : Word) (d : Nat) (t : Tree) :
  relabel g (sub x b d t) = sub (relabel g x) (subst g b) d (relabel g t) := by
  induction t generalizing d with
  | v w i =>
    simp only [sub,relabel]; split
    · rw [putMap,liftMap]; rfl
    · rfl
  | lam w t ih => simp only [relabel,sub,ih]
  | app w f t ih jh => simp only [relabel,sub,ih,jh]

theorem commute {x y : Tree} (s : Red P x y) :
    Red (fun _ => True) (relabel g x) (relabel g y) := by
  induction s with
  | beta a b f x _ =>
    rw [fire,putMap,subMap]
    exact .beta _ _ _ _ trivial
  | under a _ ih => exact .under _ ih
  | left a x _ ih => exact .left _ _ ih
  | right a x _ ih => exact .right _ _ ih

theorem replay {x y : Tree} (s : Star P x y) :
    Star (fun _ => True) (relabel g x) (relabel g y) := by
  induction s with
  | refl => exact .refl _
  | snoc _ r ih => exact .snoc ih (commute g r)
#print axioms preserve
#print axioms replay
end Reset
namespace Reset
open Word Tree
-- Run a vertical script on fresh integers. Subst g gives actual written
-- labels. A route longer than q survives a WHOLE direct source occurrence.
variable (g : Nat → Word) (q : Nat)

def Fresh : Word → Prop
 | leaf _ => True
 | cat a b => Fresh a ∧ Fresh b
 | wrap _ u => Low q (subst g u)

theorem direct {w : Word} (ok : Fresh g q w) {l : List Bool} {x : Nat}
    (r : Via (subst g w) l x) (big : q < l.length) :
    ∃ z, Via w [] z ∧ Via (g z) l x := by
  induction w generalizing l with
  | leaf n => exact ⟨n,⟨rfl,rfl⟩,r⟩
  | cat a b ha hb =>
    rw [subst,Via] at r
    rcases r with r | r
    · obtain ⟨z,h,t⟩ := ha ok.1 r big
      exact ⟨z,Or.inl h,t⟩
    · obtain ⟨z,h,t⟩ := hb ok.2 r big
      exact ⟨z,Or.inr h,t⟩
  | wrap b u ih =>
    rw [subst,Via] at r
    obtain ⟨a,rfl,v⟩ := r
    have := (show Low q (subst g u) from ok) a x v
    rw [List.length_cons] at big
    omega

theorem freshPut {a : Word} {t : Tree} (ha : Fresh g q a)
    (ht : All (Fresh g q) t) : All (Fresh g q) (put a t) := by
  cases t with
  | v => exact ⟨ha,ht⟩
  | lam => exact ⟨⟨ha,ht.1⟩,ht.2⟩
  | app => exact ⟨⟨ha,ht.1⟩,ht.2⟩

theorem freshSub {x : Tree} (hx : All (Fresh g q) x) {b : Word}
    (hb : Low q (subst g b)) (d : Nat) {t : Tree} (h : All (Fresh g q) t) :
    All (Fresh g q) (sub x b d t) := by
  induction t generalizing d with
  | v w i =>
    simp only [sub]; split
    · exact freshPut g q ⟨h,hb⟩ (raiseAll _ _ hx)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a c => exact ⟨h.1,a _ h.2.1,c _ h.2.2⟩

theorem freshStep {x y : Tree} (s : Red (fun b => Low q (subst g b)) x y)
    (h : All (Fresh g q) x) : All (Fresh g q) y := by
  induction s with
  | beta a b f x low =>
    exact freshPut g q ⟨h.1,low⟩ (freshSub g q h.2.2 low 0 h.2.1.2)
  | under _ _ ih => exact ⟨h.1,ih h.2⟩
  | left _ _ _ ih => exact ⟨h.1,ih h.2.1,h.2.2⟩
  | right _ _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem freshStar {x y : Tree} (s : Star (fun b => Low q (subst g b)) x y)
    (h : All (Fresh g q) x) : All (Fresh g q) y := by
  induction s with
  | refl => exact h
  | snoc _ r ih => exact freshStep g q r ih

-- If u is a direct contributor to a field word, every route in the
-- substituted word at u is a route in that field word, even if copied.
theorem directFlow {w : Word} {z : Nat} {l : List Bool} {x : Nat}
    (h : Via w [] z) (r : Via (g z) l x) : Via (subst g w) l x :=
  (factor g w l x).mpr ⟨z,[],l,h,r,rfl⟩

-- The two views of one node of u_k. h and fresh refer to the SAME
-- position. The resulting U node z is forced, before choosing a response.
theorem liveStep {p : Nat} {gU alpha beta : Nat → Word}
    {field : Word} {site x : Nat} {l : List Bool} {w : Word}
    (live : Via field [] site) (h : Via (subst alpha (gU site)) l x)
    (bound : ∀ z, Low (p+1) (alpha z))
    (top : ∀ z, HasTop (beta z))
    (align : ∀ l x, Via (subst beta (gU site)) l x ↔ Via (subst g w) l x)
    (fresh : Fresh g q w) (big : p+q+1 < l.length) :
    ∃ (z : Nat) (f a : List Bool), l = f++a ∧ a.length ≤ p ∧ q+1 < f.length ∧
        Via (alpha z) a x ∧ Via (subst gU field) f z ∧ HasTop (beta z) ∧
        ∀ b y, Via (beta z) b y → ∃ t, Via w [] t ∧ Via (g t) (f++b) y := by
  obtain ⟨z,f,a,r,ra,rfl⟩ := (factor alpha (gU site) l x).mp h
  have ha := bound z a x ra
  rw [List.length_append] at big
  refine ⟨z,f,a,rfl,by omega,by omega,ra,directFlow gU live r,top z,?_⟩
  intro b y hb
  apply direct g q fresh
  · apply (align _ _).mp
    exact (factor beta _ _ _).mpr ⟨z,f,b,r,hb,rfl⟩
  · rw [List.length_append]; omega

-- A particular predecessor is at the same physical site of the composed continuation.
theorem predecessor {field : Word} {hB : Nat → Word} {site t : Nat}
    (live : Via field [] site) (ht : Via (hB site) [] t) :
    Via (subst hB field) [] t := directFlow hB live ht

#print axioms predecessor
#print axioms freshStar
#print axioms liveStep
#print axioms directFlow
end Reset
namespace RepeatExit
-- The first b-crossing occurs before the exit. Ceil(p/8) ≤ p suffices.
theorem crossing {j r b p q d h l i t before : Nat} (big : b+2*p+q+4 < i)
    (J : j ≤ r) (pre : before+1 ≤ j+b-1)
    (jump : t ≤ before+p) (rise : j+b ≤ t)
    (floorBound : j=r → i+r ≤ t+d)
    (cost : d ≤ p) (len : l ≤ h+d+1) :
    j < r ∧ l+t-j ≤ h+b+2*p+1 ∧ h+b+2*p+2 < h+i+1 := by
  omega

-- A bounded number of steps can violate the potential inequality.
-- The loss on each such step is ≤p, the potential jump is ≤N.
inductive Run {V : Type} (w : V → Nat) (p cut : Nat) :
    Nat → Nat → V → Nat → Prop
 | done {k v d} : d ≤ cut → Run w p cut k 0 v d
 | ordinary {k c v u d d' a b} : d+b=d'+a → w v + a ≤ w u + b + 8 →
     Run w p cut k c u d' → Run w p cut (k+1) c v d
 | exceptional {k c v u d d' a b} : d+b=d'+a → a ≤ p →
     Run w p cut k c u d' → Run w p cut (k+1) (c+1) v d

theorem toll {V : Type} (w : V → Nat) (N : Nat) (lim : ∀ v, w v ≤ N)
    {k c p cut d : Nat} {v : V} (h : Run w p cut k c v d) :
    w v + d ≤ N+cut+8*k+c*(N+p) := by
  induction h with
  | @done k v d small => have := lim v; omega
  | ordinary loss edge _ ih => omega
  | @exceptional k c v u d d' a b loss cap _ ih =>
    rw [Nat.add_mul, Nat.one_mul]
    have := lim v
    omega

theorem impossible {V : Type} (w : V → Nat) {N p q j t b m c : Nat}
    (lim : ∀ v, w v ≤ N) (jpos : 1 ≤ j) (rise : j+b ≤ t)
    (budget : c ≤ m) (room : N+p+q+m*(N+p) < 8*b)
    {v : V} (h : Run w p (p+q+1) (j-1) c v (1+8*(t-1))) : False := by
  have := toll w N lim h
  have := Nat.mul_le_mul_right (N+p) budget
  omega

theorem fourth (n : Nat) (large : 46 ≤ n) : n^4 ≤ 2^(n-n/2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 48
    · have : n=46 ∨ n=47 := by omega
      rcases this with rfl|rfl <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2, by omega⟩
    have old := ih k (by omega) (by omega)
    have h1 := Nat.pow_le_pow_left (show 8*(k+2) ≤ 9*k by omega) 4
    rw [Nat.mul_pow,Nat.mul_pow] at h1
    rw [show k+2-(k+2)/2=(k-k/2)+1 by omega, Nat.pow_succ 2 (k-k/2)]
    omega

theorem allowance {n i p q : Nat} (large : 47 ≤ n)
    (idx : 2^n ≤ i+1) (bits : p+q ≤ n) :
    let N := 2*n^3
    let B := 2^(n/2)
    N+p+q+(n*B)*(N+p) < 8*(i/2) ∧ i/2+2*p+q+4 < i := by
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
  rw [←h3] at hx
  omega

#print axioms crossing
#print axioms impossible
#print axioms allowance
end RepeatExit

namespace RepeatExit
-- The list contains one occurrence number per discarded edge, in walk
-- order. Each such edge has a distinct layer k+c−1.
theorem discarded (L : List Nat) (n B : Nat)
    (small : ∀ z ∈ L, z < n) (visits : ∀ z, L.count z ≤ B) :
    L.length ≤ n*B := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons h t => exact False.elim (Nat.not_lt_zero h (small _ (by simp)))
  | succ n ih =>
    let K := L.filter (fun z => z != n)
    have lower : ∀ z ∈ K, z < n := by
      intro z hz
      have := List.mem_filter.mp hz
      have hz1 := small z this.1
      have hn : z ≠ n := by simpa using this.2
      omega
    have lowCount : ∀ z, K.count z ≤ B := by
      intro z
      apply Nat.le_trans _ (visits z)
      exact (List.filter_sublist (p:=fun x => x != n) (l:=L)).count_le z
    have split : K.length + L.count n = L.length := by
      clear visits small lower lowCount
      unfold K
      induction L with
      | nil => simp
      | cons x L h =>
        by_cases hx : x=n
        · subst x; simp;omega
        · simp [hx];omega
    have a := ih K lower lowCount
    have b := visits n
    rw [Nat.succ_mul]
    omega

-- At p=9 enough surplus remains even with all discarded U sites.
theorem window (n b q B : Nat) (size : 2 ≤ n)
    (room : 2*n^3+9+q+(n*B)*(2*n^3+9) < 8*b) :
    n*B < (8*b-(9+q))/8 := by
  have : 8 ≤ n^3 := Nat.pow_le_pow_left size 3
  rw [Nat.mul_add] at room
  omega
#print axioms discarded
#print axioms window
end RepeatExit
namespace Reset
open Word Tree
variable (ok : Nat → Prop)
def Supported : Word → Prop
 | leaf n => ok n
 | cat a b => Supported a ∧ Supported b
 | wrap _ u => Supported u

theorem valid {w : Word} {x : Nat} {l : List Bool}
    (s : Supported ok w) (r : Via w l x) : ok x := by
  induction w generalizing l with
  | leaf n => rw [Via] at r; rw [r.2]; exact s
  | cat a b ha hb =>
    rw [Via] at r
    exact r.elim (ha s.1) (hb s.2)
  | wrap b u ih =>
    rw [Via] at r
    obtain ⟨_,_,v⟩ := r
    exact ih s v

variable {P : Word → Prop}
theorem supportPut {a : Word} {t : Tree} (ha : Supported ok a)
    (ht : All (Supported ok) t) : All (Supported ok) (put a t) := by
  cases t with
  | v => exact ⟨ha,ht⟩
  | lam => exact ⟨⟨ha,ht.1⟩,ht.2⟩
  | app => exact ⟨⟨ha,ht.1⟩,ht.2⟩

theorem supportSub {x : Tree} (hx : All (Supported ok) x) {b : Word}
    (hb : Supported ok b) (d : Nat) {t : Tree} (h : All (Supported ok) t) :
    All (Supported ok) (sub x b d t) := by
  induction t generalizing d with
  | v w i =>
    simp only [sub]; split
    · exact supportPut ok ⟨h,hb⟩ (raiseAll _ _ hx)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ a c => exact ⟨h.1,a _ h.2.1,c _ h.2.2⟩

theorem supportStep {x y : Tree} (s : Red P x y)
    (h : All (Supported ok) x) : All (Supported ok) y := by
  induction s with
  | beta a b f x low =>
    exact supportPut ok ⟨h.1,h.2.1.1⟩ (supportSub ok h.2.2 h.2.1.1 0 h.2.1.2)
  | under _ _ ih => exact ⟨h.1,ih h.2⟩
  | left _ _ _ ih => exact ⟨h.1,ih h.2.1,h.2.2⟩
  | right _ _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem supportStar {x y : Tree} (s : Star P x y)
    (h : All (Supported ok) x) : All (Supported ok) y := by
  induction s with
  | refl => exact h
  | snoc _ r ih => exact supportStep ok r ih

variable (g : Nat → Word) (q : Nat)

-- Numbers of the three fresh scripts belong to their actual domains.
-- Only the table on Mid is needed. The predecessor contributes to
-- the composed word at the exact same final field position.
theorem actualStep {p : Nat} {gU alpha beta hB : Nat → Word}
    {field : Word} {site x : Nat} {l : List Bool}
    (Us Mid Prev : Nat → Prop)
    (fieldSupport : Supported Mid field)
    (uSupport : ∀ i, Mid i → Supported Us (gU i))
    (bSupport : ∀ i, Mid i → Supported Prev (hB i))
    (live : Via field [] site) (h : Via (subst alpha (gU site)) l x)
    (bound : ∀ z, Low (p+1) (alpha z))
    (top : ∀ z, HasTop (beta z))
    (align : ∀ l x, Via (subst beta (gU site)) l x ↔ Via (subst g (hB site)) l x)
    (fresh : Fresh g q (hB site)) (big : p+q+1 < l.length) :
    Mid site ∧ ∃ (z : Nat) (f a : List Bool), Us z ∧ l = f++a ∧ a.length ≤ p ∧
        q+1 < f.length ∧ Via (alpha z) a x ∧ Via (subst gU field) f z ∧
        HasTop (beta z) ∧ ∀ b y, Via (beta z) b y →
          ∃ t, Prev t ∧ Via (hB site) [] t ∧ Via (subst hB field) [] t ∧ Via (g t) (f++b) y := by
  have sm := valid Mid fieldSupport live
  obtain ⟨z,f,a,r,ra,rfl⟩ := (factor alpha (gU site) l x).mp h
  have ha := bound z a x ra
  rw [List.length_append] at big
  refine ⟨sm,z,f,a,valid Us (uSupport site sm) r,rfl,by omega,by omega,ra,
    directFlow gU live r,top z,?_⟩
  intro b y hb
  have via := (align (f++b) y).mp
    ((factor beta _ _ _).mpr ⟨z,f,b,r,hb,rfl⟩)
  obtain ⟨t,ht,rt⟩ := direct g q fresh via (by rw [List.length_append]; omega)
  exact ⟨t,valid Prev (bSupport site sm) ht,ht,predecessor live ht,rt⟩

#print axioms supportStar
#print axioms valid
#print axioms actualStep
end Reset
namespace RepeatExit
theorem depthAllowance {n i p q : Nat} (large : 47 ≤ n)
    (idx : 2^n ≤ i+1) (bits : p+q ≤ n) :
    let N := 2*n^3
    let B := 2^(n/2)
    N+p+q+(n*B)*(N+p) < 8*(i/2-2*n*B) ∧ i/2+2*p+q+4 < i := by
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

-- Index a of an actual paid start, within the last 2*n*B+1.
theorem locate {j t width b : Nat} (rise : j+b ≤ t) (room : width < b)
    (J : 0 < j) {u : Nat} (pick : u ≤ width) :
    2 ≤ t-u ∧ j+(b-width) ≤ t-u := by omega

-- The deletion list collects the first and last
-- B hits for each site. A bad depth is charged to a single site.
-- Direct finite-list union version. Extra duplicates may remain.
theorem escapes (cost : Nat) (keys : List Nat) (emissions : Nat → List Nat)
    (cap : ∀ z, (emissions z).length ≤ cost) :
    (keys.flatMap emissions).length ≤ keys.length*cost := by
  induction keys with
  | nil => simp
  | cons z keys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := cap z
    omega

theorem absent {w : Nat} (L : List Nat) (short : L.length ≤ w) :
    ∃ a : Nat, a ≤ w ∧ a ∉ L := by
  apply Classical.byContradiction
  intro h
  have sub : ∀ a ∈ List.range (w+1), a ∈ L := by
    intro a ha
    apply Classical.byContradiction
    intro bad
    exact h ⟨a, Nat.le_of_lt_succ (List.mem_range.mp ha),bad⟩
  have bound := List.Nodup.length_le_of_subset (List.nodup_range (n:=w+1)) sub
  rw [List.length_range] at bound
  omega
#print axioms depthAllowance
#print axioms locate
#print axioms escapes
#print axioms absent
end RepeatExit
namespace PaidTail

-- One delivery corner contains a witness for a packet p
-- and m currently remaining old fields. A new printed child
-- costs u≥1 fields. On agreement with a front the input cost
-- is bounded on both sides. No bound on w by the original i.
variable {P : Type} (atPacket : P → Nat → Prop)
  (atInput : P → Nat → Nat → Prop) (floor : Nat)
def OneMove (p : P) (m : Nat) : Prop :=
  (∃ w cost, atInput p w cost ∧ floor ≤ w+1+cost ∧ w+1+cost ≤ m) ∨
  (∃ next u, 1 ≤ u ∧ u ≤ m ∧ atPacket next (m-u) ∧ floor ≤ m-u)

theorem descend (step : ∀ p m, atPacket p m → OneMove atPacket atInput floor p m)
    (H : Nat) (p : P) (start : atPacket p H) :
    ∃ (q : P) (D w cost : Nat), atInput q w cost ∧
        D+floor ≤ H ∧ floor ≤ w+1+cost ∧ D+w+1+cost ≤ H := by
  induction H using Nat.strongRecOn generalizing p with
  | ind H ih =>
    rcases step p H start with ⟨w,c,a,b,d⟩ | ⟨next,u,l,k,m,_⟩
    · exact ⟨p,0,w,c,a,by omega,b,by omega⟩
    · obtain ⟨q,D,w,c,a,b,d,e⟩ := ih (H-u) (by omega) next m
      exact ⟨q,u+D,w,c,a,by omega,d,by omega⟩

-- Number of charged blocks with ≥2 starts in the last floor
-- fields after removing the last block.
def many : List Nat → Nat
 | [] => 0
 | x::xs => (if 2 ≤ x then 1 else 0) + many xs

theorem charges (p : Nat) (xs : List Nat)
    (cap : ∀ x ∈ xs, x ≤ p+1) :
    xs.sum ≤ xs.length + p * many xs := by
  induction xs with
  | nil => simp [many]
  | cons x xs ih =>
    have h := ih (fun y hy => cap y (by simp [hy]))
    have := cap x (by simp)
    rw [List.sum_cons, List.length_cons, many, Nat.mul_add]
    split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega

theorem counted {h i r l t p extra last : Nat} {xs : List Nat}
    (marked : r ≤ l) (first : l ≤ h+p+1)
    (exitPaid : h+i+1+r ≤ l+t)
    (blocks : xs.length+1 = r) (cap : ∀ x ∈ xs, x ≤ extra+1)
    (cut : xs.sum+last=min t (h+i+1)) (back : last ≤ p) :
    i ≤ 2*p + extra * many xs := by
  have := charges extra xs cap
  omega

-- At most one pair straddles the boundary. The class list records
-- the side and four actual selection or node numbers per retained pair.
theorem repeated {n i p extra count : Nat} (cost : i ≤ 2*p + extra*count)
    (bound : extra ≤ p) (L : List Nat) (keep : count ≤ L.length+1)
    (idx : ∀ z ∈ L, z < 2*n^4) (K : Nat)
    (small : ∀ z, L.count z ≤ K) :
    i ≤ 3*p + extra*(2*n^4*K) := by
  have lim := RepeatExit.discarded L (2*n^4) K idx small
  have factor := Nat.mul_le_mul_left extra (show count ≤ 2*n^4*K+1 by omega)
  rw [Nat.mul_add, Nat.mul_one] at factor
  omega

-- Last two starts end at a and a', with depth gap ≥2.
theorem oneSplit (start a b split : Nat) (sep : a+2 ≤ b)
    (second : split < start+a) :
    split < start+b-1 := by omega

theorem fit (D f H u : Nat) (kept : D+f ≤ H)
    (tail : H < u+f) : D < u := by omega

theorem capNine (t : Nat) (two : 2 ≤ t)
    (first last : Nat) (f : 1 ≤ first) (l : last ≤ 9)
    (spacing : first+8*(t-1) ≤ last) :
    first=1 ∧ last=9 ∧ t=2 := by omega

#print axioms descend
#print axioms counted
#print axioms repeated
#print axioms oneSplit
#print axioms fit
#print axioms capNine
end PaidTail
namespace Reset
open Word Tree
-- I or a term starting with at least two lambdas.
def Safe : Tree → Prop
 | lam _ (v _ 0) => True
 | lam _ (lam _ _) => True
 | _ => False

theorem safeLift {t : Tree} (h : Safe t) (n d : Nat) : Safe (lift n d t) := by
  match t with
  | lam a (v b 0) => simp [lift,Safe]
  | lam a (lam b t) => trivial
  | lam a (v b (_+1)) => exact False.elim h
  | lam a (app _ _ _) => exact False.elim h
  | app _ _ _ => exact False.elim h
  | v _ _ => exact False.elim h

theorem safeSub {t : Tree} (h : Safe t) (x : Tree) (b : Word) (d : Nat) :
    Safe (sub x b d t) := by
  match t with
  | lam a (v w 0) => simp [sub,Safe]
  | lam a (lam w t) => trivial
  | lam a (v w (_+1)) => exact False.elim h
  | lam a (app _ _ _) => exact False.elim h
  | app _ _ _ => exact False.elim h
  | v _ _ => exact False.elim h

theorem safePut {t : Tree} (h : Safe t) (x : Word) : Safe (put x t) := by
  match t with
  | lam a (v w 0) => trivial
  | lam a (lam w t) => trivial
  | lam a (v w (_+1)) => exact False.elim h
  | lam a (app _ _ _) => exact False.elim h
  | app _ _ _ => exact False.elim h
  | v _ _ => exact False.elim h

theorem safeReduce {x y : Tree} {P : Word → Prop} (h : Safe x)
    (s : Red P x y) : Safe y := by
  cases s with
  | beta => exact False.elim h
  | left => exact False.elim h
  | right => exact False.elim h
  | under a sr =>
    cases sr with
    | under => trivial
    | beta => exact False.elim h
    | left => exact False.elim h
    | right => exact False.elim h

inductive Trace : Tree → Tree → Prop
 | refl (a : Tree) : Trace a a
 | rename {a b : Tree} (n d : Nat) : Trace a b → Trace a (lift n d b)
 | supply {a b : Tree} (arg : Tree) (w : Word) (d : Nat) : Trace a b → Trace a (sub arg w d b)
 | prefixWord {a b : Tree} (w : Word) : Trace a b → Trace a (put w b)
 | inside {a b c : Tree} : Trace a b → Red (fun _ => True) b c → Trace a c

theorem keeps {a b : Tree} (s : Trace a b) (h : Safe a) : Safe b := by
  induction s with
  | refl => exact h
  | rename n d _ ih => exact safeLift ih n d
  | supply x w d _ ih => exact safeSub ih x w d
  | prefixWord w _ ih => exact safePut ih w
  | inside _ r ih => exact safeReduce ih r

-- Each literal B has a single lambda with application body.
theorem nonfree {x y : Tree} {a b c d : Word} {f g h k : Tree}
    (left : Trace x (lam a (app b f g))) (right : Trace y (lam c (app d h k))) :
    ¬(Safe x ∨ Safe y) := by
  rintro (s|s)
  · exact keeps left s
  · exact keeps right s

-- The marked operator bit at a top R on the actual application
-- cannot come from an unused number or a nested host.
theorem markedOrigin {w : Word} {g : Nat → Word} {tag : Nat}
    (ok : Nat → Prop) (dom : Supported ok w)
    (spent : ∀ i, ok i → ¬ Via (g i) [] tag)
    (seen : Via (subst g w) [false] tag) :
    ∃ i, ok i ∧ Via w [] i ∧ Via (g i) [false] tag := by
  obtain ⟨i,f,a,r,ra,eq⟩ := (factor g w _ _).mp seen
  have real := valid ok dom r
  cases f with
  | nil =>
    simp at eq
    exact ⟨i,real,r,eq.symm ▸ ra⟩
  | cons h t =>
    simp at eq
    exact (spent i real (eq.2.2 ▸ ra)).elim

#print axioms nonfree
#print axioms markedOrigin
end Reset
namespace PaidTail
-- Accepted T codes start with 10. base is the first shortlex rank
-- for the fixed prefix through the last marked source. cap is 2^(bits(T)-2).
theorem separated {lo hi loBase hiBase loVal hiVal a b v w : Nat}
    (l : lo=loBase+2*2^a+loVal)
    (h : hi=hiBase+2*2^b+hiVal)
    (part : loBase+4*2^a ≤ hiBase)
    (small : loVal<2^a)
    (rank : v+hi ≤ w+lo) :
    v+2^a+2*2^b < w := by omega

theorem increase (a : Nat) : a<2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ]
    omega

-- old prefix of length W-v lasting to the written endpoint is impossible.
theorem preload {v W a b : Nat} (gap : v+2^a+2*2^b < W)
    (printed : W ≤ v+a) : False := by
  have := increase a
  omega

theorem earlier {w i h other a b : Nat}
    (gap : w+2^a+2*2^b < i)
    (minimum : h+i ≤ other+w) :
    h+2^a+2*2^b < other := by omega

theorem later {w i h other a b delta D : Nat}
    (gap : i+2^a+2*2^b < w)
    (actual : D+w+other ≤ h+i+delta) :
    D+other+2^a+2*2^b < h+delta := by omega

#print axioms separated
#print axioms preload
#print axioms earlier
#print axioms later
end PaidTail
namespace Reset
open Tree Word
def root : Tree → Word
 | v w _ | lam w _ | app w _ _ => w

def AtNodes (Q : Tree → Prop) : Tree → Prop
 | v w i => Q (v w i)
 | lam w t => Q (lam w t) ∧ AtNodes Q t
 | app w t s => Q (app w t s) ∧ AtNodes Q t ∧ AtNodes Q s

variable (tag : Nat) (source : Tree)
def AtRoot (x : Tree) := Via (root x) [] tag → Trace source x
abbrev Tracked (x : Tree) := AtNodes (AtRoot tag source) x

theorem rootAt {t : Tree} (h : Tracked tag source t) : AtRoot tag source t := by
  cases t with
  | v => exact h
  | lam => exact h.1
  | app => exact h.1

theorem pass {t s : Tree} (step : Trace t s)
    (h : Tracked tag source t) (same : ∀ i, Via (root s) [] i → Via (root t) [] i) :
    AtRoot tag source s := by
  have compose {x y : Tree} (r : Trace x y) (a : Trace source x) : Trace source y := by
    induction r with
    | refl => exact a
    | rename n d _ ih => exact .rename n d ih
    | supply z b d _ ih => exact .supply z b d ih
    | prefixWord w _ ih => exact .prefixWord w ih
    | inside _ red ih => exact .inside ih red
  exact fun v => compose step (rootAt tag source h (same tag v))

theorem liftRoot (n d : Nat) (t : Tree) : root (lift n d t) = root t := by cases t <;> rfl

theorem trackLift (n d : Nat) {t : Tree} (h : Tracked tag source t) :
    Tracked tag source (lift n d t) := by
  have top (s : Tree) (d : Nat) (tr : Tracked tag source s) :
      AtRoot tag source (lift n d s) :=
    pass tag source (.rename n d (.refl s)) tr (by rw [liftRoot];exact fun _ v => v)
  induction t generalizing d with
  | v => exact top _ _ h
  | lam _ _ ih => exact ⟨top _ _ h,ih _ h.2⟩
  | app _ _ _ l r => exact ⟨top _ _ h,l _ h.2.1,r _ h.2.2⟩

theorem putRoot (w : Word) (t : Tree) : root (put w t) = cat w (root t) := by
  cases t <;> rfl

theorem trackPut (w : Word) {t : Tree} (h : Tracked tag source t)
    (new : Via w [] tag → Trace source (put w t)) :
    Tracked tag source (put w t) := by
  have top : AtRoot tag source (put w t) := by
    unfold AtRoot; rw [putRoot,Via]
    exact fun v => v.elim new (fun r => .prefixWord w (rootAt tag source h r))
  cases t with
  | v => exact top
  | lam => exact ⟨top,h.2⟩
  | app => exact ⟨top,h.2.1,h.2.2⟩

theorem noWrap {w b : Word} {k : Bool} (h : Via (cat w (wrap k b)) [] tag) :
    Via w [] tag := by
  rcases h with h | ⟨l,e,_⟩
  · exact h
  · cases e

theorem trackSub (b : Word) {x : Tree} (hx : Tracked tag source x)
    (d : Nat) {t : Tree} (h : Tracked tag source t) :
    Tracked tag source (sub x b d t) := by
  induction t generalizing d with
  | v w i =>
    have get (a : Via w [] tag) := Trace.supply x b d (rootAt tag source h a)
    simp only [sub] at get ⊢
    split <;> rename_i eq
    · simp [eq] at get
      exact trackPut tag source _ (trackLift tag source d 0 hx) (fun v => get (noWrap tag v))
    · simp [eq] at get
      exact get
  | lam w t ih =>
    exact ⟨fun v => .supply x b d (h.1 v),ih _ h.2⟩
  | app w f t ih jh =>
    exact ⟨fun v => .supply x b d (h.1 v),ih _ h.2.1,jh _ h.2.2⟩

theorem trackStep {x y : Tree} (r : Red (fun _ => True) x y)
    (h : Tracked tag source x) : Tracked tag source y := by
  induction r with
  | beta a b f x _ =>
    exact trackPut tag source _ (trackSub tag source b h.2.2 0 h.2.1.2)
      (fun v => .inside (h.1 (noWrap tag v)) (.beta _ _ _ _ trivial))
  | under a r ih => exact ⟨fun v => .inside (h.1 v) (.under a r),ih h.2⟩
  | left a t r ih => exact ⟨fun v => .inside (h.1 v) (.left a t r),ih h.2.1,h.2.2⟩
  | right a t r ih => exact ⟨fun v => .inside (h.1 v) (.right a t r),h.2.1,ih h.2.2⟩

theorem directSource {x y : Tree} (r : Star (fun _ => True) x y)
    (h : Tracked tag source x) : Tracked tag source y := by
  induction r with
  | refl => exact h
  | snoc _ r ih => exact trackStep tag source r ih

#print axioms directSource
end Reset

namespace Reset
open Tree
theorem lambdaKept {x : Tree} {a : Word} {body : Tree}
    (h : Trace (lam a body) x) : ∃ w t, x = lam w t := by
  induction h with
  | refl => exact ⟨_,_,rfl⟩
  | rename _ _ _ ih => obtain ⟨_,_,rfl⟩ := ih; exact ⟨_,_,rfl⟩
  | supply _ _ _ _ ih => obtain ⟨_,_,rfl⟩ := ih; exact ⟨_,_,rfl⟩
  | prefixWord _ _ ih => obtain ⟨_,_,rfl⟩ := ih; exact ⟨_,_,rfl⟩
  | inside _ red ih =>
    obtain ⟨_,_,rfl⟩ := ih
    cases red
    exact ⟨_,_,rfl⟩
#print axioms lambdaKept
end Reset
namespace DirectMeaning
open FrontierResearch
variable {A B : Type}

def push (env : Nat → T A) : Nat → T (Option A)
 | 0 => T.var none
 | i+1 => ren some (env i)

def read {A : Type} (env : Nat → T A) : Reset.Tree → T A
 | .v _ i => env i
 | .lam _ t => T.lam (read (push env) t)
 | .app _ f x => T.app (read env f) (read env x)

theorem readRen (env : Nat → T A) (f : A → B) (t : Reset.Tree) :
    ren f (read env t) = read (fun i => ren f (env i)) t := by
  induction t generalizing A B with
  | v => rfl
  | app _ _ _ l r => simp only [read,ren,l,r]
  | lam _ _ ih =>
    rw [read,ren,ih,read]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [push,renRen];rfl

theorem readMap (env : Nat → T A) (f : A → T B) (t : Reset.Tree) :
    sub f (read env t) = read (fun i => sub f (env i)) t := by
  induction t generalizing A B with
  | v => rfl
  | app _ _ _ l r => simp only [read,sub,l,r]
  | lam _ _ ih =>
    rw [read,sub,ih,read]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [push,subRen,renSub];rfl

def skip (env : Nat → T A) (n d i : Nat) := env (if i < d then i else i+n)

theorem readLift (env : Nat → T A) (n d : Nat) (t : Reset.Tree) :
    read env (Reset.lift n d t) = read (skip env n d) t := by
  induction t generalizing A d with
  | v => rfl
  | app _ _ _ l r => simp only [Reset.lift,read,l,r]
  | lam _ _ ih =>
    rw [Reset.lift,read,ih,read]
    congr 2
    funext i
    cases i with
    | zero => simp [skip,push]
    | succ i =>
      simp only [skip,Nat.succ_lt_succ_iff,push]
      by_cases c : i < d
      · simp only [c,if_true]
      · simp only [c,if_false]
        rw [Nat.succ_add]

theorem readPut (env : Nat → T A) (w : Reset.Word) (t : Reset.Tree) :
    read env (Reset.put w t) = read env t := by cases t <;> rfl

def splice (env : Nat → T A) (d : Nat) (x : Reset.Tree) (i : Nat) : T A :=
  if i=d then read (skip env d 0) x else env (if i<d then i else i-1)

theorem readSub (env : Nat → T A) (x : Reset.Tree) (b : Reset.Word) (d : Nat)
    (t : Reset.Tree) : read env (Reset.sub x b d t) = read (splice env d x) t := by
  induction t generalizing A d with
  | v w i =>
    simp only [Reset.sub,read,splice]; split
    · rw [readPut,readLift]
    · rfl
  | app _ _ _ l r => simp only [Reset.sub,read,l,r]
  | lam _ _ ih =>
    rw [Reset.sub,read,ih,read]
    congr 2
    funext i
    cases i with
    | zero => simp [splice,push]
    | succ i =>
      simp only [splice,Nat.succ.injEq,Nat.succ_lt_succ_iff,push]
      split
      · rw [readRen]
        congr 1
      · rename_i h
        by_cases c : i < d
        · simp only [c,if_true]
        · obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
          simp only [c, if_false, Nat.add_sub_cancel]

theorem interpret (env : Nat → T A) {x y : Reset.Tree}
    (r : Reset.Red (fun _ => True) x y) : Par (read env x) (read env y) := by
  induction r generalizing A with
  | beta a b f x _ =>
    rw [Reset.fire,readPut,readSub,read,read]
    have eq : sub (plug (read env x)) (read (push env) f) = read (splice env 0 x) f := by
      rw [readMap]
      congr 1
      funext i
      cases i with
      | zero =>
        have es : skip env 0 0 = env := by funext j; simp [skip]
        simp [splice,es,push,sub,plug]
      | succ i => simp [splice,push,cancel]
    rw [← eq]
    exact .root (.refl _) (.refl _)
  | under _ _ ih => exact .lam (ih _)
  | left _ _ _ ih => exact .app (ih env) (.refl _)
  | right _ _ _ ih => exact .app (.refl _) (ih env)

theorem realize {x y : Reset.Tree} (h : Reset.Trace x y) (env : Nat → T A) :
    ∃ src : Nat → T A, Red (read src x) (read env y) := by
  induction h generalizing env with
  | refl => exact ⟨env,.refl⟩
  | rename n d _ ih => rw [readLift];exact ih _
  | supply a w d _ ih => rw [readSub];exact ih _
  | prefixWord w _ ih => rw [readPut];exact ih _
  | inside _ r ih =>
    obtain ⟨src,old⟩ := ih env
    exact ⟨src,old.trans (.step (interpret env r) .refl)⟩

theorem directInstance {x y : Reset.Tree} {tag : Nat}
    (mark : Reset.AtRoot tag x y) (live : Reset.Via (Reset.root y) [] tag)
    (env : Nat → Closed) :
    ∃ src : Nat → Closed, Red (read src x) (read env y) :=
  realize (mark live) env
#print axioms interpret
#print axioms directInstance
end DirectMeaning
namespace Reset
open Word Tree
def noA (z : Nat) (w : Word) : Prop := ¬Via w [true] z
theorem noAdd {z : Nat} {w u : Word} (l : noA z w) (r : noA z u) :
    noA z (cat w u) := fun h => Or.elim h l r

-- Follow one whole result of a marked firing to the end of its parallel round.
-- No contractions inside the copy. A supplying ancestor has a clean other arm.
inductive Moving (z : Nat) : Tree → Tree → Prop
 | refl (a : Tree) : Moving z a a
 | liftBy {a b : Tree} (n d : Nat) : Moving z a b → Moving z a (lift n d b)
 | add {a b : Tree} {w : Word} : Moving z a b → noA z w → Moving z a (put w b)
 | supply {a b x : Tree} {w : Word} (d : Nat) :
    Moving z a b → (¬ Via w [] z) → noA z (root x) → Moving z a (sub x w d b)

theorem cleanSub {z : Nat} {x t : Tree} {w : Word} (d : Nat)
    (binder : ¬ Via w [] z) (other : noA z (root x)) (h : noA z (root t)) :
    noA z (root (sub x w d t)) := by
  cases t with
  | app | lam => exact h
  | v u i =>
    simp only [sub]; split
    · rw [putRoot,liftRoot]
      refine noAdd (noAdd h ?_) other
      rintro ⟨l,e,hv⟩
      cases e
      exact binder hv
    · exact h

theorem cleanMoved {z : Nat} {a b : Tree} (r : Moving z a b)
    (h : noA z (root a)) : noA z (root b) := by
  induction r with
  | refl => exact h
  | liftBy _ _ _ ih => rw [liftRoot];exact ih
  | add _ w ih => rw [putRoot];exact noAdd w ih
  | supply d _ hw ht ih => exact cleanSub d hw ht ih

theorem identitySupply {z : Nat} {a b : Word} {f x t : Tree}
    (appClean : noA z a) (bodyClean : noA z (root f))
    (move : Moving z (fire a b f x) t) (seen : Via (root t) [true] z) :
    ∃ c, f = v c 0 := by
  have res : noA z (cat a (wrap false b)) := by
    refine noAdd appClean ?_
    rintro ⟨_,e,_⟩
    cases e
  have must : ¬ noA z (root (sub x b 0 f)) := by
    intro ht
    refine cleanMoved move ?_ seen
    rw [fire,putRoot]
    exact noAdd res ht
  cases f with
  | v w i =>
    cases i with
    | zero => exact ⟨w,rfl⟩
    | succ => exact (must bodyClean).elim
  | lam | app => exact (must bodyClean).elim

theorem appMoved {z : Nat} {a : Word} {f g x : Tree}
    (r : Moving z (app a f g) x) : ∃ w l t, x = app w l t := by
  induction r with
  | refl => exact ⟨_,_,_,rfl⟩
  | liftBy _ _ _ ih | add _ _ ih | supply _ _ _ _ ih =>
    obtain ⟨_,_,_,rfl⟩ := ih
    exact ⟨_,_,_,rfl⟩

#print axioms identitySupply
#print axioms appMoved
end Reset
namespace Reset
open Word Tree

def Miss (j : Nat) : Tree → Prop
 | v _ i => i ≠ j
 | lam _ t => Miss (j+1) t
 | app _ f x => Miss j f ∧ Miss j x

theorem missPut {t : Tree} {j : Nat} (h : Miss j t) (w : Word) :
    Miss j (put w t) := by cases t <;> exact h

theorem missLift (t : Tree) (n d j : Nat)
    (below : j < d → Miss j t)
    (above : d+n ≤ j → Miss (j-n) t) :
    Miss j (lift n d t) := by
  induction t generalizing d j with
  | v w i =>
    simp only [Miss,lift] at *
    split <;> omega
  | lam _ f ih =>
    simp only [Miss,lift] at *
    apply ih
    · intro h; exact below (by omega)
    · intro h; rw [show j+1-n=j-n+1 by omega];exact above (by omega)
  | app _ f x l r =>
    simp only [Miss,lift] at *
    exact ⟨l _ _ (fun h => (below h).1) (fun h => (above h).1),
           r _ _ (fun h => (below h).2) (fun h => (above h).2)⟩

theorem missSub (t x : Tree) (w : Word) (d j : Nat)
    (body : Miss (if j<d then j else j+1) t)
    (arg : d ≤ j → Miss (j-d) x) :
    Miss j (sub x w d t) := by
  induction t generalizing d j with
  | v _ i =>
    simp only [sub]; split
    · exact missPut (missLift _ _ _ _ (by omega) (fun h => arg (by omega))) _
    · simp only [Miss] at *
      split <;> split at body <;> omega
  | lam _ _ ih =>
    simp only [Miss,sub] at *
    apply ih
    · rw [show (if j+1<d+1 then j+1 else j+1+1) =
            (if j<d then j else j+1)+1 by split <;> split <;> omega]
      exact body
    · intro h; rw [Nat.add_sub_add_right];exact arg (by omega)
  | app _ f x l r => exact ⟨l _ _ body.1 arg,r _ _ body.2 arg⟩

theorem missRed {t u : Tree} {P : Word → Prop} (r : Red P t u) {j : Nat}
    (h : Miss j t) : Miss j u := by
  induction r generalizing j with
  | beta a b f x _ =>
    rw [fire];apply missPut
    apply missSub
    · simpa only [Nat.not_lt_zero, if_false] using (show Miss (j+1) f from h.1)
    · intro _;exact h.2
  | left _ _ _ ih => exact ⟨ih h.1,h.2⟩
  | right _ _ _ ih => exact ⟨h.1,ih h.2⟩
  | under _ _ ih => exact ih h

theorem vacuous {b : Word} {f x : Tree} (r : Trace (lam b f) x)
    (h : Miss 0 f) : ∃ w g, x = lam w g ∧ Miss 0 g := by
  induction r with
  | refl => exact ⟨_,_,rfl,h⟩
  | rename n d _ ih =>
    obtain ⟨_,g,rfl,hg⟩ := ih
    exact ⟨_,_,rfl,missLift g n (d+1) 0 (fun _ => hg) (by omega)⟩
  | supply y w d _ ih =>
    obtain ⟨_,g,rfl,hg⟩ := ih
    exact ⟨_,_,rfl,missSub g y w (d+1) 0 hg (by omega)⟩
  | prefixWord _ _ ih =>
    obtain ⟨_,_,rfl,hg⟩ := ih; exact ⟨_,_,rfl,hg⟩
  | inside _ red ih =>
    obtain ⟨_,_,rfl,hg⟩ := ih
    cases red with
    | under _ sr => exact ⟨_,_,rfl,missRed sr hg⟩

-- A projected operator with a nonvacuous application body.
theorem activeSupply {a b c d : Word} {f u v x t : Tree} {z : Nat}
    (op : Trace (lam b f) (lam c (app d u v))) (used : ¬ Miss 0 (app d u v))
    (move : Moving z (fire a b f x) t) :
    (¬ Miss 0 f) ∧ (∃ h l r, f = app h l r) ∧ (∃ h l r, t = app h l r) := by
  have hf : ¬ Miss 0 f := by
    intro m
    obtain ⟨_,_,e,hm⟩ := vacuous op m
    cases e
    exact used hm
  refine ⟨hf,?_⟩
  cases f with
  | lam => exact (nonfree op op (.inl trivial)).elim
  | v _ i =>
    cases i with
    | zero => exact (nonfree op op (.inl trivial)).elim
    | succ => exact (hf (Nat.succ_ne_zero _)).elim
  | app => exact ⟨⟨_,_,_,rfl⟩,appMoved move⟩

#print axioms vacuous
#print axioms activeSupply
end Reset
namespace Reset
open Word Tree
variable (z : Nat)
def Flat (w : Word) : Prop := ∀ l, Via w l z → l=[]
def Shut (s : Tree) : Prop := ∀ w b, ¬ Trace s (lam w b)

theorem flatPair {w b : Word} (l : Flat z w) (r : Flat z b) : Flat z (cat w b) :=
  fun i h => Or.elim h (l i) (r i)

theorem flatBracket {w : Word} (l : Flat z w) (absent : ¬ Via w [] z) (j : Bool) :
    Flat z (wrap j w) := by
  rintro _ ⟨i,_,h⟩
  exact (absent ((l i h) ▸ h)).elim

theorem flatPut {w : Word} {x : Tree} (p : Flat z w) (q : All (Flat z) x) :
    All (Flat z) (put w x) := by
  cases x with
  | v => exact flatPair z p q
  | lam | app => exact ⟨flatPair z p q.1,q.2⟩

theorem flatSub {x : Tree} {b : Word} (p : All (Flat z) x) (q : Flat z (wrap true b))
    (d : Nat) {t : Tree} (h : All (Flat z) t) :
    All (Flat z) (sub x b d t) := by
  induction t generalizing d with
  | v =>
    simp only [sub];split
    · exact flatPut z (flatPair z h q) (raiseAll _ _ p)
    · exact h
  | lam _ _ ih => exact ⟨h.1,ih _ h.2⟩
  | app _ _ _ l r => exact ⟨h.1,l _ h.2.1,r _ h.2.2⟩

variable {s : Tree}
theorem flatStep {x y : Tree} (r : Red (fun _ => True) x y)
    (shut : Shut s) (h : Tracked z s x) (init : All (Flat z) x) :
    All (Flat z) y := by
  induction r with
  | beta a b f x _ =>
    have off : ¬ Via b [] z := fun hv => shut b f (h.2.1.1 hv)
    have ww := flatBracket z init.2.1.1 off
    exact flatPut z (flatPair z init.1 (ww false)) (flatSub z init.2.2 (ww true) _ init.2.1.2)
  | left _ _ _ ih => exact ⟨init.1,ih h.2.1 init.2.1,init.2.2⟩
  | right _ _ _ ih => exact ⟨init.1,init.2.1,ih h.2.2 init.2.2⟩
  | under _ _ ih => exact ⟨init.1,ih h.2 init.2⟩

theorem flatStar {x y : Tree} (r : Star (fun _ => True) x y)
    (shut : Shut s) (h : Tracked z s x) (init : All (Flat z) x) :
    All (Flat z) y := by
  induction r with
  | refl => exact init
  | snoc p q ih => exact flatStep z q shut (directSource z s p h) ih

open FrontierResearch in
theorem nestedNeedsLambda {x y : Tree} (r : Star (fun _ => True) x y)
    (h : Tracked z s x) (init : All (Flat z) x) (found : ¬ All (Flat z) y) :
    ∃ (src : Nat → Closed) (b : T (Option Empty)),
      FrontierResearch.Red (DirectMeaning.read src s) (T.lam b) := by
  apply Classical.byContradiction
  intro fail
  apply found
  apply flatStar z r (s := s) _ h init
  intro w f tr
  obtain ⟨src,red⟩ := DirectMeaning.realize tr (fun _ => (T.lam (T.var none) : Closed))
  exact fail ⟨src,_,red⟩
#print axioms nestedNeedsLambda
end Reset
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
namespace Needs
def X : List Bool := [true,false,false,false,false,false,true,true]
def Y : List Bool := [true,false,false,true,false,false,true,true]
def req (v w : List Bool) (i : Nat) : List Bool × Nat :=
  (((v ++ w).drop i).take 9, (((v.take i).reverse).takeWhile (fun b => !b)).length)
def pure := (List.range 8).map (req X X) ++ (List.range 8).map (req Y Y)
def mix (i : Nat) (b : Bool) := if b then req X Y i else req Y X i
def pick (a b c d : Bool) := [mix 3 a, mix 4 b, mix 5 c, mix 6 d] ++ pure
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem distinct : ∀ a b c d, (pick a b c d).Nodup := by decide

theorem twenty (Q : List Bool × Nat → Prop)
    (each : ∀ i, i<8 → Q (req X X i) ∧ Q (req Y Y i))
    (cross : ∀ i, 3≤i → i≤6 → Q (req X Y i) ∨ Q (req Y X i)) :
    ∃ L : List (List Bool × Nat), L.length = 20 ∧ L.Nodup ∧ ∀ t ∈ L, Q t := by
  have one (i : Nat) (f : 3≤i) (l : i≤6) : ∃ b, Q (mix i b) := by
    rcases cross i f l with e|e
    · exact ⟨true,e⟩
    · exact ⟨false,e⟩
  obtain ⟨a,ha⟩ := one 3 (by decide) (by decide)
  obtain ⟨b,hb⟩ := one 4 (by decide) (by decide)
  obtain ⟨c,hc⟩ := one 5 (by decide) (by decide)
  obtain ⟨d,hd⟩ := one 6 (by decide) (by decide)
  refine ⟨pick a b c d, rfl,distinct a b c d,?_⟩
  intro t ht
  simp only [pick,pure,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range] at ht
  rcases ht with (rfl|rfl|rfl|rfl) | (⟨i,f,rfl⟩|⟨i,f,rfl⟩)
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact (each i f).1
  · exact (each i f).2

#print axioms twenty
end Needs
namespace Supply
open Reset DirectMeaning FrontierResearch
def hit {A : Type} (a : A) : T A → Prop
 | .var b => b = a
 | .lam t => hit (some a) t
 | .app u v => hit a u ∨ hit a v

theorem hitRead {A : Type} {a : A} {j : Nat} {env : Nat → T A} {t : Tree}
    (val : env j = T.var a) (n : ¬ Miss j t) : hit a (read env t) := by
  induction t generalizing A j with
  | v w i =>
    have e : i = j := Classical.byContradiction n
    rw [DirectMeaning.read,e,val]
    rfl
  | lam w b ih =>
    rw [DirectMeaning.read,hit]
    apply ih (j:=j+1) _ n
    rw [push,val]
    rfl
  | app w f x l r =>
    rw [DirectMeaning.read,hit]
    by_cases c : Miss j f
    · exact .inr (r val (fun h => n ⟨c,h⟩))
    · exact .inl (l val c)

def Can (s : Tree) (n : Nat) := ∃ (src : Nat → Closed) (l : List Closed)
    (b : T (Option Empty)), l.length=n ∧ hit none b ∧
    FrontierResearch.Red (feed (read src s) l) (T.lam b)

-- The word condition may hold anywhere, with any additional enclosing brackets.
def Meets (z n : Nat) (t : Tree) : Prop := ∃ p, Via (root t) (p ++ (true :: rs n)) z
theorem exposed {z n : Nat} {s x y : Tree} (tracked : Tracked z s x) (g : All (Flat z) x)
    (r : Star (fun _ => True) x y)
    (occ : ¬ AtNodes (fun t => ¬ Meets z n t) y) : Can s n := by
  have act := traceAll r (freshAll tracked g)
  have readAt {u : Tree} (a : AllAct s z u) (o : ¬ AtNodes (fun t => ¬ Meets z n t) u) :
      ∃ t, Acts s z t ∧ Meets z n t := by
    apply Classical.byContradiction
    intro deny
    apply o
    clear o
    induction u with
    | v => exact fun m => deny ⟨_,a,m⟩
    | lam _ _ ih => exact ⟨fun m => deny ⟨_,a.1,m⟩,ih a.2⟩
    | app _ _ _ l k => exact ⟨fun m => deny ⟨_,a.1,m⟩,l a.2.1,k a.2.2⟩
  obtain ⟨t,a,_,v⟩ := readAt act occ
  obtain ⟨src,l,w,f,sz,u,red⟩ := required a v
  refine ⟨src,l,read (push (fun _ => T.lam (T.var none) : Nat → Closed)) f,sz,?_,red⟩
  exact hitRead rfl u

#print axioms exposed
end Supply
namespace RepeatExit
theorem enough (D a f p q : Nat) (long : p+q+8 < D)
    (len : D=f+a) (cap : a ≤ p) : p+q+1 < D ∧ q+8 < f := by omega

theorem impossible8 {V : Type} (w : V → Nat) {N p q j t b m c : Nat}
    (lim : ∀ v, w v ≤ N) (jpos : 1 ≤ j) (rise : j+b ≤ t)
    (budget : c ≤ m) (room : N+p+q+8+m*(N+p) < 8*b)
    {v : V} (h : Run w p (p+q+8) (j-1) c v (1+8*(t-1))) : False := by
  have := toll w N lim h
  have := Nat.mul_le_mul_right (N+p) budget
  omega
#print axioms impossible8
end RepeatExit

namespace Nine
theorem frequency8 {s q j t b c : Nat}
    (walk : Walk (9+q+8) s (j-1) (1+8*(t-1)) c)
    (pos : 1 ≤ j) (starts : b+j ≤ t) :
    (8*b - (9+q+8)) / 8 ≤ c := by
  have := count walk
  omega

theorem compulsory {s q n B j t b c : Nat}
    (walk : Walk (9+q+8) s (j-1) (1+8*(t-1)) c)
    (pos : 1 ≤ j) (starts : j+b ≤ t)
    (size : 2 ≤ n) (room : 2*n^3+9+q+8+(n*B)*(2*n^3+9) < 8*b) :
    n*B < c :=
  Nat.lt_of_lt_of_le (Supply.windowRoom n b q B size (by omega))
    (frequency8 (b:=b) walk pos (by omega))

theorem offsets {s D a b : Nat} (small : s<8) (pos : 1 ≤ D)
    (found : hit s D a b = 1) :
    a = 9 ∧ b = 0 ∧ (D-1)%8 = s ∧ ((D-1)%16=s ∨ (D-1)%16=s+8) := by
  simp [hit] at found
  omega
#print axioms frequency8
#print axioms compulsory
#print axioms offsets
end Nine

```
