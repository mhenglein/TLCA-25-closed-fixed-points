# stdin.lean

Historical Lean input for hourly/20261227-0423/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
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

```
