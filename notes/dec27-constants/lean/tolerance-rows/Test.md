# tolerance-rows / Test.lean

[Historical input and replay instructions](../../README.md#replay). Extract with the original name. Some inputs are fragments or failed attempts.

```lean
import Init
namespace Contact
universe u v
variable {α : Type u} {ι : Type v}
def Three (T U V : α → α → Prop) (x y : α) : Prop :=
  ∃ l q, T x l ∧ U l q ∧ V q y
abbrev Rel (α : Type u) := α → α → Prop
def Then (T U : Rel α) (a b : α) : Prop := ∃ x, T a x ∧ U x b
def Seq (T : ι → Rel α) : List ι → Rel α
  | [] => Eq
  | i :: is => Then (T i) (Seq T is)

def Swap (D E : Rel α) : Prop :=
  ∀ {a b c}, D a b → E b c → ∃ t, E a t ∧ D t c

theorem swapSeq {D E : ι → Rel α} {i : ι} {js : List ι}
    (h : ∀ j ∈ js, Swap (D i) (E j)) :
    Swap (D i) (Seq E js) := by
  induction js with
  | nil =>
    intro a b c hab hbc
    change b = c at hbc
    exact ⟨a,rfl,hbc ▸ hab⟩
  | cons j js ih =>
    intro a b c hab hbc
    obtain ⟨v,hj,hs⟩ := hbc
    obtain ⟨s,h1,h2⟩ := h j (by simp) hab hj
    obtain ⟨t,h3,h4⟩ := ih (fun k hk => h k (by simp [hk])) h2 hs
    exact ⟨t,⟨s,h1,h3⟩,h4⟩

/- Required inputs. S changes a clean pin to an endpoint, P goes from
   an endpoint into a pin, M moves between interior pins.
   The two lists involved in a swap always have different row numbers. -/
structure Rules (T S M P : ι → Rel α) (U : List ι → Rel α) : Prop where
  split : ∀ {i a b}, T i a b → Three (S i) (M i) (P i) a b
  ps : ∀ {i j}, i ≠ j → Swap (P i) (S j)
  ms : ∀ {i j}, i ≠ j → Swap (M i) (S j)
  pu : ∀ {i js}, i ∉ js → Swap (P i) (U js)
  fuse : ∀ {i js a b c}, i ∉ js → M i a b → U js b c → U (i :: js) a c
  diag : ∀ a, U [] a a

theorem pack {T S M P : ι → Rel α} {U : List ι → Rel α}
    (R : Rules T S M P U) {is : List ι} (ns : is.Nodup)
    {a b : α} (g : Seq T is a b) : Three (Seq S is) (U is) (Seq P is) a b := by
  induction is generalizing a with
  | nil =>
    change a = b at g
    exact ⟨a,a,rfl,R.diag a,g⟩
  | cons i js ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp ns
    obtain ⟨y,hy,rest⟩ := g
    obtain ⟨x,v,l,m,r⟩ := R.split hy
    obtain ⟨h,k,xs,us,ps⟩ := ih nd rest
    have ne : ∀ j ∈ js, i ≠ j := by
      intro j hj eq
      exact ni (eq.symm ▸ hj)
    obtain ⟨q,hq,pq⟩ := swapSeq (D:=P) (E:=S) (i:=i) (js:=js)
      (fun j hj => R.ps (ne j hj)) r xs
    obtain ⟨d,hd,md⟩ := swapSeq (D:=M) (E:=S) (i:=i) (js:=js)
      (fun j hj => R.ms (ne j hj)) m hq
    obtain ⟨z,uz,pz⟩ := R.pu ni pq us
    exact ⟨d,z,⟨x,l,hd⟩,R.fuse ni md uz,⟨k,pz,ps⟩⟩
-- Can both orientations satisfy pack for every finite list of distinct
-- row indices? Assume only splitting and fusion at separate clean waits.
variable {a b : α} {p : ι → Fin 3 → α}

def src (a b : α) (p : ι → Fin 3 → α) (i : ι) : Rel α := fun x y =>
  (x = p i 0 ∧ y = a) ∨ (x = p i 2 ∧ y = b)
def dst (a b : α) (p : ι → Fin 3 → α) (i : ι) : Rel α := fun x y =>
  src a b p i y x
def mid (p : ι → Fin 3 → α) (i : ι) : Rel α := fun x y =>
  ((x = p i 0 ∨ x = p i 2) ∧ y = p i 1) ∨
  ((y = p i 0 ∨ y = p i 2) ∧ x = p i 1)
def union (D E : Rel α) : Rel α := fun x y => D x y ∨ E x y
def mids (p : ι → Fin 3 → α) : List ι → Rel α
  | [] => fun _ _ => False
  | i :: js => union (mid p i) (mids p js)
def row (a b : α) (p : ι → Fin 3 → α) (i : ι) :=
  union (src a b p i) (union (mid p i) (dst a b p i))

def Out (p : ι → Fin 3 → α) (i : ι) (D : Rel α) :=
  ∀ {x y}, D x y → ∃ k, y = p i k
def Away (p : ι → Fin 3 → α) (i : ι) (D : Rel α) :=
  ∀ {x y}, D x y → ∃ j k, i ≠ j ∧ x = p j k

structure Clean (p : ι → Fin 3 → α) (cl : Rel α → Rel α) : Prop where
  diag : ∀ D x, cl D x x
  split : ∀ {D E x y}, cl (union D E) x y → Then (cl D) (cl E) x y
  reverse : ∀ {D E x y}, cl (union D E) x y → Then (cl E) (cl D) x y
  fusion : ∀ {i D E x y z}, Out p i D → Away p i E →
    cl D x y → cl E y z → cl (union D E) x z

variable {cl : Rel α → Rel α} {i j : ι}

theorem flipOrder (h : Clean p cl) {D E : Rel α}
    (l : Out p i D) (r : Away p i E) : Swap (cl D) (cl E) :=
  fun d e => h.reverse (h.fusion l r d e)

theorem dp : Out p i (dst a b p i) := by
  rintro x y (⟨eq,_⟩|⟨eq,_⟩)
  · exact ⟨0,eq⟩
  · exact ⟨2,eq⟩
theorem mp : Out p i (mid p i) := by
  rintro x y (⟨_,eq⟩|⟨eq|eq,_⟩)
  · exact ⟨1,eq⟩
  · exact ⟨0,eq⟩
  · exact ⟨2,eq⟩
theorem sa (ne : i ≠ j) : Away p i (src a b p j) := by
  rintro x y (⟨eq,_⟩|⟨eq,_⟩)
  · exact ⟨j,0,ne,eq⟩
  · exact ⟨j,2,ne,eq⟩
theorem ma {js : List ι} (ni : i ∉ js) : Away p i (mids p js) := by
  induction js with
  | nil => intro x y g; cases g
  | cons j js ih =>
    have ne : i ≠ j := by intro e; exact ni (by simp [e])
    intro x y g
    rcases g with d | d
    · obtain ⟨k,e⟩ := mp (show mid p j y x from by
        rcases d with d|d
        · exact .inr d
        · exact .inl d)
      exact ⟨j,k,ne,e⟩
    · exact ih (fun h => ni (List.mem_cons_of_mem _ h)) d

theorem rows (h : Clean p cl) (a b : α) :
    Rules (fun i => cl (row a b p i)) (fun i => cl (src a b p i))
      (fun i => cl (mid p i)) (fun i => cl (dst a b p i)) (fun js => cl (mids p js)) where
  split := by
    intro i x y g
    obtain ⟨m,l,r⟩ := h.split g
    obtain ⟨n,d,e⟩ := h.split r
    exact ⟨m,n,l,d,e⟩
  ps := fun ne => flipOrder h dp (sa ne)
  ms := fun ne => flipOrder h mp (sa ne)
  pu := fun ni => flipOrder h dp (ma ni)
  fuse := fun ni d e => h.fusion mp (ma ni) d e
  diag := h.diag _

theorem countable {p : Nat → Fin 3 → α} (h : Clean p cl) {is : List Nat}
    (n : is.Nodup) (g : Seq (fun i => cl (row a b p i)) is a b) :
    Three (Seq (fun i => cl (src a b p i)) is) (cl (mids p is))
      (Seq (fun i => cl (dst a b p i)) is) a b :=
  pack (rows h a b) n g

#check countable
#print axioms pack
#print axioms rows
#print axioms countable
end Contact

```
