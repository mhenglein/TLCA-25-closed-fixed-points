"""Lean stdin checks for the syntax obstruction, path bounds and exact price formulas."""
print(r"""import FrontierResearch
set_option autoImplicit false
namespace Corner

-- A direct de Bruijn reading. A rho entry is closed except for f,
-- so replacing an index at any depth needs no extra lifting.
inductive E where
  | f
  | ref (i : Nat)
  | lam (b : E)
  | app (l r : E)
  deriving Repr
inductive Dir where
  | body | left | right
  deriving DecidableEq, Repr
open E Dir
abbrev Addr := List Dir
def depth : Addr → Nat
  | [] => 0
  | body::p => depth p+1
  | _::p => depth p

theorem depthApp (a b : Addr) : depth (a++b) = depth a + depth b := by
  induction a with
  | nil => simp [depth]
  | cons d a ih => cases d <;> simp [depth,ih] <;> omega

def find : E → Addr → Option E
  | t, [] => some t
  | lam b, body::p => find b p
  | app l _, left::p => find l p
  | app _ r, right::p => find r p
  | _, _ => none

def fill (ρ : Nat → E) (k : Nat) : E → E
  | f => f
  | ref i => if i < k then ref i else ρ (i-k)
  | lam b => lam (fill ρ (k+1) b)
  | app l r => app (fill ρ k l) (fill ρ k r)

def fits (k : Nat) : E → Prop
  | f => True
  | ref i => i < k
  | lam b => fits (k+1) b
  | app l r => fits k l ∧ fits k r

variable {t u v : E} {a b d p q : Addr} {k i n : Nat} {ρ : Nat → E}
theorem append (h : find t p = some u) (q : Addr) :
    find t (p++q) = find u q := by
  induction p generalizing t with
  | nil => simp [find] at h; simp [h]
  | cons x p ih =>
    cases t <;> cases x <;> simp [find] at h ⊢ <;> exact ih h

theorem bound (z : fits k t) (h : find t p = some (ref i)) :
    i < k+depth p := by
  induction p generalizing k t with
  | nil =>
    simp [find] at h; subst t; simpa [fits,depth] using z
  | cons x p ih =>
    cases t <;> cases x <;> simp [find,depth,fits] at h z ⊢
    · have := ih z h; omega
    · exact ih z.1 h
    · exact ih z.2 h

theorem down (h : find t d = some u) (e : d ≠ []) : sizeOf u < sizeOf t := by
  have aux {w : E} {r : Addr} (g : find w r = some u) :
      sizeOf u ≤ sizeOf w := by
    induction r generalizing w with
    | nil => simp [find] at g; simp [g]
    | cons x r ih =>
      cases w <;> cases x <;> simp [find] at g <;> specialize ih g <;> simp <;> omega
  cases d with
  | nil => contradiction
  | cons x r =>
    cases t <;> cases x <;> simp [find] at h <;> specialize aux h <;> simp <;> omega

def reps (d : Addr) : Nat → Addr
  | 0 => []
  | n+1 => d ++ reps d n

theorem last (t : E) (e : d ≠ []) :
    ∃ n u, find t (reps d n) = some u ∧ find t (reps d (n+1)) = none := by
  cases h : find t d with
  | none => exact ⟨0,t,by simp [reps,find],by simpa [reps] using h⟩
  | some u =>
    have z := down h e
    obtain ⟨n,v,ok,bad⟩ := last u e
    exact ⟨n+1,v,(append h _).trans ok,(append h _).trans bad⟩
termination_by sizeOf t

theorem period (d : Addr) (n : Nat) :
    reps d (n+1) = reps d n ++ d := by
  induction n with
  | zero => simp [reps]
  | succ n ih =>
    change d ++ reps d (n+1) = (d ++ reps d n) ++ d
    rw [ih,List.append_assoc]

theorem repeatPrefix (e : a <+: reps d n) : a <+: d ++ a := by
  have l : a <+: reps d (n+1) := by rw [period]; exact e.trans (List.prefix_append _ _)
  have r : d ++ a <+: reps d (n+1) := by
    obtain ⟨tail,u⟩ := e
    exact ⟨tail,by rw [List.append_assoc,u,reps]⟩
  rcases List.prefix_or_prefix_of_prefix l r with z|⟨tail,z⟩
  · exact z
  · have h := congrArg List.length z
    simp only [List.length_append] at h
    have f : d = [] := List.length_eq_zero_iff.mp (by omega)
    simp [f]

-- If a previously invalid address now succeeds, some substitution
-- site was reached along it, including beneath local binders.
def Hit (ρ : Nat → E) (k : Nat) (t : E) (p : Addr) :=
  ∃ a i, a <+: p ∧ find t a = some (ref (k+depth a+i)) ∧
    find (fill ρ k t) a = some (ρ i)

theorem withBody (h : Hit ρ (k+1) t p) : Hit ρ k (lam t) (body::p) := by
  obtain ⟨a,i,⟨b,rfl⟩,q,r⟩ := h
  refine ⟨body::a,i,⟨b,rfl⟩,?_,r⟩
  rw [find,depth,show k+(depth a+1)+i=k+1+depth a+i by omega]
  exact q

theorem withLeft (h : Hit ρ k t p) : Hit ρ k (app t u) (left::p) := by
  obtain ⟨a,i,⟨b,rfl⟩,q,r⟩ := h
  exact ⟨left::a,i,⟨b,rfl⟩,q,r⟩

theorem withRight (h : Hit ρ k t p) : Hit ρ k (app u t) (right::p) := by
  obtain ⟨a,i,⟨b,rfl⟩,q,r⟩ := h
  exact ⟨right::a,i,⟨b,rfl⟩,q,r⟩

theorem growth (bad : find t p = none) (h : find (fill ρ k t) p = some u) :
    Hit ρ k t p := by
  induction t generalizing k p with
  | f => rw [fill,bad] at h; contradiction
  | ref j =>
    rw [fill] at h
    split at h
    · rw [bad] at h; contradiction
    · refine ⟨[],j-k,⟨p,rfl⟩,?_,?_⟩
      · simp only [find,depth]; congr 2; omega
      · simp [find,fill,show ¬j < k by omega]
  | lam b ih =>
    cases p with
    | nil => contradiction
    | cons x p =>
      cases x <;> simp [fill,find] at h
      exact withBody (ih bad h)
  | app l r ih jh =>
    cases p with
    | nil => contradiction
    | cons x p =>
      cases x <;> simp [fill,find] at h
      · exact withLeft (ih bad h)
      · exact withRight (jh bad h)

-- d can contain arbitrary left turns, right turns and binders.
-- The returned free reference lies inside the supplied closed subterm
-- at a, so its binder is at or below a on the original path d.
theorem corner (z : ∀ i, fits 0 (ρ i)) (d0 : d ≠ [])
    (pos : find t d = some u) (eq : fill ρ 0 u = t) :
    ∃ a i, a <+: d ∧ depth a + i < depth d ∧
      find u a = some (ref (depth a+i)) ∧ find t a = some (ρ i) := by
  obtain ⟨n,v,ok,bad⟩ := last u d0
  have start : find (fill ρ 0 u) (reps d (n+1)) = some v := by
    rw [eq,reps,append pos,ok]
  obtain ⟨a,i,l,h,r⟩ := growth bad start
  rw [Nat.zero_add] at h
  rw [eq] at r
  obtain ⟨s,m⟩ := repeatPrefix l
  have b : find (ρ i) s = some (ref (depth a+i)) := by
    rw [← append r,m,append pos,h]
  have e := bound (z i) b
  have c := congrArg depth m
  rw [depthApp,depthApp] at c
  have j : a <+: d++a := ⟨s,m⟩
  refine ⟨a,i,?_,by omega,h,r⟩
  rcases List.prefix_or_prefix_of_prefix j (List.prefix_append d a) with g|⟨w,q⟩
  · exact g
  · have h' := congrArg depth q
    rw [depthApp] at h'
    omega

-- If a is a spine prefix, the supplying operand cannot occur in it.
theorem prefixBound {slot completed : Nat} {r : Addr}
    (copy : find t a = some u)
    (nested : slot < completed → r ≠ [] ∧ find t (a++r) = some u) :
    completed ≤ slot := by
  by_cases bad : completed ≤ slot
  · exact bad
  obtain ⟨d,h⟩ := nested (by omega)
  rw [append copy] at h
  have := down h d
  omega

theorem blockBound {m start slot : Nat} (h : depth a+i < depth d)
    (z : depth d = m) (e : slot+i+1 = start+m) :
    start + depth a ≤ slot := by omega
#print axioms corner
#print axioms prefixBound
#print axioms blockBound
end Corner

namespace Speed
abbrev Graph := Nat → Nat → Nat → Nat → Prop
-- Each step carries one unit of rank. Indices are layer,slot.
inductive Walk (E : Graph) : Nat → Nat → Nat → Nat → Nat → Prop
  | nil (l i : Nat) : Walk E l i l i 0
  | snoc {l i r j s k n : Nat} :
      Walk E l i r j n → E r j s k → Walk E l i s k (n+1)
variable {E : Graph} {l i r j s k n b p q a h : Nat}

def Scores (E : Graph) (p q : Nat) :=
  ∀ l i r j, E l i r j → p*l+q*i+q ≤ p*r+q*j

theorem upper (ok : Scores E p q) (w : Walk E l i r j n) :
    p*l+q*i+q*n ≤ p*r+q*j := by
  induction w with
  | nil => simp
  | snoc _ u ih =>
    have := ok _ _ _ _ u
    rw [Nat.mul_succ]
    omega

theorem delay (size : i < a) (late : a < r) (positive : q ≤ p) :
    q*i+q ≤ p*r+q*j := by
  rw [← Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul positive (by omega)) (Nat.le_add_right _ _)

theorem priceUpper (ok : Scores E p q) (w : Walk E l i r j n)
    (slot : j < a) : q*(n+1) ≤ p*r+q*a := by
  have := upper ok w
  have c := Nat.mul_le_mul_left q slot
  rw [Nat.mul_succ]
  change q*(j+1) ≤ _ at c
  rw [Nat.mul_succ] at c
  omega

def Line (E : Graph) (a : Nat) :=
  ∀ l i, i+1 < a → E l i l (i+1)

def Cross (E : Graph) (i j q : Nat) :=
  ∀ l, E l i (l+q) j

theorem go (line : Line E a) (w : Walk E l i r j n)
    (toK : j ≤ k) (small : k < a) : Walk E l i r k (n+(k-j)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le toK
  clear toK
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simpa using w
  | succ m ih =>
    exact Walk.snoc (ih (by omega)) (line r _ small)

theorem pump (line : Line E a) (cross : Cross E j k q) (small : j < a)
    (gain : k+p = j+1) (pos : 0 < p) (w : Walk E l i r j n) (t : Nat) :
    Walk E l i (r+t*q) j (n+t*p) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    have u := go line (Walk.snoc ih (cross _)) (show k ≤ j by omega) small
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,
        show n+(t*p+p) = n+t*p+1+(j-k) by omega]
    exact u

theorem lower (line : Line E a) (cross : Cross E j k q) (small : j < a)
    (gain : k+p = j+1) (pos : 0 < p) (t : Nat) :
    Walk E 0 0 (t*q) (a-1) (a-1+t*p) := by
  have w := go line (Walk.nil 0 0) (Nat.zero_le _) small
  have z := go line (pump line cross small gain pos w t)
     (show j ≤ a-1 by omega) (by omega)
  rw [Nat.zero_add, Nat.sub_zero,Nat.zero_add,
      show j+t*p+(a-1-j) = a-1+t*p by omega] at z
  exact z

theorem slack (line : Line E a)
    (adj : Cross E i h 1) (step : h ≤ i) (ok : i < a)
    (cross : Cross E (a-1) 0 q) (t u : Nat) :
    ∃ v, a-1+t*a+u ≤ v ∧ Walk E 0 0 (u+t*q) (a-1) v := by
  have w := go line (Walk.nil 0 0) (Nat.zero_le _) ok
  have z := pump line adj ok (show h+(i+1-h) = i+1 by omega) (by omega) w u
  simp only [Nat.mul_one,Nat.zero_add,Nat.sub_zero] at z
  have c := go line z (show i ≤ a-1 by omega) (by omega)
  have f := pump line cross (by omega) (show 0+a=a-1+1 by omega) (by omega) c t
  refine ⟨_,?_,f⟩
  have g := Nat.mul_le_mul_left u (show 1 ≤ i+1-h by omega)
  rw [Nat.mul_one] at g
  omega
#print axioms upper
#print axioms delay
#print axioms priceUpper
#print axioms go
#print axioms pump
#print axioms lower
#print axioms slack

def R (p q n : Nat) := p*(n/q)+n%q

theorem offset (ok : q ≤ p) : R p q n = n+(p-q)*(n/q) := by
  have h := Nat.div_add_mod n q
  unfold R
  rw [show p=q+(p-q) by omega, Nat.add_mul]
  have b : q+(p-q)-q = p-q := by omega
  rw [b]
  omega

theorem more (ok : q ≤ p) (ij : i ≤ j) : R p q i+(j-i) ≤ R p q j := by
  rw [offset ok, offset ok]
  have := Nat.mul_le_mul_left (p-q) (show i/q ≤ j/q from Nat.div_le_div_right ij)
  omega

theorem jump (hq : 0 < q) : R p q (n+q) = R p q n + p := by
  unfold R
  rw [Nat.add_mod_right, Nat.add_div_right _ hq, Nat.mul_succ]
  omega

def fee (p q d : Nat) := if d < q then d else p

theorem maxBound (ok : q ≤ p) (hq : 0 < q) (hi : i < n) :
    R p q i + fee p q (n-i) ≤ R p q n := by
  unfold fee
  split
  · exact more ok (by omega)
  · rw [← jump hq]
    have := more ok (show i+q ≤ n by omega)
    omega

theorem maxAttained (hq : 0 < q) (hn : 0 < n) :
    ∃ i < n, R p q i + fee p q (n-i) = R p q n := by
  by_cases c : n < q
  · exact ⟨0,hn,by simp [R, fee, c,Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]⟩
  · refine ⟨n-q,by omega,?_⟩
    rw [show n-(n-q)=q by omega,fee,if_neg (by omega),← jump hq,
          show n-q+q=n by omega]

def Recurs (p q : Nat) (T : Nat → Nat) :=
  T 0 = 0 ∧
  (∀ i n, i < n → T i+fee p q (n-i) ≤ T n) ∧
  ∀ n, 0 < n → ∃ i < n, T i+fee p q (n-i) = T n

theorem sequence {T : Nat → Nat} (ok : q ≤ p) (hq : 0 < q)
    (t : Recurs p q T) (n : Nat) : T n = R p q n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 0 < n
    · obtain ⟨i,h,u⟩ := t.2.2 n hn
      obtain ⟨j,b,v⟩ := maxAttained (p := p) hq hn
      have hi := maxBound ok hq h
      have hj := t.2.1 j n b
      rw [ih i h] at u
      rw [ih j b] at hj
      omega
    · rw [show n = 0 by omega,t.1]
      simp [R]

#print axioms offset
#print axioms more
#print axioms jump
#print axioms maxBound
#print axioms maxAttained
#print axioms sequence

-- At n+1 layers, price is the greatest path length plus one.
def Price (E : Graph) (a n d : Nat) :=
  (∀ l i r j v, r ≤ n → j < a → Walk E l i r j v → v+1 ≤ d) ∧
  ∃ l i r j v, r ≤ n ∧ j < a ∧ Walk E l i r j v ∧ v+1 = d

variable {d u t : Nat}
theorem high (z : Price E a n d) (ok : Scores E p q) :
    q*d ≤ p*n+q*a := by
  obtain ⟨l,i,r,j,v,lo,hi,w,rfl⟩ := z.2
  have h := priceUpper ok w hi
  have := Nat.mul_le_mul_left p lo
  omega

theorem low (z : Price E a n d) (line : Line E a) (cross : Cross E j k q)
    (small : j < a) (gain : k+p = j+1) (pos : 0 < p) (lo : t*q ≤ n) :
    a+t*p ≤ d := by
  have w := lower line cross small gain pos t
  have := z.1 _ _ _ _ _ lo (by omega) w
  omega

theorem scaled (room : p < a ∨ u+1 < q ∨ 0 < b)
    (u0 : u < q) (pa : p ≤ a) (pos : 0 < p) (cost : a+t*p+b ≤ d) :
    p*(t*q+u+1) < q*d := by
  have aux : p*(u+1) < q*(a+b) := by
    rcases room with c|c|c
    · rw [Nat.mul_comm p]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show u+1 ≤ q by omega))
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left c pos)
        (by rw [Nat.mul_comm p]; exact Nat.mul_le_mul_left q (by omega))
    · rw [Nat.mul_comm p]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show u+1 ≤ q by omega))
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have h := Nat.mul_le_mul_left q cost
  rw [Nat.mul_add,Nat.mul_add] at h
  rw [Nat.mul_add q a b] at aux
  rw [Nat.add_assoc,Nat.mul_add,show p*(t*q) = q*(t*p) by
    rw [Nat.mul_comm p, Nat.mul_assoc,Nat.mul_comm q,← Nat.mul_assoc,Nat.mul_comm (t*p)]]
  omega

theorem strict (z : Price E a n d) (line : Line E a)
    (adj : Cross E i h 1) (step : h ≤ i) (ok : i < a)
    (cross : Cross E j k q) (small : j < a)
    (gain : k+p = j+1) (pos : 0 < p) (q0 : 0 < q) (nonmax : p < a*q) :
    p*(n+1) < q*d := by
  have eq : n/q*q+n%q = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n q
  have u0 := Nat.mod_lt n q0
  by_cases c : p < a
  · have w := low z line cross small gain pos (show n/q*q ≤ n by omega)
    have h' := scaled (b:=0) (t:=n/q) (Or.inl c) u0 (by omega) pos w
    rw [eq] at h'
    exact h'
  · have x : 1 < q := by
      by_cases f : q = 1
      · rw [f,Nat.mul_one] at nonmax; omega
      · omega
    have e : a = p := by omega
    have c' : Cross E (a-1) 0 q := by
      rw [show a-1 = j by omega,show 0 = k by omega]
      exact cross
    obtain ⟨v,sup,w⟩ := slack line adj step ok c' (n/q) (n%q)
    have eq' : n%q+n/q*q = n := by omega
    rw [eq'] at w
    have g := z.1 _ _ _ _ _ (Nat.le_refl _) (by omega) w
    rw [e] at sup
    have h' := scaled (a:=a) (p:=p) (t:=n/q) (b:=n%q) (d:=d)
      (by omega) u0 (by omega) pos (by omega)
    rw [eq] at h'
    exact h'
#print axioms high
#print axioms low
#print axioms scaled
#print axioms strict
end Speed
""")
