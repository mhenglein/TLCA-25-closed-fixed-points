# Route.lean

Historical Lean input for hourly/20261227-0324/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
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

```
