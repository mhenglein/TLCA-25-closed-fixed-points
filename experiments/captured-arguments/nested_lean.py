"""Does removing a neutral wrapper preserve the price through every overlap?"""
print(r"""import FrontierResearch.Bohm
import FrontierResearch.Directed.Budget
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
set_option autoImplicit false
namespace Nested

abbrev O := T Unit
def one : O := var ()
def comp (C J : O) : O := sub (fun _ => J) C
local infixl:75 " ⋆ " => comp
def put (C : O) (x : Closed) := sub (fun _ => x) C
variable {E C D G H J : O} {i j k p q r s : Nat} {x y t u a : Closed}

theorem assoc (C D H : O) : (C ⋆ D) ⋆ H = C ⋆ (D ⋆ H) :=
  subSub _ _ _

theorem putComp (C D : O) (x : Closed) : put (C ⋆ D) x = put C (put D x) :=
  subSub _ _ _

theorem right (C : O) : C ⋆ one = C := subId C

theorem exterior (h : Beta C D) (x : O) : Beta (C ⋆ x) (D ⋆ x) := by
  obtain ⟨_,b,d⟩ := churchRosser.mp h
  have alt : ∀ {c d : O}, Red c d → Red (c ⋆ x) (d ⋆ x) :=
    Red.map (f := fun c => c ⋆ x) (fun z => z.subst (fun _ => .refl _))
  exact (alt b).sound.trans (alt d).sound.symm

theorem exteriorRed (C : O) (h : Red x y) : Red (put C x) (put C y) :=
  h.map (f := put C) (fun z => (.refl C : Par C C).subst (fun _ => z))

def pow (E : O) : Nat → O
  | 0 => one
  | i+1 => E ⋆ pow E i

theorem plus (E : O) (i j : Nat) : pow E (i+j) = pow E i ⋆ pow E j := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ _ ih => rw [Nat.succ_add,pow,ih,pow,assoc]

def Law (E C : O) (i : Nat) : Prop :=
  ∃ r, Beta (pow E r ⋆ C) (pow E (r+i))
def Back (E C : O) := ∃ r, Beta (pow E (r+1) ⋆ C) (pow E r)

theorem Law.raiseAt (h : Law E C i) :
    ∃ r, ∀ s, r ≤ s → Beta (pow E s ⋆ C) (pow E (s+i)) := by
  obtain ⟨r,d⟩ := h
  refine ⟨r,?_⟩
  intro s l
  induction l with
  | refl => exact d
  | @step m _ ih =>
    rw [Nat.succ_add,pow,pow,assoc]
    exact Bohm.betaSub (fun _ => ih) E

theorem Law.comp (h : Law E C i) (g : Law E D j) :
    Law E (C ⋆ D) (i+j) := by
  obtain ⟨r,f⟩ := h.raiseAt
  obtain ⟨s,l⟩ := g.raiseAt
  let b := r+s
  refine ⟨b,?_⟩
  rw [←assoc,←Nat.add_assoc]
  exact (exterior (f b (by omega)) _).trans (l _ (by omega))

theorem compare (h : Law E C i) (u : Law E (C ⋆ J) j) :
    ∃ s, Beta (pow E (s+i) ⋆ J) (pow E (s+j)) := by
  obtain ⟨r,f⟩ := h.raiseAt
  obtain ⟨s,l⟩ := u.raiseAt
  have w := exterior (f (r+s) (by omega)) J
  rw [assoc] at w
  exact ⟨_,w.symm.trans (l _ (by omega))⟩

theorem gap (h : Law E C 0) (u : Law E (C ⋆ J) j) : Law E J j :=
  compare h u

theorem same (h : Law E C i) (u : Law E (C ⋆ J) i) : Law E J 0 := by
  obtain ⟨s,t⟩ := compare h u
  exact ⟨s+i,t⟩

theorem inverse (h : Law E C 1) (u : Law E (C ⋆ J) 0) : Back E J :=
  compare h u

theorem Back.repeat (h : Back E J) (p : Nat) :
    Law E (pow E p ⋆ pow J p) 0 := by
  obtain ⟨r,u⟩ := h
  refine ⟨r,?_⟩
  rw [←assoc,←plus,Nat.add_zero]
  induction p with
  | zero => rw [pow,right,Nat.add_zero]; exact .refl
  | succ p ih =>
    have g : Beta (pow E (p+(r+1)) ⋆ J) (pow E (p+r)) := by
      rw [plus E p (r+1), plus E p r,assoc]
      exact Bohm.betaSub (fun _ => u) _
    rw [show p+(r+1)=r+(p+1) by omega,Nat.add_comm p r] at g
    rw [show pow J (p+1) = J ⋆ pow J p from rfl,←assoc]
    exact (exterior g _).trans ih

-- Meet of positions on one raw tree. First root contains second, or vice versa.
def Overlap (ok : O → Prop) (C : O) (x : Closed) (D : O) (y : Closed) :=
  (∃ J, ok J ∧ D = C ⋆ J ∧ x = put J y) ∨
  (∃ J, ok J ∧ C = D ⋆ J ∧ y = put J x)

-- Parameterize over the one-hole and residual facts being tested separately.
structure Frame where
  E : O
  a : Closed
  K : Nat
  ok : O → Prop
  pending : Nat → Closed → Prop
  close : ∀ {C D}, ok C → ok D → ok (C ⋆ D)
  fixes : ∀ {C}, ok C → Beta (put C a) a
  started : ∀ {i x}, pending i x → Beta x a
  atom : ∀ {i J y}, ok J → Beta y a → pending i (put J y) → J = one
  noInv : ∀ {J}, ok J → ¬ Back E J
  nest : ∀ {C D x y i}, ok C → Law E C 0 → Beta x a →
    ok D → Law E D i → i ≤ 1 → Beta y a → put C x = put D y → Overlap ok C x D y
  keep : ∀ {C x t i}, ok C → Law E C i → i ≤ 1 → Beta x a → Par (put C x) t →
    ∃ D y, ok D ∧ Law E D i ∧ Par x y ∧ t = put D y

namespace Frame
variable {f : Frame}

inductive Priced (f : Frame) : Nat → Closed → Prop where
  | wait {C : O} {x : Closed} {i : Nat} : f.ok C → Law f.E C 0 → f.pending i x → Priced f i (put C x)
  | pay {C : O} {x : Closed} {i : Nat} : f.ok C → Law f.E C 1 → Priced f i x → Priced f (i+f.K) (put C x)

theorem Priced.base (h : Priced f q t) : Beta t f.a := by
  induction h with
  | wait ok _ pend =>
    exact (Bohm.betaSub (fun _ => f.started pend) _).trans (f.fixes ok)
  | pay ok _ _ ih =>
    exact (Bohm.betaSub (fun _ => ih) _).trans (f.fixes ok)

theorem Priced.wrap (dc : f.ok D) (dl : Law f.E D 0)
    (h : Priced f q t) : Priced f q (put D t) := by
  cases h with
  | wait ok law pend =>
    rw [←putComp]
    exact .wait (f.close dc ok) (dl.comp law) pend
  | pay ok law v =>
    rw [←putComp]
    exact .pay (f.close dc ok) (dl.comp law) v

theorem stripAt (dc : f.ok D) (dl : Law f.E D 0) (ay : Beta y f.a)
    (h : Priced f q t) (e : put D y = t) : Priced f q y := by
  cases h with
  | wait ok law pend =>
    rcases f.nest dc dl ay ok law (by decide) (f.started pend) e with
      ⟨J,oj,rfl,rfl⟩ | ⟨J,oj,rfl,rfl⟩
    · exact .wait oj (gap dl law) pend
    · have b := f.atom oj ay pend
      subst J
      exact .wait oj ⟨0,.refl⟩ pend
  | pay ok law v =>
    rcases f.nest dc dl ay ok law (by decide) v.base e with
      ⟨J,oj,rfl,rfl⟩ | ⟨J,oj,rfl,rfl⟩
    · exact .pay oj (gap dl law) v
    · exact (f.noInv oj (inverse law dl)).elim

-- Propagation is up to another forward reduction. There is no reverse simulation.
def Release (f : Frame) := ∀ {i x y}, f.pending i x → Par x y →
    ∃ t, Red y t ∧ Priced f (i+1) t

theorem step (rel : f.Release) (h : Priced f q t) (r : Par t u) :
    ∃ v, Red u v ∧ Priced f (q+1) v := by
  induction h generalizing u with
  | wait ok law pend =>
    obtain ⟨D,y,od,ld,yy,rfl⟩ := f.keep ok law (by decide) (f.started pend) r
    obtain ⟨_,z,c⟩ := rel pend yy
    exact ⟨_,exteriorRed D z,c.wrap od ld⟩
  | @pay C x i ok law v ih =>
    obtain ⟨D,y,od,ld,yy,rfl⟩ := f.keep ok law (by decide) v.base r
    obtain ⟨_,z,c⟩ := ih yy
    rw [show i+f.K+1=i+1+f.K by omega]
    exact ⟨_,exteriorRed D z,.pay od ld c⟩

theorem advance (rel : f.Release) (h : Priced f q t) (r : Rounds j t u) :
    ∃ v, Red u v ∧ Priced f (q+j) v := by
  induction j generalizing t u q with
  | zero =>
    cases r
    exact ⟨_,.refl,h⟩
  | succ j ih =>
    cases r with
    | more a b =>
      obtain ⟨_,z,c⟩ := step rel h a
      obtain ⟨_,w,v⟩ := rectangle b z
      obtain ⟨_,d,p⟩ := ih c w
      rw [show q+(j+1)=q+1+j by omega]
      exact ⟨_,v.trans d,p⟩

-- By finite maximality and survival of each old reading, every new positive
-- position meets an old one with one-sided cost at most c. For a neutral
-- position the lack of a disjoint pair does the same job.
def Hits (f : Frame) (R : Closed) (c : Nat) :=
  ∀ {C x i}, f.ok C → Law f.E C i → i ≤ 1 → Beta x f.a → Red R (put C x) →
    ∃ D y, f.ok D ∧ Law f.E D 1 ∧ Beta y f.a ∧ Compare c y R ∧ Overlap f.ok C x D y

variable {R : Closed} {c : Nat}

theorem decrease (h : Priced f q t) (old : Hits f R c) (r : Red R t) :
    ∃ i y, q=i+f.K ∧ Priced f i y ∧ Compare c y R := by
  cases h with
  | wait ok law pend =>
    obtain ⟨D,y,_,dl,ay,_,e⟩ := old ok law (by decide) (f.started pend) r
    rcases e with ⟨J,oj,rfl,rfl⟩ | ⟨J,oj,rfl,_⟩
    · have d := f.atom oj ay pend
      subst J
      rw [right] at dl
      have e : Back f.E one := inverse dl (by rw [right]; exact law)
      exact (f.noInv oj e).elim
    · exact (f.noInv oj (inverse dl law)).elim
  | pay ok law v =>
    obtain ⟨D,y,_,dl,ay,cy,e⟩ := old ok law (by decide) v.base r
    rcases e with ⟨J,oj,rfl,ex⟩ | ⟨J,oj,rfl,rfl⟩
    · exact ⟨_,_,rfl,stripAt oj (same law dl) ay v ex.symm,cy⟩
    · exact ⟨_,_,rfl,v.wrap oj (same dl law),cy⟩

theorem noPrice (rel : f.Release) (old : Hits f R c) (small : c < f.K)
    (h : Priced f q t) (r : Red R t) : False := by
  induction q using Nat.strongRecOn generalizing t with
  | ind q ih =>
    obtain ⟨i,y,e,p,u,a,b⟩ := decrease h old r
    obtain ⟨v,d,w⟩ := advance rel p a
    exact ih (i+c) (by omega) w (b.trans d)

theorem exclude (rel : f.Release) (old : Hits f R c) (small : c < f.K)
    (start : Priced f 0 x) (eq : Beta x R) : False := by
  obtain ⟨u,a,b⟩ := churchRosser.mp eq
  obtain ⟨_,s⟩ := count a
  obtain ⟨_,r,w⟩ := advance rel start s
  exact noPrice rel old small w (b.trans r)

#print axioms Law.comp
#print axioms gap
#print axioms same
#print axioms inverse
#print axioms Back.repeat
#print axioms Priced.wrap
#print axioms stripAt
#print axioms step
#print axioms advance
#print axioms decrease
#print axioms exclude
end Frame
end Nested""")
