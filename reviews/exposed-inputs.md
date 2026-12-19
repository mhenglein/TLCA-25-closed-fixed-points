# Checking slots, delayed comparisons and branching

19 December 2026 · [Proof](../notes/exposed-inputs.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7867009506) · base d98f78bd208e63eb2c237f001de4500ba6be394b. The combined tree includes the independent census update 461453fcdb569c97668a8f41166847af825c18d0.

## Boundaries of the verification

* The first block works on actual closed terms. [Rounds](../formal/FrontierResearch/Directed/Budget.lean#L13) charges the first path only. `raw` is [Directed.Delay.point](../formal/FrontierResearch/Directed/Delay.lean#L48), with the actual normal compiler code. `pre h h F` is definitionally this point. In `escape`, A may be **any** collection of targets with a common b-round comparison to U and containing at least one target convertible to X. The hypothesis on X is a forward reduction from F applied to the point. The path reaches a reduct of U in i paid rounds, a free weak-head path and b paid rounds. There is no comparison from the raw point to any listed target in i+b paid rounds followed by a weak-head path with the paid endpoint outside the specified pending states.
* The slot projection, overlap and preprocessing arguments are ordinary. An independent reader caught the unguarded driver issue. Work under delay binders can overlap dummy steps. The [intermediate guard](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7867365784) also allowed work under the last binder. Neither estimate enters the final proof. The reader checked both overlap orientations, including terms without abstraction reducts, and the one-probe cancellation. In the replay `spend` does not require the endpoint to be a reduct of another slot when **containing** that slot.
* A second reading checked the finished lists and the exact parameters of the backs in both controls. It also identified the X construction and the converse using uniqueness at the outer and inner levels. The proof of exact multiplicity for the two controls uses the [original two lists](../notes/closed-replacements.md) and their [modified terminals](../notes/forward-certificates.md), including the injectivity and separation proofs there.
* The price proof and its closed mismatch test are ordinary. Independent review checked the pending final K, which gives the extra round in (5), the replay under binders, both width arguments and the branching bound. It also supplied the guarded versus arbitrary decoder check in §4. The free input is an actual fresh variable. Confluence does not let one declare arbitrary closed fills to be fresh in a comparison. The free-arm cut uses a single q above **all** generations in a finite replay. If a label has no copies left, the resulting equation is independent of z.
* The second Lean block checks a counterexample proposed in independent review. `Branch.shift` and `Branch.applyOp` use literal contractions. `uniform` and `twice` are polymorphic in the free-variable type, with p strictly positive and c arbitrary. `pow` iterates the displayed template. `distinguish` tests all powers on closed I. The cofinality step uses [full development](../formal/FrontierResearch/FastestPoint/Development.lean) followed by two contractions, recursively at the old nodes. `readout` factors between finished endpoints using [WeakHead](../formal/FrontierResearch/WeakHead.lean). `many` uses [C017](../research/claims/C017.md) on the literal closed operator. [Infinite](../formal/FrontierResearch.lean#L271) gives closed β-fixed witnesses indexed injectively by natural numbers.

## Replay

From the dedicated checkout using the pinned Lean 4.33.1 and its existing imports. No build target or new Lean file is needed.

```sh
export LEAN_NUM_THREADS=1
cd formal
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/exposed-inputs.md | lake env lean --stdin
```

Lean passed. The dependency lists for `escape` and `twice` contain propext, Classical.choice and Quot.sound. The lists for `many` and `distinguish` contain propext and Quot.sound.

```lean
import FrontierResearch.Directed.Delay
import FrontierResearch.FastestPoint.Development
import FrontierResearch.Relevant
namespace Exposed
open FrontierResearch T Directed.Budget Directed.Delay
open WeakHead (Path Head)
local infixl:70 " ⋅ₗ " => T.app
set_option autoImplicit false
variable {X Y Z U V F : Closed} {h k i j b : Nat}

theorem liftArg (a : Path X Y) : Path (X ⋅ₗ U) (Y ⋅ₗ U) := by
  induction a with
  | refl => exact .refl
  | step e _ ih => exact .step (.left e) ih

theorem passHead (a : Head X Y) (p : Par X Z) :
    ∃ T, Path Z T ∧ Par Y T := by
  induction a generalizing Z with
  | root =>
    cases p with
    | root l r => exact ⟨_,.refl,Par.contract l r⟩
    | app l r =>
      cases l with
      | lam l => exact ⟨_,.step .root .refl,Par.contract l r⟩
  | left d ih =>
    cases p with
    | root => cases d
    | app l r =>
      obtain ⟨_,u,v⟩ := ih l
      exact ⟨_,liftArg u,.app v r⟩

theorem passPar (a : Path X Y) (p : Par X Z) :
    ∃ T, Path Z T ∧ Par Y T := by
  induction a generalizing Z with
  | refl => exact ⟨_,.refl,p⟩
  | step e _ ih =>
    obtain ⟨_,u,v⟩ := passHead e p
    obtain ⟨_,l,r⟩ := ih v
    exact ⟨_,u.trans l,r⟩

theorem passRed (a : Path X Y) (p : Red X Z) :
    ∃ T, Path Z T ∧ Red Y T := by
  induction p generalizing Y with
  | refl => exact ⟨_,a,.refl⟩
  | step e _ ih =>
    obtain ⟨_,u,v⟩ := passPar a e
    obtain ⟨_,l,r⟩ := ih u
    exact ⟨_,l,.step v r⟩

def pre (i h : Nat) (F : Closed) :=
  chain i (suspend i (half h)) ⋅ₗ seed h ⋅ₗ code F

theorem spendStep (t : Tick X Y) (v : X ≠ Z) (p : Rounds i X Z) :
    ∃ j, i = j+1 ∧ Rounds j Y Z := by
  induction i with
  | zero => cases p; exact (v rfl).elim
  | succ i ih =>
    cases p with
    | more l r =>
      rcases t.2 _ l with e|e
      · subst e
        obtain ⟨_,q,s⟩ := ih r
        exact ⟨_,rfl,pad s (by omega)⟩
      · subst e
        exact ⟨_,rfl,r⟩

theorem spend (p : Rounds i (pre k h F) Z)
    (out : ∀ j, Z ≠ pre j h F) :
    ∃ j, i = j+k ∧ Rounds j (pre 0 h F) Z := by
  induction k generalizing i with
  | zero => exact ⟨_,rfl,p⟩
  | succ k ih =>
    have e : Tick (pre (k+1) h F) (pre k h F) :=
      (((tick (suspendNormal k (halfNormal h))).spine k).arg
        (seedNormal h)).arg (codeNormal F)
    obtain ⟨_,q,s⟩ := spendStep e (Ne.symm (out _)) p
    obtain ⟨_,a,c⟩ := ih s
    exact ⟨_,by omega,c⟩

def Reach (i : Nat) (L A : Closed) :=
  ∃ x y, Rounds i L x ∧ Path x y ∧ Red A y

abbrev raw (h : Nat) (F : Closed) := Directed.Delay.point h F

def Hit (i h : Nat) (F Y : Closed) :=
  ∃ x y, Rounds i (raw h F) x ∧ Path x y ∧ Red Y y ∧ ∀ j, x ≠ pre j h F

theorem shorten (opening : Red (F ⋅ₗ raw h F) X)
    (p : Hit i h F Y) :
    ∃ j, i = j+h ∧ Reach j X Y := by
  obtain ⟨x,y,q,w,r,out⟩ := p
  obtain ⟨j,e,t⟩ := spend (k := h) (h := h) q out
  obtain ⟨_,u,v⟩ := rectangle t ((restart h F).trans opening)
  obtain ⟨_,l,s⟩ := passRed w v
  exact ⟨j,e,_,_,u,l,r.trans s⟩

def OnList (A : Closed → Prop) (X : Closed) (i : Nat) :=
  ∃ Y, A Y ∧ Reach i X Y

theorem least {P : Nat → Prop} {i : Nat} (p : P i) :
    ∃ k, P k ∧ ∀ j, j < k → ¬ P j := by
  by_cases q : ∃ j, j < i ∧ P j
  · obtain ⟨_,_,r⟩ := q
    exact least r
  · exact ⟨i,p,fun j l r => q ⟨j,l,r⟩⟩
termination_by i

theorem escape {A : Closed → Prop}
    (opening : Red (F ⋅ₗ raw h F) X) (short : b < h)
    (start : ∃ Y, A Y ∧ Beta X Y)
    (back : ∀ Y, A Y → Compare b Y U) :
    ∃ i x y t, Rounds i X x ∧ Path x y ∧ Rounds b y t ∧ Red U t ∧
      ∀ Z, A Z → ¬ Hit (i+b) h F Z := by
  obtain ⟨Y,a,w⟩ := start
  obtain ⟨j,t,c,d⟩ := compareIff.mp w
  have possible : OnList A X j := ⟨Y,a,t,t,c,.refl,d⟩
  obtain ⟨i,⟨V,v,x,y,l,u,r⟩,low⟩ := least possible
  obtain ⟨_,m,n⟩ := back V v
  obtain ⟨z,s,e⟩ := rectangle m r
  refine ⟨i,x,y,z,l,u,s,n.trans e,?_⟩
  intro Z az hit
  obtain ⟨k,f,g⟩ := shorten opening hit
  exact low k (by omega) ⟨Z,az,g⟩

#print axioms escape
end Exposed

namespace Branch
open FrontierResearch T Directed.Budget
local infixl:70 " ⋅ₗ " => T.app
set_option autoImplicit false
variable {S : Type} {x y z u : T S} {i j p : Nat}

def d : T S :=
  let a : T (Option (Option (Option S))) := var (some (some none))
  let l := var (some (none : Option (Option S)))
  let r := var (none : Option (Option (Option S)))
  let f := fun t => a ⋅ₗ a ⋅ₗ t ⋅ₗ t
  lam (lam (lam (a ⋅ₗ a ⋅ₗ f l ⋅ₗ f (f r))))
def fork (x y : T S) := d ⋅ₗ d ⋅ₗ x ⋅ₗ y
def a (x : T S) := fork x x
def pow : Nat → T S → T S
  | 0, x => x
  | n+1, x => a (pow n x)

theorem shift (x y : T S) : Red (fork x y) (fork (a x) (a (a y))) := by
  apply Red.trans (Red.app (Red.app Generator.fire .refl) .refl)
  apply Red.trans (Red.app Generator.fire .refl)
  apply Red.trans Generator.fire
  simp only [d,sub,plug,up,ren,Option.map,cancel]
  exact .refl

theorem block (x : T S) (p : Nat) :
    Red (a x) (fork (pow p x) (pow (p+p) x)) := by
  induction p with
  | zero => exact .refl
  | succ p ih =>
    rw [show p+1+(p+1)=p+p+1+1 by omega]
    exact ih.trans (shift _ _)

theorem together (l : Rounds i x y) (r : Rounds i z u) :
    Rounds i (fork x z) (fork y u) := by
  induction l generalizing z with
  | done => cases r; exact .done
  | more v _ ih =>
    cases r with
    | more w t => exact .more (.app (.app (.refl _) v) w) (ih t)

theorem sides (l : Compare i x y) (r : Compare i z u) :
    Compare i (fork x z) (fork y u) := by
  obtain ⟨_,v,w⟩ := l
  obtain ⟨_,b,c⟩ := r
  exact ⟨_,together v b,.app (.app .refl w) c⟩

theorem again (l : Compare i x y) : Compare i (a x) (a y) := sides l l

theorem uniform (p0 : 0 < p) (h : Compare i (pow p x) x)
    (q n : Nat) (n0 : 0 < n) :
    Compare i (pow (q*p+n) x) (pow n x) := by
  cases q with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add]
    exact ⟨_,pad .done (Nat.zero_le _),.refl⟩
  | succ q =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | succ n => exact again (uniform p0 h (q+1) (n+1) (by omega))
      | zero =>
        cases q with
        | zero =>
          rw [Nat.one_mul]
          exact again h
        | succ q =>
          have l := uniform p0 h (q+1) p p0
          have r := uniform p0 h q (p+p) (by omega)
          rw [← Nat.succ_mul] at l
          rw [← Nat.add_assoc,← Nat.succ_mul,← Nat.succ_mul] at r
          obtain ⟨_,v,w⟩ := sides l r
          exact ⟨_,v,(block x p).trans w⟩
termination_by (q,n)
decreasing_by all_goals first | apply Prod.Lex.left; omega | subst_vars; apply Prod.Lex.right; omega

theorem twice (p0 : 0 < p) (h : Compare i (pow p x) x) (q : Nat) :
    Compare (i+i) (pow ((q+1)*p) x) x := by
  rw [Nat.succ_mul]
  exact (uniform p0 h q p p0).right h

open WeakHead (Head Below Path)
open FastestPoint.Development (dev finish)
variable {v w : Closed} {s t m n : Int}

inductive Score : Closed → Int → Prop where
  | leaf : Score Factor.I 0
  | node {x y : Closed} {m n : Int} :
      Score x m → Score y n → Score (fork x y) (2*m - n + 1)

theorem inc (l : Score v m) : Score (a v) (m+1) := by
  rw [show m+1 = 2*m-m+1 by omega]
  exact .node l l

theorem grow (l : Score v m) : ∃ t, Red (dev v) t ∧ Score t m := by
  induction l with
  | leaf => exact ⟨_,.refl,.leaf⟩
  | @node x y i j _ _ lh rh =>
    obtain ⟨X,l,p⟩ := lh
    obtain ⟨Y,r,q⟩ := rh
    refine ⟨fork (a X) (a (a Y)),?_,?_⟩
    · apply Red.trans (Red.app (Red.app .refl l) r)
      apply Red.trans (Red.app Generator.fire .refl)
      apply Red.trans Generator.fire
      simp only [dev,d,sub,plug,up,ren,Option.map,cancel]
      exact .refl
    · rw [show 2*i-j+1 = 2*(i+1)-(j+1+1)+1 by omega]
      exact .node (inc p) (inc (inc q))

theorem cofinal (l : Score v m) (h : Rounds i v w) :
    ∃ t, Red w t ∧ Score t m := by
  induction i generalizing v w with
  | zero => cases h; exact ⟨_,.refl,l⟩
  | succ i ih =>
    cases h with
    | more p r =>
      obtain ⟨_,d,u⟩ := grow l
      obtain ⟨_,a,b⟩ := rectangle r (.step (finish p) d)
      obtain ⟨_,e,g⟩ := ih u a
      exact ⟨_,b.trans e,g⟩

def next1 : Closed :=
  lam (lam (fork (a (var (some none))) (a (a (var none)))))
def next2 (x : Closed) : Closed :=
  lam (fork (a (ren some x)) (a (a (var none))))

theorem h0 (v w : Closed) : Head (fork v w) (next1 ⋅ₗ v ⋅ₗ w) := by
  apply Head.left
  apply Head.left
  exact Head.root
theorem h1 (v w : Closed) : Head (next1 ⋅ₗ v ⋅ₗ w) (next2 v ⋅ₗ w) := by
  apply Head.left
  exact Head.root
theorem h2 (v w : Closed) : Head (next2 v ⋅ₗ w) (fork (a v) (a (a w))) := by
  suffices t : ∀ r : T (Option Empty), sub (plug w) r = fork (a v) (a (a w)) →
      Head (lam r ⋅ₗ w) (fork (a v) (a (a w))) by
    apply t
    simp only [fork,a,d,sub,plug,up,ren,cancel]
  intro r e
  exact e ▸ (Head.root (b := r) (x := w))

inductive Seen : Closed → Int → Prop where
  | zero {x y : Closed} {i j : Int} :
      Score x i → Score y j → Seen (fork x y) (2*i-j+1)
  | one {x y : Closed} {i j : Int} :
      Score x i → Score y j → Seen (next1 ⋅ₗ x ⋅ₗ y) (2*i-j+1)
  | two {x y : Closed} {i j : Int} :
      Score x i → Score y j → Seen (next2 x ⋅ₗ y) (2*i-j+1)

theorem keep (l : Seen v m) (p : Head v w) : Seen w m := by
  cases l with
  | @zero x y i j a b => rw [p.det (h0 x y)]; exact .one a b
  | @one x y i j a b => rw [p.det (h1 x y)]; exact .two a b
  | @two x y i j a b =>
    rw [p.det (h2 x y),show 2*i-j+1 = 2*(i+1)-(j+1+1)+1 by omega]
    exact .zero (inc a) (inc (inc b))

theorem last (l : Seen v m) (p : Path v w) : Seen w m := by
  induction p with
  | refl => exact l
  | step e _ ih => exact ih (keep l e)

theorem readout (l : Score v m) (r : Score w n) (p : Red w v) :
    n = m := by
  induction l generalizing w n with
  | leaf =>
    cases r with
    | leaf => rfl
    | node a b =>
      obtain ⟨_,u,t⟩ := WeakHead.factor p
      have v := last (.zero a b) u
      generalize _ + (1 : Int) = s at v
      cases v <;> cases t
  | node _ _ lh rh =>
    obtain ⟨_,u,t⟩ := WeakHead.factor p
    cases r with
    | leaf =>
      cases u with
      | refl => cases t
      | step e => cases e
    | node a b =>
      have v := last (.zero a b) u
      generalize _ + (1 : Int) = s at v ⊢
      cases v with
      | zero c d =>
        cases t with
        | app e f =>
          cases e with
          | app _ r => rw [lh c r,rh d f]
      | one =>
        cases t with
        | app e _ =>
          cases e with
          | app g _ => cases g
      | two =>
        cases t with
        | app e _ => cases e

theorem distinguish (i j : Nat) (p : Beta (pow i (Factor.I : Closed))
    (pow j (Factor.I : Closed))) : i = j := by
  have h (k : Nat) : Score (pow k Factor.I) k := by
    induction k with
    | zero => exact .leaf
    | succ k ih => exact inc ih
  obtain ⟨_,l,r⟩ := churchRosser.mp p
  obtain ⟨_,c⟩ := count l
  obtain ⟨_,e,g⟩ := cofinal (h i) c
  have := readout g (h j) (r.trans e)
  omega

def op : Closed := lam (a (var none))

theorem applyOp (x : Closed) : Red (op ⋅ₗ x) (a x) := Generator.fire

theorem many : Infinite op := by
  apply Relevant.infiniteOfLambdaI .refl
  simp [op,a,fork,d,Relevant.LambdaI,Relevant.Uses]

#print axioms many
#print axioms twice
#print axioms distinguish
end Branch
```
