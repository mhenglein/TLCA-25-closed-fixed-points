# Checking a uniform least term and fixed point combinator

19 December 2026 · [Proof](../notes/graph-recursion.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7868217465) · [Application to the tagged list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7868641022) · [Erasing calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/163#issuecomment-7868399163). Initial base 0d00af5e8ecc208a4998e0d488f8bb5c7992f375, with the [five syntactic cases](../notes/five-erasing-calls.md) at 0f616d8ea9caa7a33c7a223ccf5296cc6d38e451.

## What Lean proves

The stdin block imports Std and only [FrontierResearch](../formal/FrontierResearch.lean) from the project (Git blob bc29df3b75326013cde0bafab7188a1dfecbaeae). In particular no graph or λ-model axiom is added. A token has at most one decoding. Even partial webs with finite coded domains suffice for the first two theorems.

* **least**. For the literal closed U of §2, if s interprets U then it interprets every closed term. Conversely U is among those terms. The proof produces a finite set containing s with all the domain conditions, proves its sufficiency for all terms by structural induction and applies the result to the finite support extracted from U. No finite bound on the web is assumed.
* **leastPoint**. For all semantic inputs F and sets Z, if U · F ⊆ Z and F · Z ⊆ Z then Y · F ⊆ Z. This is the upper inclusion of §3 with the correct base for arbitrary inputs. In particular the witness proof uses the domain of the cyclic predecessor **two** steps back. It proves the predecessor agrees with that inside the set for s by injectivity on the finite union.
* **fixedOpen**. For this same literal Y the open equation holds at the single free variable, in the project's pure β relation. Here the order of the two arguments to k, the number of vacuous binders and the two occurrences of U matter. The outer two applications of an instantiated b are checked on arbitrary one-variable inputs.
* **block**. A deterministic path with at most d possible values has its final value in every preceding block of length d. The list giving the bound may contain repeats. This checks the recurrence step of §4 separately.

For a full web the remaining inference to equality in (2) uses ordinary substitution and β-soundness, finite support, monotonicity and iteration as in §§1–3. The lower inclusion is immediate from closure and the open equation there. Partial codings need not satisfy β-soundness. The other count, extension and separation arguments are ordinary proofs.

## Independent checks and repairs

* A reviewer checked the minimal domain argument and proposed the intersection over all closed terms as the right base. An initial proof first used a block of tags per missing core token. A second reviewer simplified the finite tests. The uniform U now removes the bound on the web. The selector for Y has two different behaviours on the inputs b and K²(b), checked independently. The arbitrary-input base Σ · F and the two-token control are needed for the stronger statement.
* The suggested weak-head loop from U to U J actually reduces an argument. The proof instead excludes **any** abstraction reduct by a two-token core and a fresh arrow. No weak-head calculation is required for this conclusion. The set of universal tokens is closed under taking result predecessors **inside its cycles**, never under arbitrary inverse images.
* The six-token control for (4) uses the second alternative to test the output atom v, while the first tests α. A minimal set for the recursive stream must be minimized over every positive numeral in order to reuse it at the next numeral. Only three consecutive result steps are required to contradict the old web.
* The strongest contrast found among the five cases is between rows 3 and 4. The argument for row 3 minimizes over all forward results, then at every member of the first set uses a fresh extraction. In its three-token check A · A is {p}, since e is missing from A. An earlier calculation included s too. The required membership of p survives. In row 4 there is an old one-step path from h to p. The argument comparing the Wₘ uses positive arities only.
* The independent review of §7 checked the two-operand stops and the direct trials for Wₘ. Testing only the eager decoder λr q.B[r r q] would allow failure on either argument. The normal H that changes just the tag gives a sharper test. The review supplied the lift for its early payloads. On the lifted endpoint any z inside an absorbed argument can remain buried even though the covering head cannot be removed separately. The invariant requires each z to be covered by some applied z, even when the occurrence sits deeper inside a mask.
* The graph model framework is standard. The [finite support and morphism method](https://arxiv.org/pdf/0806.2264#page=16) for ordinary inequations is used with an inverse image of a prefixed set. Neither graph-model completeness for β nor an assumption about a particular minimum equational theory is used. No priority claim is made.

## Replay

From the dedicated checkout with Python 3.12.4 and Lean v4.33.1. The [finite calculation](../experiments/graph-recursion/webs.py) uses the named parser in [template.py](../experiments/small-census/template.py#L769) at Git blob c305b6849f1c5013b035395e5058d772543ba4d2.

```sh
python3.12 -B experiments/graph-recursion/webs.py
export LEAN_NUM_THREADS=1
cd formal
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/graph-recursion.md | lake env lean --stdin
```

Lean passed. The four printed dependency lists use at most propext, Classical.choice and Quot.sound. The computation on partial webs compares literal syntax against a separate enumeration of every subset satisfying (1). It tests the inclusion in leastPoint for the least prefixed set above the given base at every semantic input, and changes J to I as a negative control. The labels are significant, so isomorphic partial webs count separately. The script also checks the two examples and the presence or absence of possible feedback chains over arities 1 through 12 in the row 4 and stream extensions. These checks are bounded and require no randomness.

The initial direct evaluator completed sizes one and two, then I stopped it during size three because it kept re-evaluating the same closed expressions under extra binders. The completed run caches only five closed expressions per web. Both evaluators agree on every case at sizes one and two. The final output was

```text
size cores nonempty-common changed-tag-failures combinator-tests
1 3 1 0 6
2 73 17 0 292
3 13873 1729 18 110984
row 3, row 4, stream and 288 comparisons passed
PASS
```

The last column counts arbitrary semantic arguments, not closed λ-terms. In 18 three-token webs the changed term admitted a token outside the common part.

## Kernel replay

```lean
import Std
import FrontierResearch
namespace WebCheck
set_option autoImplicit false
variable {W : Type}

theorem slide (w : Nat → W) (m : Nat)
    (det : ∀ i j, i < m → j < m → w i = w j → w (i+1) = w (j+1))
    (i j r : Nat) (h : i ≤ j) (b : j+r ≤ m) (e : w i = w j) :
    w (i+r) = w (j+r) := by
  induction r with
  | zero => exact e
  | succ r ih => exact det (i+r) (j+r) (by omega) (by omega) (ih (by omega))

theorem firstBlock (C : List W) (w : Nat → W) (m : Nat)
    (hc : ∀ i, i ≤ m → w i ∈ C)
    (det : ∀ i j, i < m → j < m → w i = w j → w (i+1) = w (j+1)) :
    ∃ i, i < C.length ∧ i ≤ m ∧ w i = w m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases p : ∃ k, k < m ∧ w k = w m
    · obtain ⟨k,b,e⟩ := p
      obtain ⟨i,u,v,g⟩ := ih k b (fun i l => hc i (by omega))
        (fun i j l r => det i j (by omega) (by omega))
      exact ⟨i, u, by omega, g.trans e⟩
    have hn : ((List.range (m+1)).map w).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j l r h
      simp only [List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range] at r
      intro e
      have a := slide w m det i j (m-j) (by omega) (by omega) e
      rw [show j + (m-j) = m by omega] at a
      exact p ⟨_, by omega, a⟩
    have le := hn.length_le_of_subset (l₂ := C) (by
      intro z hz
      obtain ⟨i,bi,rfl⟩ := List.mem_map.mp hz
      exact hc i (by have := List.mem_range.mp bi; omega))
    simp only [List.length_map, List.length_range] at le
    exact ⟨m, by omega, Nat.le_refl _, rfl⟩

theorem block (C : List W) (w : Nat → W) (m a : Nat) (ha : a+C.length ≤ m)
    (hc : ∀ i, i ≤ m → w i ∈ C)
    (det : ∀ i j, i < m → j < m → w i = w j → w (i+1) = w (j+1)) :
    ∃ i, a ≤ i ∧ i < a+C.length ∧ w i = w m := by
  obtain ⟨k,b,_,e⟩ := firstBlock C (fun i => w (a+i)) (m-a)
    (fun i h => hc (a+i) (by omega))
    (fun i j l r => det (a+i) (a+j) (by omega) (by omega))
  rw [show a+(m-a)=m by omega] at e
  exact ⟨a+k, by omega, by omega, e⟩

open FrontierResearch T

structure Graph (W : Type) where
  arr : W → Prop
  dom : W → W → Prop
  out : W → W

def denotes (g : Graph W) {A : Type} (ρ : A → W → Prop) : T A → W → Prop
  | var a, w => ρ a w
  | app t u, w =>
    ∃ v, g.arr v ∧ g.out v = w ∧ denotes g ρ t v ∧
      ∀ z, g.dom v z → denotes g ρ u z
  | lam t, w =>
    g.arr w ∧ denotes g (fun x => match x with
      | none => g.dom w | some a => ρ a) t (g.out w)

structure Pool (g : Graph W) (H : W → Prop) : Prop where
  coded : ∀ r, H r → g.arr r
  self : ∀ r, H r → g.dom r r
  next : ∀ r, H r → H (g.out r)
  prev : ∀ r, H r → ∃ p, H p ∧ g.out p = r
  same : ∀ r, H r → g.dom (g.out r) = g.dom r
  inside : ∀ r, H r → ∀ z, g.dom r z → H z
  trans : ∀ r, H r → ∀ z, g.dom r z → ∀ v, g.dom z v → g.dom r v

theorem sound (g : Graph W) (H : W → Prop) (h : Pool g H) {A : Type}
    (t : T A) (ρ : A → W → Prop) (r : W) (u : H r)
    (e : ∀ a z, g.dom r z → ρ a z) : denotes g ρ t r := by
  induction t generalizing r with
  | var a => exact e a r (h.self r u)
  | app t l i j =>
    obtain ⟨p, hp, b⟩ := h.prev r u
    have same : g.dom p = g.dom r := by rw [← b, h.same p hp]
    refine ⟨p,h.coded p hp,b,i ρ p hp (by rw [same]; exact e),?_⟩
    intro z hz
    rw [same] at hz
    exact j ρ z (h.inside r u z hz) (fun a v hv => e a v (h.trans r u z hz v hv))
  | lam t i =>
    refine ⟨h.coded r u, i _ _ (h.next r u) ?_⟩
    rw [h.same r u]
    intro a z hz
    cases a with
    | none => exact hz
    | some a => exact e a z hz

theorem closed (g : Graph W) (H : W → Prop) (h : Pool g H) (t : Closed)
    (r : W) (u : H r) : denotes g (fun x : Empty => nomatch x) t r :=
  sound g H h t _ r u (fun x => nomatch x)


abbrev PredW (W : Type) := W → Prop
def Sub (P Q : PredW W) := ∀ z, P z → Q z
def Small (P : PredW W) := ∃ l : List W, ∀ z, P z → z ∈ l

theorem exactList {P : PredW W} (h : Small P) :
    ∃ l : List W, l.Nodup ∧ ∀ z, P z ↔ z ∈ l := by
  classical
  obtain ⟨l,e⟩ := h
  induction l generalizing P with
  | nil => exact ⟨[], by simp, fun z => ⟨e z, by simp⟩⟩
  | cons a l ih =>
    obtain ⟨r,d,u⟩ := ih (P := fun z => P z ∧ z ≠ a)
      (fun z h => (List.mem_cons.mp (e z h.1)).resolve_left h.2)
    by_cases ha : P a
    · refine ⟨a :: r, List.nodup_cons.mpr ⟨by rw [← u]; simp, d⟩, ?_⟩
      intro z
      rw [List.mem_cons, ← u]
      by_cases b : z = a
      · subst z; simp [ha]
      · simp [b]
    · refine ⟨r,d,?_⟩
      intro z
      rw [← u]
      exact ⟨fun p => ⟨p,fun h => ha (h ▸ p)⟩, And.left⟩

theorem subSmall {P Q : PredW W} (f : Small P) (s : Sub Q P) : Small Q := by
  obtain ⟨l,e⟩ := f
  exact ⟨l, fun z h => e z (s z h)⟩

theorem used (P T : PredW W) (f : W → W) (fin : Small P)
    (onto : ∀ z, P z → ∃ x, P x ∧ T x ∧ f x = z) (a : W) (pa : P a) :
    T a ∧ P (f a) := by
  classical
  obtain ⟨l,d,e⟩ := exactList fin
  have m := (e a).mp pa
  apply Classical.byContradiction
  intro n
  have h : l ⊆ (l.erase a).map f := by
    intro z hz
    have pz := (e z).mpr hz
    obtain ⟨x,px,tx,rfl⟩ := onto z pz
    have ne : x ≠ a := by
      intro b; subst x; exact n ⟨tx,pz⟩
    exact List.mem_map.mpr ⟨x,(List.mem_erase_of_ne ne).mpr ((e x).mp px),rfl⟩
  have k := d.length_le_of_subset h
  rw [List.length_map, List.length_erase_of_mem m] at k
  have := List.length_pos_of_mem m
  omega

theorem minimal {good : PredW W → Prop} {P : PredW W}
    (f : Small P) (h : good P) :
    ∃ A, Small A ∧ good A ∧ ∀ B, good B → Sub B A → Sub A B := by
  classical
  suffices ∀ n (l : List W) (Q : PredW W), l.length = n → good Q →
      (∀ z, Q z → z ∈ l) → ∃ A, Small A ∧ good A ∧
        ∀ B, good B → Sub B A → Sub A B by
    obtain ⟨l,k⟩ := f
    exact this _ l P rfl h k
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l Q len hq e
    by_cases t : ∃ B, good B ∧ Sub B Q ∧ ∃ z, Q z ∧ ¬B z
    · obtain ⟨B,hb,s,z,q,neg⟩ := t
      have a := e z q
      have u : (l.erase z).length < n := by
        rw [List.length_erase_of_mem a]
        have := List.length_pos_of_mem a
        omega
      refine ih _ u (l.erase z) B rfl hb ?_
      intro x v
      have ne : x ≠ z := by intro k; subst x; exact neg v
      exact (List.mem_erase_of_ne ne).mpr (e x (s x v))
    · refine ⟨Q,⟨l,e⟩,hq,?_⟩
      intro B hb s z q
      exact Classical.byContradiction (fun b => t ⟨B,hb,s,z,q,b⟩)

theorem unique (P : PredW W) (f : W → W) (fin : Small P)
    (onto : ∀ z, P z → ∃ x, P x ∧ f x = z)
    {x y : W} (px : P x) (py : P y) (e : f x = f y) : x = y := by
  classical
  apply Classical.byContradiction
  intro n
  have k : ∀ z, P z → ∃ u, P u ∧ u ≠ x ∧ f u = z := by
    intro z p
    obtain ⟨u,h,rfl⟩ := onto z p
    by_cases b : u = x
    · subst u; exact ⟨y,py,Ne.symm n,e.symm⟩
    · exact ⟨u,h,b,rfl⟩
  exact (used P (fun u => u ≠ x) f fin k x px).1 rfl

variable (g : Graph W)
def ap (X Y : PredW W) (z : W) :=
  ∃ v, g.arr v ∧ g.out v = z ∧ X v ∧ Sub (g.dom v) Y

def kr (X : PredW W) (v : W) := g.arr v ∧ X (g.out v)
def inside (X : PredW W) := ap g X (kr g (kr g X))
def pair (X : PredW W) := ap g X (inside g X)
def J : Closed := lam (app (var none) (app (var none) (var none)))
def a : Closed := lam (app (app (var none)
  (app (var none) (lam (lam (var (some (some none))))))) (ren some J))
def U : Closed := app a a
def sem (t : Closed) := denotes g (fun x : Empty => nomatch x) t

theorem jBody (v : W) : sem g J v ↔
    g.arr v ∧ ap g (g.dom v) (ap g (g.dom v) (g.dom v)) (g.out v) := Iff.rfl
theorem aBody (v : W) : sem g a v ↔
    g.arr v ∧ ap g (pair g (g.dom v)) (sem g J) (g.out v) := Iff.rfl

variable {X Y P Q : PredW W}
theorem mono (h : Sub X Y) (i : Sub P Q) : Sub (ap g X P) (ap g Y Q) := by
  rintro z ⟨v,r,e,t,d⟩
  exact ⟨v,r,e,h _ t,fun u b => i u (d u b)⟩

theorem smallAp (h : Small X) : Small (ap g X Y) := by
  obtain ⟨l,f⟩ := h
  refine ⟨l.map g.out,?_⟩
  rintro z ⟨v,_,e,x,_⟩
  exact List.mem_map.mpr ⟨v,f v x,e⟩

theorem step (fin : Small X) (h : Sub X (ap g X Y)) (v : W) (p : X v) :
    (g.arr v ∧ Sub (g.dom v) Y) ∧ X (g.out v) := by
  refine used X (fun r => g.arr r ∧ Sub (g.dom r) Y) g.out fin ?_ v p
  intro z hz
  obtain ⟨u,r,e,k,d⟩ := h z hz
  exact ⟨u,k,⟨r,d⟩,e⟩

theorem predecessor (h : Sub X (ap g X Y)) (z : W) (p : X z) :
    ∃ x, X x ∧ g.out x = z := by
  obtain ⟨u,_,e,k,_⟩ := h z p
  exact ⟨u,k,e⟩

theorem transPair (u : Sub X Y) : Sub (pair g X) (pair g Y) :=
  mono g u (mono g u (fun _ h => ⟨h.1,h.2.1,u _ h.2.2⟩))

theorem inward (u : Sub X (sem g a)) : Sub (inside g X) X := by
  rintro z ⟨v,_,e,x,d⟩
  obtain ⟨_,r,_,l,⟨w,_,b,t,_⟩,_⟩ := (aBody g v).mp (u v x)
  rw [← e, ← l, ← b]
  exact (d w t).2.2

theorem rotate (u : Sub X (sem g a)) : Sub (pair g X) (ap g (pair g X) (sem g J)) := by
  rintro z ⟨v,_,rfl,h,d⟩
  exact mono g (transPair g (fun x k => inward g u x (d x k))) (fun _ i => i)
    (g.out v) ((aBody g v).mp (u v h)).2

theorem jTest (fin : Small X) (h : Sub X (ap g X Y))
    {r : W} (u : X r) (j : sem g J r) (d : Sub (g.dom r) X) :
    g.dom r r ∧ Sub (g.dom r) (ap g (g.dom r) (g.dom r)) := by
  obtain ⟨_,q,_,e,m,n⟩ := (jBody g r).mp j
  have b := unique X g.out fin (predecessor g h) (d q m) u e
  subst q
  exact ⟨m,n⟩

theorem poolFrom (fin : Small X) (h : Sub X (ap g X Y))
    (j : Sub X (sem g J)) (p : W) (hp : X p) (eq : g.dom p = X) :
    Pool g X := by
  have k : Sub X (ap g X X) := by
    have t := (jTest g fin h hp (j p hp) (by rw [eq]; intro v x; exact x)).2
    rwa [eq] at t
  have D (r : W) (u : X r) : Sub (g.dom r) X := (step g fin k r u).1.2
  have t (r : W) (u : X r) := jTest g fin k u (j r u) (D r u)
  have inner (r : W) (u : X r) (z : W) (hz : g.dom r z) :=
    step g (subSmall fin (D r u)) (t r u).2 z hz
  refine ⟨fun r u => (step g fin k r u).1.1, fun r u => (t r u).1,
    fun r u => (step g fin k r u).2, predecessor g k, ?_, D,
    fun r u z hz => (inner r u z hz).1.2⟩
  intro r u
  have o := (step g fin k r u).2
  have ox := (inner r u r (t r u).1).2
  obtain ⟨q,m,e⟩ := predecessor g (t (g.out r) o).2 (g.out r) (t (g.out r) o).1
  have b := unique X g.out fin (predecessor g k) (D _ o _ m) u e
  subst q
  funext z
  exact propext ⟨(inner r u _ ox).1.2 z,(inner _ o r m).1.2 z⟩

theorem witness (finiteDom : ∀ x, g.arr x → Small (g.dom x)) (s : W)
    (h : sem g U s) : ∃ A, Small A ∧ Pool g A ∧ A s := by
  let Good := fun X => Sub X (sem g a) ∧ ap g (pair g X) (sem g J) s
  change ap g (sem g a) (sem g a) s at h
  obtain ⟨r,w,e,u,b⟩ := h
  have init : Good (g.dom r) := ⟨b, e ▸ ((aBody g r).mp u).2⟩
  obtain ⟨A,f,⟨a1,a2⟩,m⟩ := minimal (good := Good) (finiteDom r w) init
  have X : Small (pair g A) := smallAp g f
  have cy := rotate g a1
  obtain ⟨v,_,ev,xv,_⟩ := a2
  have xs : pair g A s := ev ▸ (step g X cy v xv).2
  obtain ⟨p,_,ep,pa,dp⟩ := xs
  have d : Sub (g.dom p) A := fun z t => inward g a1 z (dp z t)
  have sub := m (g.dom p)
    ⟨fun z t => a1 z (d z t),ep ▸ ((aBody g p).mp (a1 p pa)).2⟩ d
  have eq : g.dom p = A := funext fun z => propext ⟨d z,sub z⟩
  have k : Sub A (inside g A) := fun z t => dp z (sub z t)
  have ya : Sub (pair g A) A := by
    rintro z ⟨l,_,rfl,x,_⟩
    exact (step g f k l x).2
  have as' := (step g f k p pa).2
  have sa : A s := ep ▸ as'
  obtain ⟨q,hq,e⟩ := predecessor g cy s (by rw [← ev]; exact (step g X cy v xv).2)
  have bq := unique A g.out f (predecessor g k) (ya q hq) pa (e.trans ep.symm)
  subst q
  have aj := (step g X cy p hq).1.2
  rw [eq] at aj
  exact ⟨A,f,poolFrom g f k aj p pa eq,sa⟩

theorem least (finiteDom : ∀ x, g.arr x → Small (g.dom x))
    (t : Closed) (s : W) (h : sem g U s) : sem g t s := by
  obtain ⟨A,_,b,u⟩ := witness g finiteDom s h
  exact closed g A b t s u

def ident : Closed := lam (var none)
def H : Closed := lam (lam (ren some (ren some ident)))
def b : Closed :=
  let y := var (some (none : Option Empty))
  let k := var (none : Option (Option Empty))
  let u := ren some (ren some U)
  let i := ren some (ren some ident)
  let h := ren some (ren some H)
  let yy := lam (lam (ren some (ren some y)))
  let r := app (app (app (app y u) u) i) h
  lam (lam (app (app k r) (app (app y (app (app y yy) i)) k)))

def leftR (A : PredW W) :=
  ap g (ap g (ap g (ap g A (sem g U)) (sem g U)) (sem g ident)) (sem g H)
def inner (A : PredW W) := ap g (inside g A) (sem g ident)
def feed (A C : PredW W) := ap g (ap g A (inner g A)) C
def body (A C : PredW W) := ap g (ap g C (leftR g A)) (feed g A C)

theorem bBody (p : W) : sem g b p ↔
    g.arr p ∧ g.arr (g.out p) ∧ body g (g.dom p) (g.dom (g.out p)) (g.out (g.out p)) :=
  Iff.rfl

theorem km (u : Sub X Y) : Sub (kr g X) (kr g Y) :=
  fun _ h => ⟨h.1,u _ h.2⟩
theorem idSub : Sub X X := fun _ h => h
theorem lm (u : Sub X Y) : Sub (leftR g X) (leftR g Y) :=
  mono g (mono g (mono g (mono g u idSub) idSub) idSub) idSub
theorem bm (u : Sub X Y) (v : Sub P Q) : Sub (body g X P) (body g Y Q) :=
  mono g (mono g v (lm g u)) (mono g
    (mono g u (mono g (mono g u (km g (km g u))) idSub)) v)

theorem inv (h : Sub X (sem g b)) :
    Sub (ap g (ap g X P) Q) (body g P Q) := by
  rintro z ⟨v,_,rfl,⟨p,_,rfl,e,d⟩,c⟩
  exact bm g d c _ ((bBody g p).mp (h p e)).2.2

theorem constSub : Sub (ap g (kr g P) Q) P := by
  rintro z ⟨v,_,rfl,h,_⟩
  exact h.2

theorem identSub : Sub (ap g (sem g ident) P) P := by
  rintro z ⟨v,_,rfl,h,d⟩
  exact d _ (show g.dom v (g.out v) from h.2)

theorem firstTest (u : Sub X (sem g b)) :
    Sub (leftR g (kr g (kr g X))) (sem g ident) := by
  have d : Sub (ap g (ap g (kr g (kr g X)) (sem g U)) (sem g U)) X :=
    fun _ h => constSub g _ (mono g (constSub g) idSub _ h)
  intro z h
  have e := inv g u _ (mono g (mono g d idSub) idSub _ h)
  change ap g (ap g (kr g (kr g (sem g ident))) _) _ _ at e
  exact constSub g _ (mono g (constSub g) idSub _ e)

theorem inn (u : Sub X (sem g b)) : Sub (inner g X) X := by
  intro z h
  have e := inv g u _ h
  have m : Sub (ap g (sem g ident) (leftR g (kr g (kr g X)))) (sem g ident) :=
    fun _ t => firstTest g u _ (identSub g _ t)
  have n : Sub (feed g (kr g (kr g X)) (sem g ident)) X :=
    fun _ t => constSub g _ (mono g (constSub g) idSub _ t)
  exact identSub g _ (mono g m n _ e)

variable (finiteDom : ∀ x, g.arr x → Small (g.dom x))
include finiteDom in
theorem ideal : Sub (ap g (sem g U) P) (sem g U) := by
  rintro z ⟨r,_,rfl,j,_⟩
  obtain ⟨A,_,h,p⟩ := witness g finiteDom _ j
  exact closed g A h U _ (h.next r p)

include finiteDom in
theorem secondTest (u : Sub X (sem g b)) : Sub (leftR g X) (sem g U) := by
  have d : Sub (ap g (ap g X (sem g U)) (sem g U)) (sem g U) := by
    intro z h
    have k := inv g u z h
    exact ideal g finiteDom _ (mono g (ideal g finiteDom) idSub _ k)
  intro z h
  exact ideal g finiteDom _
    (mono g (fun w t => ideal g finiteDom w (mono g d idSub w t)) idSub z h)

theorem twoOut {A : PredW W} (h : Sub A (inner g A)) (x : W) (hx : A x) :
    ∃ p, A p ∧ Sub (g.dom (g.out p)) (sem g ident) ∧ g.out (g.out p) = x := by
  obtain ⟨v,_,e,⟨p,_,rfl,j,_⟩,d⟩ := h x hx
  exact ⟨p,j,d,e⟩

theorem joinSmall (f : Small X) (q : Small Y) : Small (fun x => X x ∨ Y x) := by
  obtain ⟨l,e⟩ := f
  obtain ⟨k,g'⟩ := q
  refine ⟨l ++ k,?_⟩
  intro z h
  exact List.mem_append.mpr (h.imp (e z) (g' z))

include finiteDom in
theorem onPool {A F : PredW W} {p : W} (fin : Small A) (h : Sub A (inner g A))
    (pa : A p) (c : Sub (g.dom (g.out p)) (kr g F))
    (u : sem g U (g.out (g.out p))) :
    ap g (sem g U) F (g.out (g.out p)) := by
  obtain ⟨R,fr,r,rs⟩ := witness g finiteDom _ u
  let O := fun a => g.out (g.out a)
  let V := fun a => A a ∨ R a
  have orbit (x : W) (rx : R x) : ∃ y, R y ∧ O y = x := by
    obtain ⟨t,k,e⟩ := r.prev x rx
    obtain ⟨z,b,f⟩ := r.prev t k
    exact ⟨z,b,(congrArg g.out f).trans e⟩
  have pre : ∀ x, V x → ∃ q, V q ∧ O q = x := by
    rintro x (a | b)
    · obtain ⟨v,l,_,e⟩ := twoOut g h x a
      exact ⟨v,Or.inl l,e⟩
    · obtain ⟨v,l,e⟩ := orbit _ b
      exact ⟨v,Or.inr l,e⟩
  obtain ⟨v,rv,e⟩ := orbit _ rs
  have ep : v = p := unique V O (joinSmall fin fr) pre (Or.inr rv) (Or.inl pa) e
  subst v
  have rp := r.next p rv
  refine ⟨g.out p,r.coded _ rp,rfl,closed g R r U _ rp,?_⟩
  intro z dz
  obtain ⟨q,rq,eq⟩ := r.prev z (r.inside _ rp _ dz)
  have a := r.self q rq
  rw [← r.same q rq,eq] at a
  rw [← eq]
  exact (c q (r.trans _ rp z dz q a)).2

def base (F : PredW W) := ap g (sem g U) F
def Ybody : T (Option Empty) :=
  app (app (ren some b) (ren some b)) (lam (var (some none)))
def Yterm : Closed := lam Ybody
def output (F : PredW W) := ap g (ap g (sem g b) (sem g b)) (kr g F)

theorem unfoldY (F : PredW W) : Sub (ap g (sem g Yterm) F) (output g F) := by
  rintro z ⟨r,_,rfl,j,c⟩
  have y : output g (g.dom r) (g.out r) := j.2
  exact mono g idSub (km g c) _ y

include finiteDom in
theorem leastPoint (F Z : PredW W) (b0 : Sub (base g F) Z)
    (pre : Sub (ap g F Z) Z) : Sub (ap g (sem g Yterm) F) Z := by
  classical
  intro z hz
  apply Classical.byContradiction
  intro nz
  let Good := fun A =>
    Sub A (sem g b) ∧ ∃ w, ap g (ap g (sem g b) A) (kr g F) w ∧ ¬Z w
  obtain ⟨v,cv,rfl,⟨r,cr,rfl,t,d⟩,e⟩ := unfoldY g F z hz
  have i : Good (g.dom r) :=
    ⟨d,_,⟨_,cv,rfl,⟨r,cr,rfl,t,idSub⟩,e⟩,nz⟩
  obtain ⟨A,fin,⟨u,w,k,n⟩,mn⟩ := minimal (good := Good) (finiteDom r cr) i
  have a : body g A (kr g F) w := inv g idSub _ k
  have out : ∃ s, feed g A (kr g F) s ∧ ¬Z s := by
    apply Classical.byContradiction
    intro no
    have yes : Sub (feed g A (kr g F)) Z := fun s h =>
      Classical.byContradiction fun ne => no ⟨s,h,ne⟩
    exact n (pre w (mono g (constSub g) yes w a))
  obtain ⟨s,⟨l,cl,rfl,⟨p,cp,rfl,pa,dp⟩,c⟩,ns⟩ := out
  have d' : Sub (g.dom p) A := fun x y => inn g u x (dp x y)
  have j : Good (g.dom p) :=
    ⟨fun x h => u x (d' x h),_,⟨_,cl,rfl,⟨p,cp,rfl,u _ pa,idSub⟩,c⟩,ns⟩
  have cyc : Sub A (inner g A) := fun x t' => dp x (mn _ j d' x t')
  have sel := (used A (fun y => Sub (g.dom (g.out y)) (sem g ident))
    (fun y => g.out (g.out y)) fin (twoOut g cyc) p pa).1
  have r' := ((bBody g p).mp (u p pa)).2.2
  have h : Sub (ap g (g.dom (g.out p)) (leftR g (g.dom p))) (sem g U) :=
    fun _ v' => secondTest g finiteDom j.1 _ (identSub g _ (mono g sel idSub _ v'))
  have su : sem g U (g.out (g.out p)) := ideal g finiteDom _ (mono g h idSub _ r')
  exact ns (b0 _ (onPool g finiteDom fin cyc pa c su))

local infixl:70 " ⋅ₗ " => T.app
abbrev Open := T (Option Empty)
def i0 : Open := ren some ident
def h0 : Open := ren some H
def b0 : Open := ren some b
def f0 : Open := var none
def k2 (t : Open) := const (const t)
def r0 (t : Open) := t ⋅ₗ ren some U ⋅ₗ ren some U ⋅ₗ i0 ⋅ₗ h0
def raw (y k : Open) :=
  k ⋅ₗ r0 y ⋅ₗ (y ⋅ₗ (y ⋅ₗ k2 y ⋅ₗ i0) ⋅ₗ k)

theorem outer (y k : Open) : Beta (b0 ⋅ₗ y ⋅ₗ k) (raw y k) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [Option.map,ren,sub,plug,up,renRen,subRen,subId]
  rw [← subRen y (fun x => some (some x)) var, subId, ← renRen y some some]
  have t : lam (lam (ren some (ren some y))) = k2 y := by
    simp only [k2,const,ren,renRen]
    rfl
  rw [t]
  exact .refl

theorem dropTwo (a b c : Open) : Beta (k2 a ⋅ₗ b ⋅ₗ c) a :=
  .trans (.app (constApply _ _) .refl) (constApply _ _)

theorem selector : Beta (r0 (k2 b0)) i0 := by
  apply Beta.trans (Beta.app (Beta.app (dropTwo _ _ _) .refl) .refl)
  apply Beta.trans (outer i0 h0)
  exact dropTwo i0 _ _

theorem back : Beta (b0 ⋅ₗ k2 b0 ⋅ₗ i0) b0 := by
  apply Beta.trans (outer _ _)
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans (Beta.app selector .refl)
  apply Beta.trans Beta.root
  exact dropTwo b0 _ _

theorem fixedOpen :
    Beta (ren some Yterm ⋅ₗ f0) (f0 ⋅ₗ (ren some Yterm ⋅ₗ f0)) := by
  have k : Beta (ren some Yterm ⋅ₗ f0) (b0 ⋅ₗ b0 ⋅ₗ const f0) := .root
  apply Beta.trans k
  apply Beta.trans (outer b0 (const f0))
  exact .app (constApply _ _) ((Beta.app (Beta.app .refl back) .refl).trans k.symm)

#print axioms least
#print axioms leastPoint
#print axioms fixedOpen
#print axioms block
end WebCheck
```
