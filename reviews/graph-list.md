# Checking the graph test on the single list

19 December 2026 · [Proof](../notes/graph-list.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7868904926) · [Positive](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7868949702) · [Negative](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869105038) · [Converse](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869197135)

The work started from [Graph recursion §7](../notes/graph-recursion.md#7-the-tagged-list) at 443902726cf290f54a755cad462035a970dd6942. Reviewed against the combined tree at cfd1cad47cf0aae1305230dafe6da2076dd14c5d. This is a research checkpoint on #150. It makes no change to the negative rule or the stated status of TLCA 25.

## Scope of the Lean checks

The stdin proof uses the repository's [untyped syntax, substitution and parallel reduction](../formal/FrontierResearch.lean) at Git blob bc29df3b75326013cde0bafab7188a1dfecbaeae. A web gives a partial decoding, ranks, the inequalities for domain and result dependencies and a code at the next level for each subset of the previous level and previous result. The last hypothesis holds in the proof since each level is finite. The kernel checks consequences for arbitrary such data. There is no hypothesis of normalization, closedness for the cost theorem, uniqueness of the coding of a given pair, or a preferred reduction path for the existential criterion.

* **advance** checks forward persistence even at a fixed partial level. The proof uses actual capture-avoiding substitution. **reverseStep** prices a complete inverse parallel step by one extra level. It suffices to insert the full developed operand interpretation as the new domain. The use of sets at that level requires the boundedness lemma for arbitrary subterms.
* **work** checks that the inside-first complete development is one parallel round. **tick** eliminates the newest level at the old assignments and tested result. In the root-redex case the body can be tested entirely at the older level even if the function code is new.
* **clock** and **time** give both equivalences of §1 including zero. **addOne** checks the exact identity for wrapping every node. It is stated for the thresholds k+1 and k. At zero, insertion of a new identity at an old code may be free.
* **stationary** checks (7) for the actual sequence of terms. Its extra hypothesis is a token v coded by the empty domain with result itself at rank zero and a natural height decreasing along result steps that end elsewhere. For a non-v token count the distinct non-v tokens on its result path through the last atom or until just before v, including the source. Give v height zero. Outside the core there are at most the starting rank many such steps and inside at most c non-v tokens since there is no other result cycle. This proves the stated height hypotheses for this graph. The kernel proof proves equality at successive positive indices i ≥ k+c, sufficient since the core is nonempty.

This code does not prove the construction of the finite core, (3)–(6), the installation or the count alternative. They are ordinary arguments. In particular (5) goes beyond soundness, which would give only the implication from a β proof to a hit.

## Checks of the ordinary argument

* Adding a single fresh atom per variable-headed result does not by itself certify the chosen normal syntax. A head returning a whole partial application could have fewer binders. A reviewer caught the need to distinguish I from λu v.u v explicitly. The private atom in each binder domain forbids the shortcut, even for a vacuous binder. At the extra ambient variable a, all the results in A end outside the sets of normal test atoms.
* The three cyclic stage codes are checked under the assignment L itself. The second uses the third for the outer call and itself inside. The third uses the first inside. Free completion adds no new self-domain codes. The first selection of C uses the two traversals with the tag variable and the old input assigned independently. It takes place before the p₀ cycle. Positive derivations are retained with all needed dependencies. No interpretation of a printed output needs a finite bound in that step.
* The smaller-set induction in §4 was checked independently. An earlier version assumed the whole raw prints were low. It is enough to assume the outputs **inside** all ten literal fields are low. In the induction this requires proving the two generator claims first at each size, then iterating the wrapper argument at that same size. A second-domain cycle in g would invalidate the proof even if all first-domain cycles were known.
* For (4) a reviewer checked the arbitrary-operand comparison. Being a zero with a binder-reaching immediate operator at the initial term does not suffice. For example (λx.Ω N) I can become Ω N, where Ω is the usual self-loop. Here every reduct retains a binder-reaching immediate operator by the six head stops. At a shared finished tree, stripping front prefixes leaves the old last argument as a suffix of the target tail. The induction for the old fifth operand uses the size of a **proper target child**, never an unbounded descent along index successors.
* Two independent checks considered the cyclic predicates in (5). The α row tests only a, the ℓ rows test only f and the p₀ row tests only D. Their direct definitions do not assume the arrow equations at those tokens. The private o, exact d_f and d make the corresponding domains singletons up to β once existence is checked. Each C realizer is Q up to β by d_Q. There is no appeal to the yet unproved realization lemma to put Q in every predicate of C. This is the reason to include these extra markers even though the derivation of α at P can use weaker tests.
* A further independent reading checked §§3–8, including the order of installation, and proposed the extension from S to a second fixed class X. Closing the forbidden payloads under a specified backward history gives the strengthened assertion in §6. We rechecked cancellation for the whole allowed forest, where a leftover suffix may contain X and need not equal the empty terminal.
* The unfiltered control is a test of a local estimate. A reviewer proposed using dummy binders before the stream's self-argument. Testing only the number of tail projections misses the resulting n extra rank drops at every call. One cannot assume that writing n after a large computation still gives linear cost. The clock is the transition count itself, and only syntax of the clock is emitted in the preliminary calculation. The bound on the three initial paths has no implication for the size or verification time of the further negative walk.

## Replay

From the dedicated checkout with Lean v4.33.1. The proof imports Std and FrontierResearch. Extract all Lean blocks as one stdin input. The printed dependencies of advance, clock, time and addOne are propext and Quot.sound. For stationary the list also includes Classical.choice. No new axioms or placeholders are used.

```sh
cd formal
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/graph-list.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```lean
import Std
import FrontierResearch
namespace Stage25
open FrontierResearch T
set_option autoImplicit false
variable {W A B : Type}

structure Web (W : Type) where
  rank : W → Nat
  code : W → Prop
  dom : W → W → Prop
  out : W → W
  olderOut : ∀ v k, code v → rank v ≤ k+1 → rank (out v) ≤ k
  olderDom : ∀ v k, code v → rank v ≤ k+1 → ∀ w, dom v w → rank w ≤ k
  insert : ∀ k (s : W → Prop) u, (∀ w, s w → rank w ≤ k) → rank u ≤ k →
    ∃ v, code v ∧ rank v ≤ k+1 ∧ dom v = s ∧ out v = u

abbrev Env (A W : Type) := A → W → Prop
def more (ρ : Env A W) (s : W → Prop) : Env (Option A) W
  | none => s
  | some a => ρ a

variable (g : Web W)

def sees (k : Nat) {A : Type} (ρ : Env A W) : T A → W → Prop
  | var a, w => ρ a w
  | app t u, w =>
    ∃ v, g.code v ∧ g.rank v ≤ k ∧ g.out v = w ∧ sees k ρ t v ∧
      ∀ z, g.dom v z → sees k ρ u z
  | lam t, w =>
    g.code w ∧ g.rank w ≤ k ∧ sees k (more ρ (g.dom w)) t (g.out w)

def bounded (k : Nat) (ρ : Env A W) := ∀ a w, ρ a w → g.rank w ≤ k

theorem bind {k : Nat} {ρ : Env A W} (h : bounded g k ρ)
    (s : W → Prop) (e : ∀ w, s w → g.rank w ≤ k) : bounded g k (more ρ s) := by
  intro a
  cases a with
  | none => exact e
  | some a => exact h a

theorem size {k : Nat} {ρ : Env A W} (h : bounded g k ρ)
    {m : T A} {w : W} (l : sees g k ρ m w) : g.rank w ≤ k := by
  cases m with
  | var a => exact h a w l
  | lam t => exact l.2.1
  | app t u =>
    obtain ⟨v,c,r,rfl,_⟩ := l
    exact g.olderOut v k c (Nat.le_succ_of_le r)

theorem act (k : Nat) (m : T A) (f : A → B) (ρ : Env B W) :
    sees g k ρ (ren f m) = sees g k (fun a => ρ (f a)) m := by
  induction m generalizing B with
  | var a => rfl
  | app m n i j => funext w; simp only [ren, sees, i, j]
  | lam t i =>
    funext w
    have e : (fun a => more ρ (g.dom w) (Option.map f a)) =
        more (fun a => ρ (f a)) (g.dom w) := by funext a; cases a <;> rfl
    simp only [ren, sees, i, e]

theorem subAct (k : Nat) (m : T A) (s : A → T B) (ρ : Env B W) :
    sees g k ρ (sub s m) = sees g k (fun a => sees g k ρ (s a)) m := by
  induction m generalizing B with
  | var a => rfl
  | app m n i j => funext w; simp only [sub, sees, i, j]
  | lam t i =>
    funext w
    have e : (fun a => sees g k (more ρ (g.dom w)) (up s a)) =
        more (fun a => sees g k ρ (s a)) (g.dom w) := by
      funext a
      cases a with
      | none => rfl
      | some a => exact act g k (s a) some (more ρ (g.dom w))
    simp only [sub, sees, i, e]

theorem one (k : Nat) (ρ : Env A W) (m : T (Option A)) (n : T A) :
    sees g k ρ (sub (plug n) m) = sees g k (more ρ (sees g k ρ n)) m := by
  rw [subAct]
  have e : (fun a => sees g k ρ (plug n a)) = more ρ (sees g k ρ n) := by
    funext a
    cases a <;> rfl
  rw [e]

def incl (ρ σ : Env A W) := ∀ a w, ρ a w → σ a w

theorem extend {ρ σ : Env A W} {s t : W → Prop} (e : incl ρ σ)
    (f : ∀ w, s w → t w) : incl (more ρ s) (more σ t) := by
  intro a
  cases a with
  | none => exact f
  | some a => exact e a

theorem mono {k : Nat} {m : T A} {w : W} {ρ σ : Env A W} (e : incl ρ σ)
    (h : sees g k ρ m w) : sees g k σ m w := by
  induction m generalizing w with
  | var a => exact e a w h
  | app m n i j =>
    obtain ⟨v,c,r,rfl,p,q⟩ := h
    exact ⟨v,c,r,rfl,i e p, fun z hz => j e (q z hz)⟩
  | lam t i =>
    exact ⟨h.1,h.2.1,i (extend e (fun _ f => f)) h.2.2⟩

theorem advance {k : Nat} {m n : T A} (p : Par m n)
    {ρ : Env A W} {w : W} (h : sees g k ρ m w) : sees g k ρ n w := by
  induction p generalizing w with
  | var => exact h
  | app _ _ i j =>
    obtain ⟨v,c,r,rfl,l,q⟩ := h
    exact ⟨v,c,r,rfl,i l,fun z hz => j (q z hz)⟩
  | lam _ i => exact ⟨h.1,h.2.1,i h.2.2⟩
  | root _ _ i j =>
    obtain ⟨v,_,_,rfl,l,q⟩ := h
    rw [one]
    exact mono g (extend (fun _ _ f => f) (fun z hz => j (q z hz))) (i l.2.2)

theorem reverseStep {k : Nat} {m n : T A} (p : Par m n)
    {ρ : Env A W} (b : bounded g k ρ) {w : W}
    (h : sees g k ρ n w) : sees g (k+1) ρ m w := by
  induction p generalizing w with
  | var => exact h
  | app _ _ i j =>
    obtain ⟨v,c,r,rfl,l,q⟩ := h
    exact ⟨v,c,Nat.le_succ_of_le r,rfl,i b l,fun z hz => j b (q z hz)⟩
  | lam _ i =>
    exact ⟨h.1,Nat.le_succ_of_le h.2.1,
      i (bind g b _ (g.olderDom _ _ h.1 (Nat.le_succ_of_le h.2.1))) h.2.2⟩
  | @root _ m t n u _ _ i j =>
    have z := size g b h
    rw [one] at h
    have f : ∀ y, sees g k ρ u y → g.rank y ≤ k := fun _ v => size g b v
    obtain ⟨v,c,r,d,o⟩ := g.insert k _ w f z
    refine ⟨v,c,r,o,⟨c,r,?_⟩,?_⟩
    · rw [d,o]
      exact i (bind g b _ f) h
    · rw [d]
      exact fun _ a => j b a

def fire : T A → T A → T A → T A
  | lam _, lam p, q => sub (plug q) p
  | _, p, q => app p q

def dev {A : Type} : T A → T A
  | var a => var a
  | app m n => fire m (dev m) (dev n)
  | lam t => lam (dev t)

theorem work (m : T A) : Par m (dev m) := by
  induction m with
  | var => exact .var _
  | lam _ i => exact .lam i
  | app t u i j =>
    cases t with
    | var => exact .app i j
    | app => exact .app i j
    | lam => cases i with | lam i => exact .root i j

theorem oldFun {k : Nat} {ρ : Env A W} (b : bounded g k ρ) {w : W}
    {m : T A} (e : ∀ t, m ≠ lam t)
    (h : sees g (k+1) ρ m w) : g.rank w ≤ k := by
  cases m with
  | var a => exact b a _ h
  | lam t => exact False.elim (e t rfl)
  | app =>
    obtain ⟨v,c,r,rfl,_⟩ := h
    exact g.olderOut _ _ c r


theorem tick (k : Nat) {A : Type} (m : T A)
    {ρ : Env A W} (b : bounded g k ρ) {w : W}
    (r : g.rank w ≤ k) (h : sees g (k+1) ρ m w) : sees g k ρ (dev m) w := by
  match m with
  | var _ => exact h
  | lam t =>
    exact ⟨h.1,r,tick k t (bind g b _ (g.olderDom _ _ h.1 h.2.1))
      (g.olderOut _ _ h.1 h.2.1) h.2.2⟩
  | app t u =>
    obtain ⟨v,c,l,rfl,p,q⟩ := h
    have s : ∀ z, g.dom v z → sees g k ρ (dev u) z :=
      fun z hz => tick k u b (g.olderDom v k c l z hz) (q z hz)
    match t with
    | var a =>
      exact ⟨v,c,b a _ p,rfl,p,s⟩
    | app a x =>
      have z := oldFun g b (m := app a x) (by intro a e; cases e) p
      exact ⟨v,c,z,rfl,tick k (app a x) b z p,s⟩
    | lam a =>
      change sees g k ρ (sub (plug (dev u)) (dev a)) (g.out v)
      rw [one]
      exact mono g (extend (fun _ _ f => f) s)
        (tick k a (bind g b _ (g.olderDom v k c l)) r p.2.2)
termination_by structural m

def rounds {A : Type} : Nat → T A → T A → Prop
  | 0, m, t => t = m
  | k+1, m, t => ∃ u, Par m u ∧ rounds k u t

def run {A : Type} : Nat → T A → T A
  | 0, m => m
  | k+1, m => run k (dev m)

theorem runs (k : Nat) (m : T A) : rounds k m (run k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k i => exact ⟨dev m,work m,i _⟩

theorem clock {ρ : Env A W} (b : bounded g 0 ρ) {w : W} (r : g.rank w ≤ 0)
    (k : Nat) (m : T A) :
    sees g k ρ m w ↔ sees g 0 ρ (run k m) w := by
  induction k generalizing m with
  | zero => rfl
  | succ k i =>
    have q : bounded g k ρ := fun a z h => Nat.le_trans (b a z h) (Nat.zero_le _)
    rw [run, ← i]
    exact ⟨fun h => tick g k m q (Nat.le_trans r (Nat.zero_le _)) h,
           reverseStep g (work m) q⟩

theorem time {ρ : Env A W} (b : bounded g 0 ρ) {w : W} (r : g.rank w ≤ 0)
    (k : Nat) (m : T A) :
    sees g k ρ m w ↔ ∃ t, rounds k m t ∧ sees g 0 ρ t w := by
  constructor
  · exact fun h => ⟨_,runs k m,(clock g b r k m).mp h⟩
  · induction k generalizing m with
    | zero =>
      rintro ⟨t,e,h⟩
      change t = m at e
      exact e ▸ h
    | succ k i =>
      rintro ⟨t,⟨u,p,d⟩,h⟩
      exact reverseStep g p
        (fun a z l => Nat.le_trans (b a z l) (Nat.zero_le _)) (i u ⟨t,d,h⟩)

def cap (m : T A) : T A := app (lam (var none)) m
def wrap {A : Type} : T A → T A
  | var a => cap (var a)
  | app m n => cap (app (wrap m) (wrap n))
  | lam m => cap (lam (wrap m))

theorem peel (m : T A) : dev (wrap m) = m := by
  have c : ∀ {X : Type} (p : T X), dev (cap p) = dev p := fun _ => rfl
  induction m with
  | var => rfl
  | lam m i =>
    rw [wrap,c,dev,i]
  | app m n i j =>
    have d : dev (app (wrap m) (wrap n)) = app (dev (wrap m)) (dev (wrap n)) := by
      cases m <;> rfl
    rw [wrap,c,d,i,j]

theorem addOne {ρ : Env A W} {k : Nat} (b : bounded g k ρ)
    {w : W} (r : g.rank w ≤ k) (m : T A) :
    sees g (k+1) ρ (wrap m) w ↔ sees g k ρ m w := by
  have h : Par (wrap m) m := by simpa only [peel] using work (wrap m)
  constructor
  · intro l
    simpa only [peel] using tick g k (wrap m) b r l
  · exact reverseStep g h b

#print axioms advance
#print axioms clock
#print axioms time
#print axioms addOne

def idx : Nat → Closed
  | 0 => lam (app (var none) (lam (var none)))
  | i+1 => lam (app (app (ren some (idx i)) (var none)) (lam (var none)))

def den (k : Nat) (i : Nat) := sees g k (fun x : Empty => nomatch x) (idx i)

def included (x y : W) := ∀ a, g.dom x a → g.dom y a

theorem push (k i : Nat) (v : W) :
    den g k (i+1) v ↔
      g.code v ∧ g.rank v ≤ k ∧
        ∃ r, g.code r ∧ g.rank r ≤ k ∧ g.out r = g.out v ∧
          (∃ x, g.code x ∧ g.rank x ≤ k ∧ g.out x = r ∧ den g k i x ∧ included g x v) ∧
          ∀ z, g.dom r z → g.code z ∧ g.rank z ≤ k ∧ g.dom z (g.out z) := by
  unfold den
  simp only [idx, sees, act]
  have h : (fun a => more (fun x : Empty => nomatch x) (g.dom v) (some a)) =
      (fun x : Empty => nomatch x) := by funext a; cases a
  rw [h]
  rfl

structure Potential (v : W) (c : Nat) where
  coded : g.code v
  base : g.rank v = 0
  loop : g.out v = v
  nil : ∀ x, ¬g.dom v x
  height : W → Nat
  positive : ∀ x, x ≠ v → 0 < height x
  limit : ∀ x, height x ≤ g.rank x + c
  drop : ∀ x, g.code x → g.out x ≠ v → height (g.out x) < height x

variable {v : W} {c k i : Nat}

theorem heightBound (h : Potential g v c) {u : W}
    (p : den g k i u) (e : g.out u ≠ v) : i + h.height (g.out u) ≤ k+c := by
  induction i generalizing u with
  | zero =>
    have m : g.rank u ≤ k := p.2.1
    have a := h.limit (g.out u)
    have l := g.olderOut u k p.1 (Nat.le_succ_of_le m)
    omega
  | succ i ih =>
    obtain ⟨_,_,r,b,_,d,⟨x,_,_,rfl,l,_⟩,_⟩ := (push g k i u).mp p
    have z : g.out (g.out x) ≠ v := d ▸ e
    have s : g.out x ≠ v := by
      intro eq
      exact z (by rw [eq,h.loop])
    have a := ih l s
    have f := h.drop _ b z
    rw [d] at f
    omega

theorem terminal (h : Potential g v c) (a : k+c ≤ i) {u : W}
    (p : den g k i u) : g.out u = v := by
  by_cases e : g.out u = v
  · exact e
  · have l := heightBound g h p e
    have r := h.positive _ e
    omega

theorem stationary (h : Potential g v c) (a : k+c ≤ i) (nz : 0 < i) :
    den g k (i+1) = den g k i := by
  funext u
  apply propext
  rw [push]
  have tickAt : ∀ x, den g k i x → g.code x ∧ g.rank x ≤ k := by
    intro x z
    cases i with
    | zero => exact ⟨z.1,z.2.1⟩
    | succ j =>
      rw [push] at z
      exact ⟨z.1,z.2.1⟩
  constructor
  · rintro ⟨cu,ru,r,cr,_,er,⟨x,_,_,ex,s,subd⟩,_⟩
    have y := terminal g h a s
    have e : g.out x = g.out u := by rw [← er, ← ex,y,h.loop]
    cases i with
    | zero => omega
    | succ j =>
      rw [push] at s ⊢
      obtain ⟨_,_,w,cw,rw,eq,⟨z,cz,rz,ez,l,ds⟩,idp⟩ := s
      exact ⟨cu,ru,w,cw,rw,eq.trans e,⟨z,cz,rz,ez,l,fun b t => subd b (ds b t)⟩,idp⟩
  · intro s
    have m := tickAt u s
    have e := terminal g h a s
    exact ⟨m.1,m.2,v,h.coded,by rw [h.base]; omega,h.loop.trans e.symm,
      ⟨u,m.1,m.2,e,s,fun _ l => l⟩,fun y z => (h.nil y z).elim⟩

#print axioms stationary
end Stage25
```
