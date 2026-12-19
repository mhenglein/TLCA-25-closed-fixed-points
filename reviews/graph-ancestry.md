# Checking the reduction paths for graph judgments

19 December 2026 · [Proof](../notes/graph-ancestry.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869405067) · [First reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869452780) · [Revised core](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7869588571)

Started at f8ac8e019f5ef7392d956e5d1167acbfaeebae80 with the earlier [graph calculation](../notes/graph-list.md). Combined with the unrelated census wording correction at f2ebc169d5e2e422b8813eb3b164ec8a7e8d5b9f. Only working notes and this stdin check are in scope. The finite count remains open.

## What is checked in Lean

There is a concrete soundness question in §5. If the different uses of one operand are allowed to contract different redexes, do we have any way back to ordinary β? The proof below uses the actual [FrontierResearch syntax and relations](../formal/FrontierResearch.lean) (Git blob bc29df3b75326013cde0bafab7188a1dfecbaeae). It defines a coloured term type M, one-layer simultaneous substitution, coloured parallel steps P and ordinary readings Reads. It uses no hypothesis from the proposed count.

* The colours are an arbitrary type C. In a binder body the variables are in the disjoint sum of C and the old context. An application supplies a function from C to the operands. The proof uses induction on the syntax tree, so it includes all finite nonempty palettes in the argument. A reading uses a function on free variables, mapping all colours at a binder to its single ordinary bound variable. Every operand at an application has to give the **same** ordinary reading.
* **full** and **triangle** cover the full coloured development and completion of any selected parallel step to that development. The binder case uses renaming and simultaneous substitution at every colour. **stdStep** uses ordinary parallel reduction, including under binders.
* **recover** starts with a reading of the original term and any k coloured rounds. It produces k further coloured rounds to a term reading as k full ordinary developments of the original. The intermediate coloured terms need no readings. This checks the quantifiers of (3) and the particular direction needed in §5.
* **conserve** starts with a nonempty palette, readings at both endpoints and a coloured reduction between them. It concludes ordinary β-equivalence of the two readings. The invariant Good at intermediate steps requires one β-class for the different operands. An intermediate term need not read as a single term literally. The substitution lemma uses this invariant on the actual function body, so independently changed occurrences are covered.

These theorems do not imply that a coloured parallel step between coherent terms projects to one ordinary parallel step. In particular the terminal argument uses β-equivalence and a finite search for a bound. The construction of the typed trees, the height and stage arguments, projection to displays and all applications to the one-list operator are ordinary proofs.

## Independent checks and limits

* A reviewer checked the direct four-predicate reading. Appending fresh variables in (1) is essential. For the reverse implication start with a test on one fresh variable. The arrow condition at α uses the absence of a v reading for a bare variable, so the uncontracted outer application cannot make a spurious a D L endpoint. The lift to actual fixed spellings was checked independently with names identified at successive binders. The example with a waiting q shows why one cannot uniformly bound completion from syntax of the reading alone on promised inputs.
* In the height argument one must cut the edges through the **retained** domains. An occurrence of a dropped type becomes a stop carrying the actual retained variable proof. A reviewer checked that a new active cut must then have a smaller height, including an application that becomes a cut by substitution at its operator. The stop's marker proof must also be developed. There is no claim that the marked term is unconditionally a legal replacement in the original graph.
* The same check caught a distinction at [C]α. The selected d_Q copy normalizes. A different proof on another C token might ignore redexes in the same spelling of Q. Unused colours therefore need the d_Q proof specifically. Keying the colours by the binder's code as well as the demanded member ensures that every occurrence of q in the D test, including the one in the recursive call, uses such a colour. The exact-normal check uses only the ambient marks that remain on the final grammar path. A nested A binder may return an earlier A name. Requiring the newest one on arbitrary open terms would be incorrect.
* A separate review checked recovery at the f and D stages. Developing f f creates at most five further waiting binders there. The selected input is passed to an entire child slot, so blocks can be finished from the inside in the same rounds. A leading D can open its recursive occurrence under a pending binder. It cannot manufacture a new reference colour to that binder. Merely checking the two uses of q at the traversal heads would be insufficient.
* A third review covered the combined argument of §§3–7, including replacement of a marked payload in (4). In (5) the cost cₙ+j+k comes from the comparison arm starting at the literal iterates. Restrictions for different comparisons may give different reductions of X. A comparison can have both costs one at a spelling already containing arbitrarily late developed terms. The existence of a path at every tested depth in the control comes from the single unfiltered seed. The example cannot be used as a merger of the full negative schedule.

## Replay

Lean v4.33.1, stdin only. Run from the dedicated checkout. The printed dependencies are propext for full and stdStep, and propext with Quot.sound for triangle, recover and conserve.

```sh
cd formal
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/graph-ancestry.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```lean
import Std
import FrontierResearch

namespace Families25
set_option autoImplicit false

inductive M (C : Type) : Type → Type 1 where
  | vr {A} : A → M C A
  | ap {A} : M C A → (C → M C A) → M C A
  | fn {A} : M C (Sum C A) → M C A

open M
variable {A B C D : Type}

def liftC (f : A → B) : Sum C A → Sum C B
  | .inl i => .inl i
  | .inr a => .inr (f a)

def ren {A B : Type} (f : A → B) : M C A → M C B
  | vr a => vr (f a)
  | ap m n => ap (ren f m) (fun i => ren f (n i))
  | fn m => fn (ren (liftC f) m)

def up (s : A → M C B) : Sum C A → M C (Sum C B)
  | .inl i => vr (.inl i)
  | .inr a => ren Sum.inr (s a)

def sub {A B : Type} (s : A → M C B) : M C A → M C B
  | vr a => s a
  | ap m n => ap (sub s m) (fun i => sub s (n i))
  | fn m => fn (sub (up s) m)

def openC (n : C → M C A) : Sum C A → M C A
  | .inl i => n i
  | .inr a => vr a

theorem rr (m : M C A) (r : A → B) (s : B → D) :
    ren s (ren r m) = ren (fun x => s (r x)) m := by
  induction m generalizing B D with
  | vr => rfl
  | ap _ _ i j => simp only [ren,i,j]
  | fn _ i =>
    rw [ren,ren,ren,i]
    congr 2
    funext a
    cases a <;> rfl

theorem sr (m : M C A) (r : A → B) (s : B → M C D) :
    sub s (ren r m) = sub (fun x => s (r x)) m := by
  induction m generalizing B D with
  | vr => rfl
  | ap _ _ i j => simp only [ren,sub,i,j]
  | fn _ i =>
    rw [ren,sub,sub,i]
    congr 2
    funext a
    cases a <;> rfl

theorem rs (m : M C A) (s : A → M C B) (r : B → D) :
    ren r (sub s m) = sub (fun x => ren r (s x)) m := by
  induction m generalizing B D with
  | vr => rfl
  | ap _ _ i j => simp only [ren,sub,i,j]
  | fn _ i =>
    rw [sub,ren,sub,i]
    congr 2
    funext a
    cases a with
    | inl => rfl
    | inr => simp only [up,rr]; rfl

theorem ss (m : M C A) (s : A → M C B) (t : B → M C D) :
    sub t (sub s m) = sub (fun x => sub t (s x)) m := by
  induction m generalizing B D with
  | vr => rfl
  | ap _ _ i j => simp only [sub,i,j]
  | fn _ i =>
    rw [sub,sub,sub,i]
    congr 2
    funext a
    cases a with
    | inl => rfl
    | inr => simp only [up,sr,rs]

theorem idsub (m : M C A) : sub vr m = m := by
  induction m with
  | vr => rfl
  | ap _ _ i j => simp only [sub,i,j]
  | @fn A _ i =>
    have e : @up A A C vr = vr := by funext a; cases a <;> rfl
    rw [sub,e,i]

theorem rOp (m : M C (Sum C A)) (n : C → M C A) (r : A → B) :
    ren r (sub (openC n) m) =
      sub (openC (fun i => ren r (n i))) (ren (liftC r) m) := by
  rw [rs,sr]
  congr 1
  funext a
  cases a <;> rfl

theorem sOp (m : M C (Sum C A)) (n : C → M C A) (s : A → M C B) :
    sub s (sub (openC n) m) =
      sub (openC (fun i => sub s (n i))) (sub (up s) m) := by
  rw [ss,ss]
  congr 1
  funext a
  cases a with
  | inl => rfl
  | inr a => exact (sr (s a) Sum.inr (openC (fun i => sub s (n i))) |>.trans (idsub _)).symm

inductive P (C : Type) : {A : Type} → M C A → M C A → Prop where
  | vr {A : Type} (x : A) : P C (M.vr x) (M.vr x)
  | ap {A : Type} {m l : M C A} {n r : C → M C A} :
      P C m l → (∀ i, P C (n i) (r i)) → P C (M.ap m n) (M.ap l r)
  | fn {A : Type} {m n : M C (Sum C A)} : P C m n → P C (M.fn m) (M.fn n)
  | root {A : Type} {m l : M C (Sum C A)} {n r : C → M C A} :
      P C m l → (∀ i, P C (n i) (r i)) →
      P C (M.ap (M.fn m) n) (sub (openC r) l)

variable {m n : M C A}

theorem pRen (h : P C m n) (r : A → B) : P C (ren r m) (ren r n) := by
  induction h generalizing B with
  | vr => exact .vr _
  | ap _ _ i j => exact .ap (i _) (fun a => j a _)
  | fn _ i => exact .fn (i _)
  | root _ _ i j => rw [rOp]; exact .root (i _) (fun a => j a _)

theorem pUp {s t : A → M C B} (h : ∀ a, P C (s a) (t a)) :
    ∀ x, P C (up s x) (up t x)
  | .inl _ => .vr _
  | .inr a => pRen (h a) Sum.inr

theorem pSub (h : P C m n) {s t : A → M C B} (e : ∀ a, P C (s a) (t a)) :
    P C (sub s m) (sub t n) := by
  induction h generalizing B with
  | vr => exact e _
  | ap _ _ i j => exact .ap (i e) (fun a => j a e)
  | fn _ i => exact .fn (i (pUp e))
  | root _ _ i j => rw [sOp]; exact .root (i (pUp e)) (fun a => j a e)

def dev {A : Type} : M C A → M C A
  | vr x => vr x
  | fn t => fn (dev t)
  | ap (fn t) u => sub (openC (fun i => dev (u i))) (dev t)
  | ap t u => ap (dev t) (fun i => dev (u i))

theorem full (t : M C A) : P C t (dev t) := by
  induction t with
  | vr => exact .vr _
  | fn _ i => exact .fn i
  | ap a b i j =>
    cases a with
    | vr => exact .ap i j
    | ap => exact .ap i j
    | fn => cases i with | fn h => exact .root h j

theorem triangle (h : P C m n) : P C n (dev m) := by
  induction h with
  | vr => exact .vr _
  | fn _ i => exact .fn i
  | @ap A a c b d e _ i j =>
    cases a with
    | vr => exact .ap i j
    | ap => exact .ap i j
    | fn =>
      cases e
      cases i with | fn u => exact .root u j
  | root _ _ i j =>
    apply pSub i
    intro a
    cases a with
    | inl c => exact j c
    | inr => exact .vr _

def paths {A : Type} : Nat → M C A → M C A → Prop
  | 0, m, n => m = n
  | k+1, m, n => ∃ t, P C m t ∧ paths k t n

def wave {A : Type} : Nat → M C A → M C A
  | 0, m => m
  | k+1, m => wave k (dev m)

theorem liftWave (k : Nat) (h : P C m n) : P C (wave k m) (wave k n) := by
  induction k generalizing m n with
  | zero => exact h
  | succ k i => exact i (triangle (triangle h))

theorem monoPath {k : Nat} (h : paths k m n) {t} (a : P C n t) : paths (k+1) m t := by
  induction k generalizing m with
  | zero =>
    change m = n at h
    exact ⟨_,h.symm ▸ a,rfl⟩
  | succ k i =>
    obtain ⟨u,b,r⟩ := h
    exact ⟨_,b,i r⟩

theorem finish (k : Nat) (h : paths k m n) : paths k n (wave k m) := by
  induction k generalizing m with
  | zero => exact Eq.symm h
  | succ k i =>
    obtain ⟨u,b,r⟩ := h
    exact monoPath (i r) (liftWave k (triangle b))

abbrev U := FrontierResearch.T

def under (r : A → B) : Sum C A → Option B
  | .inl _ => none
  | .inr x => some (r x)

inductive Reads (C : Type) : {A B : Type} → (A → B) → M C A → U B → Prop where
  | vr {A B : Type} {r : A → B} (x : A) : Reads C r (M.vr x) (.var (r x))
  | ap {A B : Type} {r : A → B} {t : M C A} {s : C → M C A} {l m : U B} :
      Reads C r t l → (∀ i, Reads C r (s i) m) → Reads C r (M.ap t s) (.app l m)
  | fn {A B : Type} {r : A → B} {t : M C (Sum C A)} {m : U (Option B)} :
      Reads C (under r) t m → Reads C r (M.fn t) (.lam m)

variable {F : Type} {r : A → B} {u : U B}

theorem shiftRead (h : Reads C r m u) (f : A → D) (g : B → F)
    (q : D → F) (e : ∀ a, q (f a) = g (r a)) :
    Reads C q (ren f m) (FrontierResearch.ren g u) := by
  induction h generalizing D F with
  | vr x =>
    simp only [ren,FrontierResearch.ren, ← e]
    exact .vr _
  | ap _ _ i j => exact .ap (i _ _ _ e) (fun a => j a _ _ _ e)
  | fn _ i =>
    apply Reads.fn
    apply i
    intro a
    cases a with
    | inl => rfl
    | inr z => exact congrArg some (e z)

theorem subRead (h : Reads C r m u) (s : A → M C D) (t : B → U F)
    (q : D → F) (e : ∀ a, Reads C q (s a) (t (r a))) :
    Reads C q (sub s m) (FrontierResearch.sub t u) := by
  induction h generalizing D F with
  | vr x => exact e x
  | ap _ _ i j => exact .ap (i _ _ _ e) (fun a => j a _ _ _ e)
  | fn _ i =>
    apply Reads.fn
    apply i
    intro a
    cases a with
    | inl => exact .vr _
    | inr z => exact shiftRead (e z) Sum.inr some (under q) (fun _ => rfl)


def std {B : Type} : U B → U B
  | .var x => .var x
  | .lam m => .lam (std m)
  | .app (.lam m) n => FrontierResearch.sub (FrontierResearch.plug (std n)) (std m)
  | .app m n => .app (std m) (std n)

theorem stdStep (u : U B) : FrontierResearch.Par u (std u) := by
  induction u with
  | var => exact .var _
  | lam _ i => exact .lam i
  | app a b i j =>
    cases a with
    | var => exact .app i j
    | app => exact .app i j
    | lam => cases i with | lam h => exact .root h j

theorem sync (h : Reads C r m u) : Reads C r (dev m) (std u) := by
  induction h with
  | vr => exact .vr _
  | fn _ i => exact .fn i
  | @ap A B r t s l w f g i j =>
    cases f with
    | vr => exact .ap i j
    | ap => exact .ap i j
    | fn =>
      cases i with
      | fn i =>
        simp only [dev,std]
        apply subRead i
        intro a
        cases a with
        | inl c => exact j c
        | inr z => exact .vr _

def times {B : Type} : Nat → U B → U B
  | 0, u => u
  | k+1, u => times k (std u)

theorem syncWave (k : Nat) (h : Reads C r m u) :
    Reads C r (wave k m) (times k u) := by
  induction k generalizing m u with
  | zero => exact h
  | succ k i => exact i (sync h)

theorem recover {k : Nat} (h : Reads C r m u) (p : paths k m n) :
    ∃ t, paths k n t ∧ Reads C r t (times k u) :=
  ⟨_,finish k p,syncWave k h⟩

#print axioms full
#print axioms triangle
#print axioms stdStep
#print axioms recover

open FrontierResearch (Beta)

theorem bRen {u v : U A} (h : Beta u v) (f : A → B) :
    Beta (FrontierResearch.ren f u) (FrontierResearch.ren f v) := by
  induction h generalizing B with
  | refl => exact .refl
  | symm _ i => exact .symm (i _)
  | trans _ _ i j => exact .trans (i _) (j _)
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ i => exact .lam (i _)
  | root => rw [FrontierResearch.contractRen]; exact .root

theorem bSub {u v : U A} (h : Beta u v) (s : A → U B) :
    Beta (FrontierResearch.sub s u) (FrontierResearch.sub s v) := by
  induction h generalizing B with
  | refl => exact .refl
  | symm _ i => exact .symm (i _)
  | trans _ _ i j => exact .trans (i _) (j _)
  | app _ _ i j => exact .app (i _) (j _)
  | lam _ i => exact .lam (i _)
  | root => rw [FrontierResearch.contractSub]; exact .root

inductive Good (C : Type) : {A B : Type} → (A → B) → M C A → U B → Prop where
  | vr {A B : Type} {r : A → B} (x : A) {v : U B} :
      Beta (.var (r x)) v → Good C r (M.vr x) v
  | ap {A B : Type} {r : A → B} {t : M C A} {s : C → M C A} {l m v : U B} :
      Good C r t l → (∀ i, Good C r (s i) m) → Beta (.app l m) v → Good C r (M.ap t s) v
  | fn {A B : Type} {r : A → B} {t : M C (Sum C A)} {m : U (Option B)} {v : U B} :
      Good C (under r) t m → Beta (.lam m) v → Good C r (M.fn t) v

theorem same {v : U B} (h : Good C r m u) (e : Beta u v) : Good C r m v := by
  cases h with
  | vr _ f => exact .vr _ (.trans f e)
  | ap l b f => exact .ap l b (.trans f e)
  | fn l f => exact .fn l (.trans f e)

theorem valid (h : Reads C r m u) : Good C r m u := by
  induction h with
  | vr => exact .vr _ .refl
  | fn _ i => exact .fn i .refl
  | ap _ _ i j => exact .ap i j .refl

theorem goodAt (c : C) {v : U B} (h : Reads C r m u) (e : Good C r m v) :
    Beta u v := by
  induction h with
  | vr =>
    cases e with
    | vr _ q => exact q
  | fn _ i =>
    cases e with
    | fn t q => exact .trans (.lam (i t)) q
  | ap _ _ i j =>
    cases e with
    | ap t l q => exact .trans (.app (i t) (j c (l c))) q

theorem renGood (h : Good C r m u) (f : A → D) (g : B → F)
    (q : D → F) (e : ∀ a, q (f a) = g (r a)) :
    Good C q (ren f m) (FrontierResearch.ren g u) := by
  induction h generalizing D F with
  | vr x b =>
    apply Good.vr
    rw [e]
    exact bRen b g
  | ap _ _ b i j => exact .ap (i _ _ _ e) (fun a => j a _ _ _ e) (bRen b g)
  | fn _ b i =>
    apply Good.fn _ (bRen b g)
    apply i
    intro a
    cases a with
    | inl => rfl
    | inr z => exact congrArg some (e z)

theorem subGood (h : Good C r m u) (s : A → M C D) (t : B → U F)
    (q : D → F) (e : ∀ a, Good C q (s a) (t (r a))) :
    Good C q (sub s m) (FrontierResearch.sub t u) := by
  induction h generalizing D F with
  | vr x b => exact same (e x) (bSub b t)
  | ap _ _ b i j => exact .ap (i _ _ _ e) (fun a => j a _ _ _ e) (bSub b t)
  | fn _ b i =>
    apply Good.fn _ (bSub b t)
    apply i
    intro a
    cases a with
    | inl => exact .vr _ .refl
    | inr z => exact renGood (e z) Sum.inr some (under q) (fun _ => rfl)

theorem variant (p : P C m n) (h : Good C r m u) : Good C r n u := by
  induction p generalizing B with
  | vr => exact h
  | fn _ i =>
    cases h with
    | fn t q => exact .fn (i t) q
  | ap _ _ i j =>
    cases h with
    | ap t l q => exact .ap (i t) (fun c => j c (l c)) q
  | root _ _ i j =>
    cases h with
    | @ap _ _ _ _ _ _ b _ t l q =>
      cases t with
      | fn d e =>
        refine same (subGood (i d) _ (FrontierResearch.plug b) _ ?_)
          (.trans (.symm .root) (.trans (.app e .refl) q))
        intro a
        cases a with
        | inl c => exact j c (l c)
        | inr => exact .vr _ .refl

theorem conserve (c : C) {k : Nat} {v : U B} (h : Reads C r m u)
    (p : paths k m n) (l : Reads C r n v) : Beta u v := by
  have z := valid h
  apply Beta.symm
  apply goodAt c l
  clear h l
  induction k generalizing m with
  | zero =>
    change m = n at p
    exact p ▸ z
  | succ k i =>
    obtain ⟨t,q,e⟩ := p
    exact i e (variant q z)

#print axioms conserve
end Families25
```
