# Reading and testing the stream obstruction

19 December 2026 · [Argument](../notes/solution-streams.md) · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7862042686) · Base `58b5cacbc1f653d617636fefb29ad6d59248aabf`

## Ordinary checks

* The finite prefix operation actually lands in S(H) by the split equation. The omitted sequence is relative to a classifier on **all** of S(F) and to an enumerable collection of presentations. A test recognizing letters only on a restricted family is inadequate. For instance [the result at Ω](../notes/open-speed.md) does not cover all the letters of the H-fixed promise. The unrestricted hypothesis for the [interval test](../notes/gate-intervals.md) is not assumed here.
* Independent checking of §3 identified the bound for §2 by projecting the same number of parallel rounds after preparation. The proof below uses the stronger budgeted factorization with the number of rounds for the **whole endpoint**. The state variable d in the printer is supplied last, so normalizing a first field under this binder cannot bring forward another recursive supply. Distinguish Tᵐ(H y) reducing to the pending call from mere equality with it. On a stream, every prefix may be requested by reduction by confluence with the β presentation, since reductions of a Church pair only affect its two fields. All claims about arbitrary implementations use the law at Ω or explicitly assume the open binder property. The identity control fails that property.
* A separate adversarial reading confirmed the protected origin proof and the use of both open axes. It caught an overreach from (3) to equality of **whole** outputs in the normalizable case. We had inferred it from an equal projected tail and prefix observations. A hidden tail might mention an enclosing selector. For a test use B*ₛ = λi n.i (λu.I) (i s K′) in §3, with s fresh, and write Rₙ(s) for the resulting programs. The letters all reduce to I. Compare R₀(K′) to λs.s I R₁(s). All finite Böhm displays agree and the T projections agree. But in every reduct of R₁(s) the free s persists, since a cofinal pending call always contains it. Comparing the pair bodies at fresh s precludes conversion. The repaired corollary normalizes the exposed letters and keeps the original pair binders **before** cutting the absent seeds. This controls the whole output, and (3) itself needs no change.
* In the shortcut the two C012 pairs are disjoint **as indices**. Each comparison is made by confluence to the same reduct of the printer. The terminal spine contains just one redex when the arity is positive, at D applied to its first argument. After projection no discarded field can obstruct the seed cut. In the stronger corollary each kept prefix field is normalized instead. The cut needs these particular seed-free paths. No uniform statement about every future descendant of the final endpoint is used.
* Independent checking of §5 confirmed the five-event labels, strengthened the q-pass bound, and distinguished the charges on the two paths. The cost direction is d(Hᵠ X,X). Costs for different letters can diverge without contradicting a single finite join. For any prescribed number of initial letters reaching a binder at F = I one can prepend that many copies of I. The estimates cannot imply a uniform finite bound on their number across streams.

## Focused stdin test

**Question.** Can reduction after preparing an arbitrarily long input prefix lose the exact output spine? The following tests use the existing parallel, budget, weak head and Ω substitution lemmas. In `Near p` keep possible disagreements in the right operand of an application, protected by p whole literal pairs. One round preserves the relation at p−1. A short enough result cannot contain a remaining disagreement. In `cylinder` the open path and the exact head stop allow preparation under that stop while retaining the same budget for the normal components. In `constant` the law is required only on closed inputs. The stream premise is availability by reduction of prefixes of arbitrary lengths with possibly different terms for the letters. The premise on the output is just **one** directed exposure of a spine at a projected tail. This suffices for constancy on all closed inputs. Rigid means unchanged by every parallel reduction, which includes every normal term.

Lean 4.33.1 with existing compiled imports, on stdin from `formal/`. No full build or fresh kernel replay of the imports. The translation from the literal printer to these hypotheses, the several-input lemma, the C012 application, the diagonal and the clock estimates are ordinary arguments.

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/solution-streams.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
'FrontierResearch.SolutionStreams.cylinder' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.SolutionStreams.constant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
import FrontierResearch.Recurrence
import FrontierResearch.Probes
import FrontierResearch.Directed.Budget
namespace FrontierResearch.SolutionStreams
open T Injective Recurrence Bohm Directed.Budget
local infixl:70 " •ₜ " => T.app
variable {A B : Type} {m n l r : T A} {p : Nat} {x y : Closed} {us : List Closed}

def row : List Closed → Closed → Closed
  | [], t => t
  | a::as, t => box a (row as t)

theorem size (as : List Closed) (t : Closed) : as.length ≤ nodes (row as t) := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    simp only [row,List.length_cons,box,nodes,nodesRen]
    omega

theorem rowStep (h : Par (row us x) y) : ∃ vs z, us.length = vs.length ∧
    y = row vs z ∧ ∀ w, Par (row us w) (row vs w) := by
  induction us generalizing y with
  | nil => exact ⟨[],y,rfl,rfl,fun _ => .refl _⟩
  | cons a as ih =>
    cases h with | lam e =>
      cases e with | app ab c =>
        cases ab with | app f b =>
          cases f
          obtain ⟨b',v,rfl⟩ := unrenameStep a b
          obtain ⟨t,q,rfl⟩ := unrenameStep (row as x) c
          obtain ⟨bs,z,s,rfl,g⟩ := ih q
          exact ⟨b'::bs,z,congrArg Nat.succ s,rfl,
            fun w => .lam (.app (.app (.var _) (v.rename some)) ((g w).rename some))⟩

inductive Near (p : Nat) : {A : Type} → T A → T A → Prop where
  | v {A : Type} (a : A) : Near p (var a) (var a)
  | ap {A : Type} {a b c d : T A} : Near p a c → Near p b d → Near p (app a b) (app c d)
  | abs {A : Type} {a b : T (Option A)} : Near p a b → Near p (lam a) (lam b)
  | cut {A : Type} {a b : T A} {xs : List Closed} {u v : Closed} :
      Near p a b → p ≤ xs.length →
      Near p (app a (closedIn (row xs u))) (app b (closedIn (row xs v)))

theorem same (m : T A) : Near p m m := by
  induction m with
  | var => exact .v _
  | app _ _ i j => exact .ap i j
  | lam _ i => exact .abs i

theorem short (h : Near p m n) (b : nodes m < p) : m = n := by
  induction h with
  | v => rfl
  | ap _ _ i j => rw [nodes] at b; rw [i (by omega),j (by omega)]
  | abs _ i => rw [nodes] at b; rw [i (by omega)]
  | @cut A a _ xs u _ _ g _ =>
    rw [nodes,closedIn,nodesRen] at b
    have := size xs u
    omega

theorem rename (h : Near p m n) (f : A → B) : Near p (ren f m) (ren f n) := by
  induction h generalizing B with
  | v => exact .v _
  | ap _ _ i j => exact .ap (i f) (j f)
  | abs _ i => exact .abs (i _)
  | cut _ g i =>
    simp only [ren,BohmSeed.renAsSub,closedSub]
    rw [← BohmSeed.renAsSub,← BohmSeed.renAsSub]
    exact .cut (i f) g

theorem subst (h : Near p m n) {s t : A → T B} (a : ∀ u, Near p (s u) (t u)) :
    Near p (sub s m) (sub t n) := by
  induction h generalizing B with
  | v => exact a _
  | ap _ _ i j => exact .ap (i a) (j a)
  | abs _ i =>
    apply Near.abs
    apply i
    intro u
    cases u with
    | none => exact .v _
    | some x => exact rename (a x) some
  | cut _ g i =>
    rw [sub,sub,closedSub,closedSub]
    exact .cut (i a) g

theorem start (h : p + 1 ≤ us.length) (x y : Closed) : Near p (row us x) (row us y) := by
  cases us with
  | nil => cases h
  | cons a as =>
    have s (z : Closed) : ren some z = (closedIn z : T (Option Empty)) := by
      unfold closedIn
      congr 1
      funext x
      cases x
    rw [row,row,box,box,s (row as x),s (row as y)]
    exact .abs (.cut (same _) (Nat.le_of_succ_le_succ h))

theorem step (h : Near (p+1) m n) (d : Par m r) : ∃ l, Par n l ∧ Near p r l := by
  induction h with
  | v => cases d; exact ⟨_,.var _,.v _⟩
  | abs _ i =>
    cases d with | lam a =>
      obtain ⟨_,e,g⟩ := i a
      exact ⟨_,.lam e,.abs g⟩
  | ap a _ i j =>
    cases d with
    | app u v =>
      obtain ⟨_,e,g⟩ := i u
      obtain ⟨_,f,h⟩ := j v
      exact ⟨_,.app e f,.ap g h⟩
    | root u v =>
      cases a with | abs a =>
        obtain ⟨_,e,g⟩ := i (.lam u)
        obtain ⟨_,f,h⟩ := j v
        cases e with | lam e =>
          cases g with | abs g =>
            exact ⟨_,.root e f,subst g (fun t => by cases t; exact h; exact .v _)⟩
  | @cut A a b xs x y w k i =>
    have aux {z : T A} (e : Par (closedIn (row xs x)) z) :
        ∃ u, Par (closedIn (row xs y)) u ∧ Near p z u := by
      obtain ⟨_,f,rfl⟩ := unrenameStep _ e
      obtain ⟨vs,t,q,rfl,g⟩ := rowStep f
      exact ⟨_,(g y).rename _,rename (start (us := vs) (by omega) t y) _⟩
    cases d with
    | app u v =>
      obtain ⟨_,e,g⟩ := i u
      obtain ⟨_,f,h⟩ := aux v
      exact ⟨_,.app e f,.ap g h⟩
    | root u v =>
      cases w with | abs w =>
        obtain ⟨_,e,g⟩ := i (.lam u)
        obtain ⟨_,f,h⟩ := aux v
        cases e with | lam e =>
          cases g with | abs g =>
            exact ⟨_,.root e f,subst g (fun t => by cases t; exact h; exact .v _)⟩

theorem replay (d : Rounds p m l) (h : Near (p + (nodes l + 1)) m n) :
    Rounds p n l := by
  induction d generalizing n with
  | done =>
    rw [Nat.zero_add] at h
    rw [← short h (by omega)]
    exact .done
  | more d _ i =>
    rw [Nat.succ_add] at h
    obtain ⟨_,e,g⟩ := step h d
    exact .more e (i g)

theorem keep (W : T Unit) (u : Closed)
    (d : Rounds p (sub (fun _ => row us x) W) u)
    (k : p + nodes u + 2 ≤ us.length) (y : Closed) :
    Rounds p (sub (fun _ => row us y) W) u :=
  replay d (subst (same W) (fun _ => start (by omega) _ _))

open WeakHead
def runAt (W : T Unit) (x : Closed) := sub (fun _ => x) W

theorem stable {V : T Unit} (d : Rounds p (runAt V x) y) (g : Rigid y)
    (k : p + nodes y + 2 ≤ us.length) {t : Closed} (a : Red x (row us t)) (u : Closed) :
    Red (runAt V (row us u)) y := by
  have v : Red (runAt V x) (runAt V (row us t)) :=
    a.map (f := runAt V) (fun w => (Par.refl V).subst (fun _ => w))
  obtain ⟨_,r,s⟩ := rectangle d v
  rw [g.eq s] at r
  exact erase (keep V _ r k u)

inductive Active : T A → Prop where
  | abs {t} : Active (lam t)
  | ap {l r : T A} : Active l → Active (app l r)

inductive Stop : T A → Prop where
  | abs {t} : Rigid (lam t) → Stop (lam t)
  | ap {l r : T A} : Stop l → Rigid r → Stop (app l r)

theorem stableStop {V : T Unit} (h : Active V) (d : Inner p (runAt V x) y)
    (g : Stop y) (k : p + nodes y + 2 ≤ us.length) {t : Closed}
    (a : Red x (row us t)) (u : Closed) : Red (runAt V (row us u)) y := by
  induction h generalizing y with
  | @abs b =>
    obtain ⟨_,rfl,r⟩ := innerLam d
    cases g with | abs g =>
      exact stable (V := lam b) (Directed.Budget.map lam (fun e => .lam e) r) g k a u
  | @ap l r _ i =>
    obtain ⟨_,_,rfl,v,w⟩ := innerApp d
    cases g with | ap f g =>
      rw [nodes] at k
      exact .app (i v f (by omega)) (stable (V := r) w g (by omega) a u)

theorem activeHead (h : Head m n) : Active m := by
  induction h with
  | root => exact .ap .abs
  | left _ i => exact .ap i

theorem changeHead {m n : T Unit} (h : Head m n) (x : Closed) :
    Head (runAt m x) (runAt n x) := by
  induction h with
  | root => unfold runAt; rw [contractSub]; exact .root
  | left _ i => exact .left i

theorem changePath {m n : T Unit} (h : Path m n) (x : Closed) :
    Path (runAt m x) (runAt n x) := by
  induction h with
  | refl => exact .refl
  | step e _ i => exact .step (changeHead e x) i

theorem liftStop {V Z : T Unit} (h : Path V Z) (t : ∃ b, Z = lam b)
    (a : Path (runAt V x) y) : ∃ W, Path V W ∧ Active W ∧ y = runAt W x := by
  induction h generalizing y with
  | refl =>
    obtain ⟨_,rfl⟩ := t
    cases a with
    | refl => exact ⟨_,.refl,.abs,rfl⟩
    | step e => cases e
  | step e _ i =>
    cases a with
    | refl => exact ⟨_,.refl,activeHead e,rfl⟩
    | step f g =>
      rw [Head.det f (changeHead e x)] at g
      obtain ⟨_,l,r,w⟩ := i t g
      exact ⟨_,.step e l,r,w⟩

theorem cylinder (V : T Unit) {b : T (Option Unit)} (h : Red V (lam b))
    (d : Rounds p (runAt V x) y) (g : Stop y)
    (k : p + nodes y + 2 ≤ us.length) {t : Closed} (a : Red x (row us t)) (u : Closed) :
    Red (runAt V (row us u)) y := by
  obtain ⟨_,r,s⟩ := WeakHead.factor h
  cases s with | lam _ =>
    obtain ⟨_,v,w⟩ := Directed.Budget.factor d
    obtain ⟨W,j,q,rfl⟩ := liftStop r ⟨_,rfl⟩ v
    exact (changePath j _).red.trans (stableStop q w g k a u)

#print axioms cylinder

variable {H F : Closed}
def law (F H : Closed) := ∀ u, Beta (H •ₜ u) (box (F •ₜ fst u) (H •ₜ snd u))
def tl : Nat → T A → T A
  | 0,a => a
  | i+1,a => tl i (snd a)

theorem tlCongr (i : Nat) (g : Beta m n) : Beta (tl i m) (tl i n) := by
  induction i generalizing m n with
  | zero => exact g
  | succ i h => exact h (.app g .refl)

theorem tlAdd (i j : Nat) (a : T A) : tl (i+j) a = tl j (tl i a) := by
  induction i generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ i h => rw [Nat.succ_add,tl,h]; rfl

theorem commute (e : law F H) (i : Nat) (a : Closed) :
    Beta (tl i (H •ₜ a)) (H •ₜ tl i a) := by
  induction i generalizing a with
  | zero => exact .refl
  | succ i h =>
    have d : Beta (snd (H •ₜ a)) (H •ₜ snd a) :=
      (Beta.app (e a) .refl).trans (sndBox _ _)
    exact (tlCongr i d).trans (h _)

def obs (H : Closed) (i : Nat) := tl i (closedIn H •ₜ var ())

theorem fillObs (x : Closed) (i : Nat) : runAt (obs H i) x = tl i (H •ₜ x) := by
  have s (V : T Unit) : runAt (tl i V) x = tl i (runAt V x) := by
    induction i generalizing V with
    | zero => rfl
    | succ i h => rw [tl,h]; rfl
  rw [obs,s]
  simp only [runAt,sub,closedSub,closedSelf]

theorem binderObs (e : law F H) (i : Nat) : ∃ b, Red (obs H i) (lam b) := by
  have h := (commute e i Probes.loopZero).trans (e _)
  rw [← fillObs] at h
  obtain ⟨_,g,u⟩ := churchRosser.mp h
  obtain ⟨_,w,b⟩ := WeakHead.factor u
  cases w with
  | step v => cases v
  | refl =>
    cases b with | lam _ =>
      have inert : Probes.inert (fun _ : Unit => (Probes.loopZero : Closed)) :=
        fun _ => .inr rfl
      obtain ⟨_,d,q⟩ := Probes.pullRed (m := obs H i) inert g
      obtain ⟨_,rfl⟩ := Probes.inertOp inert q
      exact ⟨_,d⟩

theorem unpack (us : List Closed) (x : Closed) : Beta (tl us.length (row us x)) x := by
  induction us with
  | nil => exact .refl
  | cons a as i => exact (tlCongr _ (sndBox a (row as x))).trans i

def Stream (x : Closed) := ∀ n, ∃ us : List Closed, ∃ t, n ≤ us.length ∧ Red x (row us t)

theorem constant (e : law F H) (s : Stream x) (i : Nat)
    (d : Red (tl i (H •ₜ x)) y) (g : Stop y) (a b : Closed) : Beta (F •ₜ a) (F •ₜ b) := by
  rw [← fillObs] at d
  obtain ⟨_,h⟩ := binderObs e i
  obtain ⟨p,c⟩ := count d
  obtain ⟨vs,t,k,w⟩ := s (i + p + nodes y + 2)
  obtain ⟨j,q⟩ := Nat.exists_eq_add_of_le (show i ≤ vs.length by omega)
  have read (z : Closed) : Beta (fst (tl j y)) (F •ₜ z) := by
    let u := row vs (box z ident)
    have r := cylinder _ h c g (by omega) w (box z ident)
    rw [fillObs] at r
    have v : Beta (tl j y) (H •ₜ box z ident) := by
      apply Beta.trans (tlCongr j r.sound.symm)
      rw [← tlAdd,← q]
      exact (commute e _ u).trans (.app .refl (unpack vs _))
    exact ((Beta.app (v.trans (e _)) .refl).trans (fstBox _ _)).trans
      (.app .refl (fstBox _ _))
  exact (read a).symm.trans (read b)

#print axioms constant
end FrontierResearch.SolutionStreams
```
