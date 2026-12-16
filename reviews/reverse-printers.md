# Review of reading the charged list

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781983366) · [Argument](../notes/reverse-printers.md) · Base 76ce7c328df49a801301d39747f4d1bd414c6672 on codex/tlca-25-20261214.

**Status.** Reverse projection on the literal C021 data checked in Lean. The constructions and the argument with changed observers are informal. They rule out exhaustiveness of the given menus. They leave finite count above one open. No new formal library files, full build or publication work.

## Independent checks and corrections

* The first falsification used a literal fast tagged call against delayed probes. Independent review caught that a comparison can still have a pending final argument on both sides when the tags agree. In §5 we pay the two right steps explicitly. The minimum on the left must save at least three guards. Neither inequality follows just from being a fixed term.
* A review of the larger menu checked the construction of the literal programs, substitution at a free index, the 1+8 comparison and the unexpanded versus expanded stops in §3. The menu test was made explicit for **all possible** first changing parallel rounds. Requiring just one chosen head contraction would lose simultaneous work. We require a c.e. menu. A greatest set closed under the test need not be available as an enumeration. A cycle of instructions with arbitrary keys need not be an F-cycle.
* An independent extension used the change R on recursive operands. Permitting that too was tested first by putting the dummy under an additional binder as in §4. The local calculation works but that observer also preserves open pairs. We replaced this special case by the more general argument of §4.
* A separate review tested the return-to-a-variable lemma against capture, nested applications and simultaneous steps. It is essential to replay the exterior reductions **before** interpreting the observation variable by the projection. A marker cannot cover an entire pair in the last stop of (5) since its replacement would still be applied to the projection. The first-field test can only work with a marker around the entire installed expansion.
* A further independent review of §4 as a whole checked the changed stage and tail argument, all five stops including pending continuations, the charging convention and simultaneous compilation. One should not transfer the conclusion to the same terms at a different printer. In particular (4) is strictly stronger than testing just at pairs with first field a binder.
* In §5 the valid print is compiled with Y literally. An arbitrary alias of Y at a raw key could consume extra budget. The invalid print with Ω is harmless there. The schedules in §§2–4 use the same Y on **all** prints. The tests with R and γ use the uncontracted program on variable inputs, so these schedules are kept separate.

## Finite traces

Run `python3.12 -B experiments/reverse-printers/trace.py | diff - results/reverse-printers/check.json` at the root. [Source](../experiments/reverse-printers/trace.py) and [result](../results/reverse-printers/check.json), Python 3.12.4 with the same output on 3.13.13. No random inputs. Checks use de Bruijn syntax and independent fresh-name substitution at every contraction. In the first run the pattern test on a redex body attempted a length check on an index. A tuple guard repaired that implementation error.

Four tags I, Ω, Ω K₀ and I (Ω I), with K₀ the first selector, test R, the intervening binder variant and the final observer γ. Each observer calculation goes through five printed applications and one old pair at the actual stage template, in eight rounds. The samples use inert nonnormal subprograms and a dummy closed G, installed as an abstraction where the γ test needs it. Four addresses check the forced guard prefix even with work inside the index. There are 575 checked contractions in total. These are local tests, with no claim about global separation or search for fixed terms.

SHA-256

```
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
dce6e06c56ad324751dbd17351feff55665e36b0d772e79fbc69a212a2ec025b  experiments/reverse-printers/trace.py
cc19240500900353aec50e48e35183759f6fd7ddf37cedba29b6324cc19ca24c  results/reverse-printers/check.json
```

## Lean check

Question for §1. Can one follow the **unpriced** old occurrence through a join while keeping both the original budget on the other arm and a strict bound on the size of the common reduct? Yes, for the literal classifier. This is a focused modification of [Project](../formal/FrontierResearch/Directed/Project.lean) with its original sources on one arm. In the declaration below X is selected and Y supplies M or a print. The extra head prefix on a stage in Paid handles the terminal case. The conclusion uses ordinary parallel rounds on M. First checked without size, then with strict size. Both stdin runs passed from the formal directory via `lake env lean --stdin`, pinned Lean 4.33.1 with LEAN_NUM_THREADS=1. The axiom report was propext and Quot.sound.

```lean
import FrontierResearch.Directed.Project
namespace FrontierResearch.Directed.Reverse
open Budget Project T Stages Recurrence
open Payload (Has onLeft)
open WeakHead (Path)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {k i : Nat} {X Y M N : Closed} {R S U V Z : Body}

def Paid (i : Nat) (u v : Body) := ∃ w, Path u w ∧ Inner i w v
def Hit (c : Data) (i : Nat) (X Y : Closed) (bound : Nat) :=
  ∃ M, Source c Y M ∧ ∃ t, Rounds i M t ∧ Red X t ∧ nodes t < bound

theorem grow {a b : Nat} (h : Hit c i X Y a) (lt : a < b) : Hit c i X Y b := by
  obtain ⟨m,s,t,p,q,w⟩ := h
  exact ⟨m,s,t,p,q,Nat.lt_trans w lt⟩

theorem stopRead (h : Paid i (stage c k M R) Z) :
    ∃ N S v t, Travel c k M R N S ∧ Z = v ·ₗ t ∧ Seen c k i N v ∧ Rounds i S t := by
  obtain ⟨_,p,r⟩ := h
  obtain ⟨_,e⟩ := Stages.count p
  obtain ⟨_,_,u,s⟩ := stopped e
  rcases s with ⟨_,rfl⟩ | rfl
  · obtain ⟨_,_,rfl,l,t⟩ := innerApp r
    obtain ⟨_,_,rfl,_,z⟩ := innerApp l
    exact ⟨_,_,_,_,u,rfl,.visible z,t⟩
  · obtain ⟨_,_,rfl,l,t⟩ := innerApp r
    obtain ⟨_,rfl,z⟩ := innerLam l
    refine ⟨_,_,_,_,u,rfl,.pending ?_,t⟩
    rw [←openRow]
    exact map (ren closeName) (fun d => d.rename closeName) z

theorem forget (r : Inner i V U) : Red V U := by
  induction r with
  | done => exact .refl
  | more h _ ih => exact .step h.par ih

theorem headSplit (l : Path (V ·ₗ R) Z) (n : ∀ {b}, Red V (lam b) → False) :
    ∃ u, Z = u ·ₗ R ∧ Path V u := by
  generalize eq : V ·ₗ R = z at l
  induction l generalizing V with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step h _ ih =>
    cases eq
    cases h with
    | root => exact (n .refl).elim
    | left h =>
      obtain ⟨_,v,p⟩ := ih (fun r => n (.step h.par r)) rfl
      exact ⟨_,v,.step h p⟩

theorem terminal (h : Rounds i (gAt c k) Z)
    (l : Red (item c (k+1) M ·ₗ R) Z) :
    Paid i (item c (k+1) (twice c k) ·ₗ gAt c k) Z := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,j⟩ := Stages.count p
  rcases cut (reachG c) j with ⟨u,rfl,_,d⟩ | ⟨_,_,t⟩
  · obtain ⟨_,_,rfl,s,_⟩ := innerApp r
    obtain ⟨_,_,e,w,_⟩ := nonempty l
    obtain ⟨rfl,rfl⟩ := app.inj e
    obtain ⟨_,x,y⟩ := (forget s).confluent d.red
    obtain ⟨_,rfl,_⟩ := Shorten.binder y
    exact (noLam (w.trans x)).elim
  · have eq := (WeakHead.Head.root (x := w (index c k))).det (finalG c k)
    rw [eq] at t
    have tr : ∀ {a b : Body} {j}, Trace j a b → Path a b := by
      intro a b j g
      induction g with
      | refl => exact .refl
      | step y _ ih => exact .step y ih
    exact ⟨_,tr t,r⟩

def AtStage (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → Source c Y N → Stored c Y k S →
    Red (stage c k M R) Z → Paid i (stage c k N S) Z → Hit c i X Y (nodes Z)

def AtTail (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ {k R S}, Has c X k R → Stored c Y k S → Red R Z → Rounds i S Z → Hit c i X Y (nodes Z)

def Before (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ z, nodes z < nodes Z → AtStage c i X Y z ∧ AtTail c i X Y z

theorem current (ih : Before c i X Y (V ·ₗ U)) (s : Source c Y N)
    (l : View c k X V) (r : Seen c k i N V) : Hit c i X Y (nodes (V ·ₗ U)) := by
  generalize eq : V = v at l
  cases r with
  | @visible f t p =>
    cases l with
    | @visible g m q =>
      cases (app.inj eq).2
      have inert : ∀ {b}, Red a (lam b) → False := by
        intro b e
        have d : Rigid a := by intro _ j; cases j; rfl
        cases d.eq e
      obtain ⟨_,_,w1,_,d⟩ := inertApp p inert
      cases (app.inj w1).2
      have z := map (sub (plug ident)) (fun h => h.subst (fun _ => .refl _)) d
      rw [w,w,cancel,cancel] at z
      refine ⟨N,s,m,z,q,?_⟩
      simp only [nodes,w,nodesRen]
      omega
    | pending => cases eq
  | @pending b p =>
    cases l with
    | visible => cases eq
    | pending q =>
      cases lam.inj eq
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      exact grow ((ih _ lt).1 (.inr .first) (.inr ⟨_,.inl rfl⟩) (.cons s .name) q (factor p)) lt

theorem stageStep (ih : Before c i X Y Z) : AtStage c i X Y Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,l,rfl,b,d⟩ := stopRead s
  obtain ⟨_,_,_,_,f,e,a1,a2⟩ := stageCases r
  obtain ⟨rfl,rfl⟩ := app.inj e
  obtain ⟨src,tail⟩ := moved l g t
  rcases onLeft f h with rfl | z
  · exact current ih src a1 b
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 z tail a2 d) lt



theorem exposePaid (l : Red (item c (k+1) M ·ₗ R) Z) (d : Stored c Y k S)
    (r : Rounds i S Z) :
    ∃ N U, Source c Y N ∧ Stored c Y k U ∧ Paid i (item c (k+1) N ·ₗ U) Z := by
  cases d with
  | name =>
    obtain ⟨_,_,rfl,_,_⟩ := nonempty l
    have z : Rigid a := by intro _ g; cases g; rfl
    cases z.eq (erase r)
  | cons n t => exact ⟨_,_,n,t,factor r⟩
  | nil => exact ⟨_,_,.inr ⟨k,.inr rfl⟩,.nil,terminal r l⟩

theorem itemStep (ih : Before c i X Y Z) (h : M = X ∨ Has c X k R)
    (d : Stored c Y k S) (l : Red (item c (k+1) M ·ₗ R) Z)
    (r : Rounds i S Z) : Hit c i X Y (nodes Z) := by
  obtain ⟨_,_,g,t,_,p,q⟩ := exposePaid l d r
  obtain ⟨_,rfl,f⟩ := headSplit p (fun h => noLam h)
  obtain ⟨v,b,rfl,s,u⟩ := innerApp q
  obtain ⟨_,_,e,f1,w1⟩ := nonempty l
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases h with rfl | h
  · have lt : nodes v < nodes (v ·ₗ b) := by rw [nodes]; omega
    exact grow ((ih _ lt).1 (.inl rfl) g .nil f1 ⟨_,f,s⟩) lt
  · have lt : nodes b < nodes (v ·ₗ b) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 h t w1 u) lt

theorem tailStep (ih : Before c i X Y Z) : AtTail c i X Y Z := by
  intro k R S h d l r
  cases h with
  | first => exact itemStep ih (.inl rfl) d l r
  | later z => exact itemStep ih (.inr z) d l r

theorem descend (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :
    AtStage c i X Y Z ∧ AtTail c i X Y Z := by
  have ih : Before c i X Y Z := by
    intro z lt
    exact descend c i X Y z
  exact ⟨stageStep ih,tailStep ih⟩
termination_by nodes Z

theorem reverseProject {t : Closed} (l : Rounds i (Shorten.out (body c) Y) t)
    (r : Red (Shorten.out (body c) X) t) : Hit c i X Y (nodes t) := by
  rw [outBody] at l r
  obtain ⟨u,rfl,p⟩ := binder l
  obtain ⟨_,e,q⟩ := Shorten.binder r
  cases lam.inj e
  apply grow ((descend c i X Y u).1 (.inl rfl) (.inl rfl) .nil q (factor p))
  rw [nodes]; omega
#print axioms reverseProject
end FrontierResearch.Directed.Reverse
```
