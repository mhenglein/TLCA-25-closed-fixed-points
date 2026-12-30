# Recorded observations

Historical outputs for coordinator/pair-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean.log

````text
'HaltBridge.bridge' depends on axioms: [propext, Quot.sound]
'ClosedHalt.rightRigid' depends on axioms: [propext, Quot.sound]
'ClosedHalt.pair' depends on axioms: [propext, Quot.sound]
'ClosedHalt.classify' depends on axioms: [propext, Quot.sound]
"4.33.1"
structure ClosedHalt.Shape (j : FrontierResearch.T (Option Empty)) : Prop
number of parameters: 1
fields:
  ClosedHalt.Shape.head : FrontierResearch.BohmView.Head none j
  ClosedHalt.Shape.normal : FrontierResearch.Rigid (ClosedHalt.shell j)
  ClosedHalt.Shape.block : ClosedHalt.Zero (FrontierResearch.sub (FrontierResearch.plug (ClosedHalt.shell j)) j)
constructor:
  ClosedHalt.Shape.mk {j : FrontierResearch.T (Option Empty)} (head : FrontierResearch.BohmView.Head none j)
    (normal : FrontierResearch.Rigid (ClosedHalt.shell j))
    (block : ClosedHalt.Zero (FrontierResearch.sub (FrontierResearch.plug (ClosedHalt.shell j)) j)) : ClosedHalt.Shape j
def ClosedHalt.run : {A : Type} →
  FrontierResearch.T (Option A) → FrontierResearch.T (Option A) → FrontierResearch.T (Option A) :=
fun {A} d i => ClosedHalt.arm ClosedHalt.choose (FrontierResearch.T.var none) d i
def ClosedHalt.shell : {A : Type} → FrontierResearch.T (Option A) → FrontierResearch.T A :=
fun {A} b => (b.app (FrontierResearch.spine none 1)).lam
@ClosedHalt.rightRigid : ∀ {A : Type} {m : FrontierResearch.T A} {a : A → FrontierResearch.Closed}
  {j : FrontierResearch.T (Option Empty)},
  ClosedHalt.Shape j →
    FrontierResearch.Red (FrontierResearch.sub a m) (ClosedHalt.shell j) →
      ClosedHalt.Settles (m.app m) → FrontierResearch.Red m (ClosedHalt.embed (ClosedHalt.shell j))
@ClosedHalt.pair : ∀ {A : Type} {m p t : FrontierResearch.T A} {a : A → FrontierResearch.Closed}
  {j : FrontierResearch.T (Option Empty)},
  ClosedHalt.Shape j →
    FrontierResearch.Red (FrontierResearch.sub a m) ((ClosedHalt.shell j).app (ClosedHalt.shell j)) →
      ClosedHalt.Zero p →
        HaltBridge.Quiet p →
          ClosedHalt.Settles t →
            FrontierResearch.Beta m (p.app t) →
              ∃ b,
                FrontierResearch.Red m ((ClosedHalt.shell b).app (ClosedHalt.embed (ClosedHalt.shell j))) ∧
                  FrontierResearch.BohmView.Head none b ∧
                    FrontierResearch.Red (FrontierResearch.sub (FrontierResearch.up a) b) j
@ClosedHalt.selector : ∀ {A E F : Type} {f : E → FrontierResearch.T F} {s : E → FrontierResearch.T A}
  {w : FrontierResearch.T E},
  ClosedHalt.Apart f s →
    ∀ (x y z : FrontierResearch.T A),
      HaltBridge.Quiet ((((FrontierResearch.sub s w).app x).app y).app z) →
        FrontierResearch.Red (FrontierResearch.sub f w) ClosedHalt.choose → FrontierResearch.Red w ClosedHalt.choose
@ClosedHalt.classify : ∀ {A : Type} {m p t : FrontierResearch.T A} {a : A → FrontierResearch.Closed}
  {D I : FrontierResearch.T (Option Empty)},
  ClosedHalt.Shape (ClosedHalt.run D I) →
    FrontierResearch.Red (FrontierResearch.sub a m)
        ((ClosedHalt.shell (ClosedHalt.run D I)).app (ClosedHalt.shell (ClosedHalt.run D I))) →
      ClosedHalt.Zero p →
        HaltBridge.Quiet p →
          ClosedHalt.Settles t →
            FrontierResearch.Beta m (p.app t) →
              ∃ k d i,
                FrontierResearch.Red m
                    ((ClosedHalt.shell (ClosedHalt.arm ClosedHalt.choose k d i)).app (ClosedHalt.body D I)) ∧
                  FrontierResearch.Red (FrontierResearch.sub (FrontierResearch.up a) k) (FrontierResearch.T.var none) ∧
                    FrontierResearch.Red (FrontierResearch.sub (FrontierResearch.up a) d) D ∧
                      FrontierResearch.Red (FrontierResearch.sub (FrontierResearch.up a) i) I ∧
                        (k = FrontierResearch.T.var none ∨ ∃ x, FrontierResearch.BohmView.Head (some x) k)
'ClosedHalt.selector' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## meanings.log

````text
inductive FrontierResearch.T : Type → Type 1
number of parameters: 0
constructors:
FrontierResearch.T.var : {A : Type} → A → T A
FrontierResearch.T.app : {A : Type} → T A → T A → T A
FrontierResearch.T.lam : {A : Type} → T (Option A) → T A
@[reducible] def FrontierResearch.Closed : Type 1 :=
T Empty
inductive FrontierResearch.Beta : {A : Type} → T A → T A → Prop
number of parameters: 0
constructors:
FrontierResearch.Beta.refl : ∀ {A : Type} {m : T A}, Beta m m
FrontierResearch.Beta.symm : ∀ {A : Type} {m n : T A}, Beta m n → Beta n m
FrontierResearch.Beta.trans : ∀ {A : Type} {m n p : T A}, Beta m n → Beta n p → Beta m p
FrontierResearch.Beta.app : ∀ {A : Type} {m n p q : T A}, Beta m p → Beta n q → Beta (m.app n) (p.app q)
FrontierResearch.Beta.lam : ∀ {A : Type} {m n : T (Option A)}, Beta m n → Beta m.lam n.lam
FrontierResearch.Beta.root : ∀ {A : Type} {m : T (Option A)} {n : T A}, Beta (m.lam.app n) (sub (plug n) m)
inductive FrontierResearch.Red : {A : Type} → T A → T A → Prop
number of parameters: 1
constructors:
FrontierResearch.Red.refl : ∀ {A : Type} {m : T A}, Red m m
FrontierResearch.Red.step : ∀ {A : Type} {m n p : T A}, Par m n → Red n p → Red m p
inductive FrontierResearch.Par : {A : Type} → T A → T A → Prop
number of parameters: 0
constructors:
FrontierResearch.Par.var : ∀ {A : Type} (x : A), Par (T.var x) (T.var x)
FrontierResearch.Par.app : ∀ {A : Type} {m n p q : T A}, Par m p → Par n q → Par (m.app n) (p.app q)
FrontierResearch.Par.lam : ∀ {A : Type} {m n : T (Option A)}, Par m n → Par m.lam n.lam
FrontierResearch.Par.root : ∀ {A : Type} {m p : T (Option A)} {n q : T A},
  Par m p → Par n q → Par (m.lam.app n) (sub (plug q) p)
def FrontierResearch.Rigid : {A : Type} → T A → Prop :=
fun {A} m => ∀ {n : T A}, Par m n → n = m
inductive FrontierResearch.BohmView.Head : {A : Type} → A → T A → Prop
number of parameters: 2
constructors:
FrontierResearch.BohmView.Head.var : ∀ {A : Type} {x : A}, BohmView.Head x (T.var x)
FrontierResearch.BohmView.Head.app : ∀ {A : Type} {x : A} {t u : T A}, BohmView.Head x t → BohmView.Head x (t.app u)
def FrontierResearch.spine : {A : Type} → A → Nat → T A :=
fun {A} x x_1 => Nat.brecOn x_1 (spine._f x)
@WeakHead.factor : ∀ {A : Type} {m n : T A}, Red m n → ∃ t, WeakHead.Path m t ∧ WeakHead.Below t n
@Expose.pull : ∀ {A B : Type} {m : T A} {s : A → T B} {u : T B},
  WeakHead.Head (sub s m) u → (∃ x k, Spine.Stack (T.var x) k m) ∨ ∃ p, WeakHead.Head m p ∧ sub s p = u
````
