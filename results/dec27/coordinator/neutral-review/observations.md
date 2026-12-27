# Recorded observations

Historical outputs for coordinator/neutral-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Generic.log

````text
'Access.generic' depends on axioms: [propext, Quot.sound]
'Access.Dark.dropFresh' depends on axioms: [propext, Quot.sound]
'Access.Still.dark' depends on axioms: [propext, Quot.sound]
'Access.demandAux' depends on axioms: [propext, Classical.choice, Quot.sound]
'Access.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Access.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Access.interrupted' depends on axioms: [propext, Classical.choice, Quot.sound]
"4.33.1"
structure Access.Dark {A : Type} (m : T A) : Prop
number of parameters: 2
fields:
  Access.Dark.run : ∀ {C : Type} (s : A → T C) {v w : T C} {j : Nat} {y : C},
      UniformViews.Spine.Stack (sub s m) j v → Red v w → BohmView.Head y w → False
constructor:
  Access.Dark.mk {A : Type} {m : T A}
    (run :
      ∀ {C : Type} (s : A → T C) {v w : T C} {j : Nat} {y : C},
        UniformViews.Spine.Stack (sub s m) j v → Red v w → BohmView.Head y w → False) :
    Dark m
def Access.Gives : Closed → Closed → Prop :=
fun X P => ∃ i t, UniformViews.Spine.Stack X i t ∧ Beta t P
inductive Access.NormalArgs : Closed → Body → Prop
number of parameters: 1
constructors:
Access.NormalArgs.start : ∀ {S : Closed} (x : Closed), NormalArgs S (ren some x)
Access.NormalArgs.more : ∀ {S : Closed} {r t : Body} {p : Closed},
  NormalArgs S r → Beta (sub (plug S) t) p → Factor.normal p = true → NormalArgs S (T.app r t)
@genericOpen : ∀ {B : Closed} {b : Body} {S : Closed},
  Dark S → Beta (sub (plug S) b) B → Factor.normal B = true → Red b (ren some B)
@demandAux : ∀ {A C : Type} {m : T A} {i : Nat} {X P : Closed} {s : A → Closed} {z : A → T C},
  ¬UniformViews.Spine.Shows P →
    (∀ (x : A), ¬Gives (s x) P ∨ ∃ w, z x = T.var w) →
      Dark (sub z m) → UniformViews.Spine.Stack (sub s m) i X → Beta X P → Dark m
@both : ∀ {X Y P S : Closed},
  ¬UniformViews.Spine.Shows P →
    Dark ((T.app S X).app Y) → Gives ((T.app S X).app Y) P → ¬Gives X P → ¬Gives Y P → Dark S
@halves : ∀ {B : Closed} {L N v : Body} {S : Closed},
  Factor.normal B = true →
    ¬UniformViews.Spine.Shows (T.app B B) →
      Beta (sub (plug S) L) B → Beta (sub (plug S) N) B → Red (T.app L N) v → BohmView.Head none v → ¬Dark S
@terminal : ∀ {B : Closed} {L N v : Body} {S : Closed},
  Factor.normal B = true →
    ¬UniformViews.Spine.Shows (T.app B B) →
      Beta (sub (plug S) L) B →
        Beta (sub (plug S) N) B →
          Red (T.app L N) v →
            BohmView.Head none v →
              (Beta S (T.app B B) ∨
                  (∃ X, Beta (T.app S X) (T.app B B) ∧ ¬Gives X (T.app B B)) ∨
                    ∃ X Y, Beta ((T.app S X).app Y) (T.app B B) ∧ ¬Gives X (T.app B B) ∧ ¬Gives Y (T.app B B)) →
                False
@interrupted : ∀ {X Y P S : Closed} {t v : Body},
  ¬UniformViews.Spine.Shows P →
    ¬Gives X P →
      ¬Gives Y P →
        Gives ((T.app S X).app Y) P →
          NormalArgs S t →
            Red t v → BohmView.Head none v → Dark (sub (plug S) t) → Beta ((T.app S X).app Y) (sub (plug S) t) → False
'Access.genericOpen' depends on axioms: [propext, Quot.sound]
'Access.halves' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## Tester.log

````text
'Tested.Ready.notOmega' depends on axioms: [propext, Quot.sound]
'Tested.Ready.restart' depends on axioms: [propext, Quot.sound]
'Tested.classifier' depends on axioms: [propext, Quot.sound]
'Tested.offKey' depends on axioms: [propext, Quot.sound]
"4.33.1"
Stages.reachRow : ∀ (c : Stages.Data) (k : Nat) (M : Closed), WeakHead.Path (Stages.op c k M) (Stages.row c k M).lam
Stages.fill : ∀ (c : Stages.Data) (k : Nat) (M : Closed) (R : Stages.Body),
  sub (plug R) (Stages.row c k M) = Stages.stage c k (Stages.entry c k) (Stages.item c (k + 1) M •ₐ R)
inductive FrontierResearch.UniformViews.Spine.Stack : {A : Type} → T A → Nat → T A → Prop
number of parameters: 2
constructors:
FrontierResearch.UniformViews.Spine.Stack.nil : ∀ {A : Type} {r : T A}, Stack r 0 r
FrontierResearch.UniformViews.Spine.Stack.push : ∀ {A : Type} {r : T A} {i : Nat} {a b : T A},
  Stack r i a → Stack r (i + 1) (a •ₐ b)
def FrontierResearch.UniformViews.Spine.Shows : Closed → Prop :=
fun X => ∃ b, Red X b.lam
def Tested.Ready : Stages.Data → Nat → Closed → Closed → Prop :=
fun c i X Y => ∃ l r q, Y = l •ₐ sub (plug X) r ∧ WeakHead.Path l (sub (plug X) (Stages.row c i q).lam)
def Tested.Gives : Closed → Closed → Prop :=
fun X P => ∃ i t, Stack X i t ∧ Beta t P
@Ready.split : ∀ {i : Nat} {X Y : Closed} {c : Stages.Data} {V : Closed},
  Ready c i X Y → Red Y V → ∃ l r q, V = l •ₐ r ∧ Beta l (sub (plug X) (Stages.row c i q).lam)
@Ready.noSupply : ∀ {i j : Nat} {X Y P : Closed} {c : Stages.Data}, Ready c i X Y → Stack omegaTerm j P → ¬Gives Y P
@classifier : ∀ {j : Nat} {P : Closed},
  Stack omegaTerm j P → ∀ (c : Stages.Data) (A₁ : Closed), ¬Gives (Stages.classifier c •ₐ A₁) P
@offKey : ∀ {X P U V J K : Closed},
  ¬Beta J K → Beta P (omegaTerm •ₐ K •ₐ U •ₐ P) → Beta X (omegaTerm •ₐ J •ₐ V •ₐ P) → ¬Gives X P
@auditFour : ∀ {P K U J X : Closed} {c : Stages.Data},
  Beta P (omegaTerm •ₐ K •ₐ U •ₐ P) →
    Beta J (Stages.classifier c •ₐ X) → ∀ (a b d e : Closed), ¬Beta (J •ₐ a •ₐ b •ₐ d •ₐ e) P
'Tested.auditTransport' depends on axioms: [propext, Quot.sound]
'Tested.auditFour' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## direct.log

````text
prefix 1 lambdas, omega arity, head steps (3, 2, 7)
prefix 2 lambdas, omega arity, head steps (2, 2, 8)
prefix 3 lambdas, omega arity, head steps (1, 2, 9)
prefix 4 lambdas, omega arity, head steps (0, 2, 10)
prefix 5 lambdas, omega arity, head steps (0, 3, 10)
repeat selector, open recovery 9
second projection 4
two hidden selector-dependent components restored at B
````
