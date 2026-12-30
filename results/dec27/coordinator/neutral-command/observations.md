# Recorded observations

Historical outputs for coordinator/neutral-command. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Generic.lean.log

````text
'Access.generic' depends on axioms: [propext, Quot.sound]
'Access.Dark.dropFresh' depends on axioms: [propext, Quot.sound]
'Access.Still.dark' depends on axioms: [propext, Quot.sound]
'Access.demandAux' depends on axioms: [propext, Classical.choice, Quot.sound]
'Access.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Access.terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Access.interrupted' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## Test.lean.log

````text
FrontierResearch.Probes.subRed {A B : Type} {m n : T A} (s : A → T B) (h : Red m n) : Red (sub s m) (sub s n)
FrontierResearch.subSub {A B C : Type} (m : T A) (s : A → T B) (t : B → T C) :
  sub t (sub s m) = sub (fun x => sub t (s x)) m
FrontierResearch.subRen {A B C : Type} (m : T A) (r : A → B) (s : B → T C) : sub s (ren r m) = sub (fun x => s (r x)) m
<stdin>:20:7: error(lean.unknownIdentifier): Unknown identifier `renAsSub`
FrontierResearch.renSub {A B C : Type} (m : T A) (s : A → T B) (r : B → C) :
  ren r (sub s m) = sub (fun x => ren r (s x)) m
FrontierResearch.subId {A : Type} (m : T A) : sub var m = m
FrontierResearch.contractSub {A B : Type} (m : T (Option A)) (n : T A) (s : A → T B) :
  sub s (sub (plug n) m) = sub (plug (sub s n)) (sub (up s) m)
<stdin>:24:7: error(lean.unknownIdentifier): Unknown constant `FrontierResearch.Par.mono`
FrontierResearch.Par.subst {A B : Type} {m n : T A} (h : Par m n) {s t : A → T B} (hs : ∀ (x : A), Par (s x) (t x)) :
  Par (sub s m) (sub t n)
<stdin>:26:7: error(lean.unknownIdentifier): Unknown constant `FrontierResearch.Par.same`
FrontierResearch.Par.refl {A : Type} (m : T A) : Par m m
FrontierResearch.Par.lam {A : Type} {m n : T (Option A)} : Par m n → Par m.lam n.lam
FrontierResearch.Red.step {A : Type} {m n p : T A} : Par m n → Red n p → Red m p
<stdin>:30:7: error(lean.unknownIdentifier): Unknown identifier `closedIn`
<stdin>:31:7: error(lean.unknownIdentifier): Unknown identifier `closedInSub`
<stdin>:32:7: error(lean.unknownIdentifier): Unknown constant `FrontierResearch.Beta.subst`
FrontierResearch.Beta.app {A : Type} {m n p q : T A} : Beta m p → Beta n q → Beta (m •ₐ n) (p •ₐ q)
FrontierResearch.Beta.lam {A : Type} {m n : T (Option A)} : Beta m n → Beta m.lam n.lam
FrontierResearch.churchRosser {A : Type} {m n : T A} : Beta m n ↔ ∃ p, Red m p ∧ Red n p
<stdin>:36:7: error(lean.unknownIdentifier): Unknown identifier `closedSub`
FrontierResearch.up {A B : Type} (s : A → T B) : Option A → T (Option B)
FrontierResearch.plug {A : Type} (n : T A) : Option A → T A
FrontierResearch.Factor.normalRigid {A : Type} {m : T A} (h : normal m = true) : Rigid m
<stdin>:40:7: error(lean.unknownIdentifier): Unknown identifier `Factor.Rigid.red`
FrontierResearch.WeakHead.factor {A : Type} {m n : T A} (h : Red m n) : ∃ t, Path m t ∧ Below t n
<stdin>:42:7: error(lean.unknownIdentifier): Unknown constant `FrontierResearch.WeakHead.Inner`
<stdin>:43:7: error(lean.unknownIdentifier): Unknown constant `FrontierResearch.T.Zero`
<stdin>:44:7: error(lean.unknownIdentifier): Unknown constant `FrontierResearch.T.Beta`
<stdin>:45:7: error(lean.unknownIdentifier): Unknown constant `FrontierResearch.T.up`
<stdin>:46:7: error(lean.unknownIdentifier): Unknown constant `FrontierResearch.T.plug`
````

<a id="out-3"></a>
## Tester.lean.log

````text
'Tested.Ready.notOmega' depends on axioms: [propext, Quot.sound]
'Tested.Ready.restart' depends on axioms: [propext, Quot.sound]
'Tested.classifier' depends on axioms: [propext, Quot.sound]
'Tested.offKey' depends on axioms: [propext, Quot.sound]
````
