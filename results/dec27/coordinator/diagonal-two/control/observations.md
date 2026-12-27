# Recorded observations

Historical outputs for coordinator/diagonal-two/control. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## confirm.log

````text
'TwoTests.openLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.converse' depends on axioms: [propext, Quot.sound]
'TwoTests.distinctX' depends on axioms: [propext, Quot.sound]
'TwoTests.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.exactTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.exampleTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.oneProbe' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## readback.log

````text
'TwoTests.openLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.converse' depends on axioms: [propext, Quot.sound]
'TwoTests.distinctX' depends on axioms: [propext, Quot.sound]
'TwoTests.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.exactTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.exampleTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.oneProbe' depends on axioms: [propext, Quot.sound]
structure TwoTests.Apart (a r b s : Nat) : Prop
number of parameters: 4
fields:
  TwoTests.Apart.ab : a ≠ b
  TwoTests.Apart.as' : a ≠ s
  TwoTests.Apart.rb : r ≠ b
  TwoTests.Apart.rs : r ≠ s
  TwoTests.Apart.ar : a ≠ r
  TwoTests.Apart.bs : b ≠ s
constructor:
  TwoTests.Apart.mk {a r b s : Nat} (ab : a ≠ b) (as' : a ≠ s) (rb : r ≠ b) (rs : r ≠ s) (ar : a ≠ r) (bs : b ≠ s) :
    Apart a r b s
def TwoTests.Accept : FrontierResearch.Closed → Nat → Nat → FrontierResearch.Closed → Nat → Prop :=
fun g r a l i =>
  FrontierResearch.Beta ((FrontierResearch.T.app g (Z r)).app (test a l)) (it (test a l) i ((Z r).app (test a l)))
TwoTests.diagonal {a b r s i j : Nat} {l w g : FrontierResearch.Closed} (d : Apart a r b s) (il : InJ (test a l))
  (iw : InJ (test b w))
  (e : FrontierResearch.Beta ((FrontierResearch.T.app g (Z r)).app (test a l)) (it (test a l) i ((Z r).app (test a l))))
  (h :
    FrontierResearch.Beta ((FrontierResearch.T.app g (Z s)).app (test b w)) (it (test b w) j ((Z s).app (test b w)))) :
  i = j ∧ Form g i ∧ FrontierResearch.Infinite g
TwoTests.exactTest {a b r s i j : Nat} {l w g : FrontierResearch.Closed} (d : Apart a r b s) (il : InJ l) (iw : InJ w) :
  Accept g r a l i ∧ Accept g s b w j ↔
    i = j ∧
      (FrontierResearch.Beta g (program i (FrontierResearch.T.var F)) ∨
        FrontierResearch.Beta g (program i (eta (FrontierResearch.T.var F))) ∨
          i = 0 ∧ FrontierResearch.Beta g FrontierResearch.ident)
TwoTests.exampleTest {i j : Nat} {g : FrontierResearch.Closed} (h : Accept g 0 1 FrontierResearch.ident i)
  (e : Accept g 3 2 FrontierResearch.ident j) : i = j ∧ Form g i ∧ FrontierResearch.Infinite g
def FrontierResearch.Infinite : FrontierResearch.Closed → Prop :=
fun F => ∃ u, (∀ (i : Nat), FrontierResearch.Fixed F (u i)) ∧ ∀ (i j : Nat), FrontierResearch.Beta (u i) (u j) → i = j
def TwoTests.Z : {A : Type} → Nat → FrontierResearch.T A :=
fun {A} r => o.app (FrontierResearch.BohmSeed.tag r)
def TwoTests.program : Nat → FrontierResearch.T U → FrontierResearch.T Empty :=
fun i k => (body i k).lam.lam
def TwoTests.test : {A : Type} → Nat → FrontierResearch.T A → FrontierResearch.T A :=
fun {A} a L => ((Z a).app ((FrontierResearch.ren some L).app (FrontierResearch.T.var none))).lam
````

<a id="out-3"></a>
## replay.log

````text
'TwoTests.openLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.converse' depends on axioms: [propext, Quot.sound]
'TwoTests.distinctX' depends on axioms: [propext, Quot.sound]
'TwoTests.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.exactTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.exampleTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTests.oneProbe' depends on axioms: [propext, Quot.sound]
````
