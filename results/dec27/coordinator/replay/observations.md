# Recorded observations

Historical outputs for coordinator/replay. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## A2-driver.log

````text
'A2.driver' depends on axioms: [propext]
````

<a id="out-2"></a>
## A2-private-test.log

````text
'A2.feedback' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## A3-private-test.log

````text
'A3.retain' depends on axioms: [propext, Quot.sound]
````

<a id="out-4"></a>
## B2-private-test.log

````text
'B2.pairSlot' does not depend on any axioms
'B2.switchCost' depends on axioms: [propext, Quot.sound]
'B2.nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'B2.squareCharge' depends on axioms: [propext, Quot.sound]
'B2.nextHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
'B2.noSmallLineage' depends on axioms: [propext, Quot.sound]
````

<a id="out-5"></a>
## B3-private-test.log

````text
'B3.exactPrice' depends on axioms: [propext, Quot.sound]
````

<a id="out-6"></a>
## LA-Cut.log

````text
'LA.cross' depends on axioms: [propext, Quot.sound]
'LA.allSections' depends on axioms: [propext, Quot.sound]
'LA.overflow' depends on axioms: [propext, Quot.sound]
````

<a id="out-7"></a>
## LB-private-test.log

````text
'FrontierResearch.LB.aliasGate' depends on axioms: [propext, Quot.sound]
````

<a id="out-8"></a>
## LX-private-test.log

````text
'FrontierResearch.LX.collisionIff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.LX.fixedIff' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-9"></a>
## R1-check-balance.log

````text
A at q(P), q(Q), r(Q) (1, 0, 1)
A at q(P), q(Q), r(Q) (1, 1, 0)
{'crossings': 47503, 'special': 150, 'pending': 4, 'path_counts': 191, 'walks': 15, 'visits': 659, 'groups': 75, 'edges': 58, 'inheritance': 52, 'balances': 52, 'losses': 51, 'nonzero_balance': 1, 'enclosing_uses': 1}
Separate control with jumps +1 and -1 passed.
````

<a id="out-10"></a>
## R1-private-test.log

````text
'R1.Data.detect' depends on axioms: [propext, Quot.sound]
'R1.Data.inheritLoss' depends on axioms: [propext, Quot.sound]
````

<a id="out-11"></a>
## R1-trace.log

````text
A at q(P), q(Q), r(Q) (1, 0, 1)
nonzero 9 12 17 33 1 1 0 [((5, 8), 31)]
A at q(P), q(Q), r(Q) (1, 1, 0)
{'crossings': 47503, 'special': 150, 'pending': 4, 'path_counts': 191, 'walks': 15, 'visits': 659, 'groups': 75, 'edges': 58, 'inheritance': 52, 'balances': 52, 'losses': 51, 'enclosing_uses': 1}
Separate control with jumps +1 and -1 passed.
````

<a id="out-12"></a>
## R2-private-test.log

````text
'FrontierResearch.R2.transfer' depends on axioms: [propext, Quot.sound]
'FrontierResearch.R2.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
FrontierResearch.Canonical.collapse :
  ∃ C Y₀ u,
    Choices.Fpc Y₀ ∧
      Fixed C (Y₀ ·ₗ C) ∧
        (∀ (Y : Closed), Choices.Fpc Y → Beta (Y ·ₗ C) (Y₀ ·ₗ C)) ∧
          (∀ (i : Nat), Fixed C (u i)) ∧
            (∀ (i j : Nat), Beta (u i) (u j) → i = j) ∧ ∀ (i : Nat) (Y : Closed), Choices.Fpc Y → ¬Beta (u i) (Y ·ₗ C)
'FrontierResearch.Canonical.collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-13"></a>
## R3-private-test.log

````text
'FrontierResearch.R3.audit' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrontierResearch.Spectrum.every' depends on axioms: [propext, Quot.sound]
````

<a id="out-14"></a>
## R4-private-test.log

````text
'R4.dropAtMostOne' depends on axioms: [propext]
'R4.keepBinder' does not depend on any axioms
````

<a id="out-15"></a>
## X1-private-test.log

````text
'X1.test' depends on axioms: [propext, Quot.sound]
'X1.apartTags' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-16"></a>
## X2-private-test.log

````text
'FrontierResearch.X2.filterIff' depends on axioms: [propext, Classical.choice, Quot.sound]
FrontierResearch.Spectrum.stepIff (Q H A X : Closed) :
  Fixed (step Q H ·ₗ A) X ↔ ∃ x t, Beta X (Injective.box x t) ∧ Fixed (Q ·ₗ A) x ∧ Fixed (H ·ₗ x) t
FrontierResearch.Spectrum.every {A B Q : Closed} (r : Rows Q A B) (n : Nat) :
  Projection.Exactly (Fixed (chain Q n ·ₗ A)) (n + 1)
````

<a id="out-17"></a>
## check-v2.log

````text
PASS shortlex, data quotation, translation, shell, marked paths, budget, open field and decoder. Machine ticks 1702811
PASS actual controller fillers, toy field gate, both approved packets, sextuple controls. Total ticks 1781172
````

<a id="out-18"></a>
## literal.log

````text
arity 1 reducts 10 60-step traces 10
arity 2 reducts 143 60-step traces 143
50 open component checks passed
````

<a id="out-19"></a>
## recheck-v2.log

````text
Both pins and guard-only diff PASS
Guard index 13 whole protected V matches
key, front insert, back insert, V(K,hole) without hole bits (53, 5, 10) (259, 15, 63) (945, 51, 510) (9859, 718, 9358)
D, B, P, X, Y 25848 25888 51778 129426 129437
Small V and B both match
Guard index 13 whole protected V matches
````

<a id="out-20"></a>
## roots.log

````text
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 False 104944
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 False 21596
front 2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a 0 False 4789512
back 55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee 0 False 4789512
half 25c02eef75e5e1a1583d7476992f6c3e023c4101be619d2ac5b231ddf57f9867 0 True 434673017
P 77754fa5881c664efe850678f2075b9745566fda4b4c91cc6762426678ce921a 0 False 869346035
Hrow 7592cf9bfae99e9a3bc2895042d4c4d31a1858d3461ff89584e1d55e9b518e5d 0 False 1177832701
b bd0aa2fa7fc700097919f2044f605eb8c4cf224ce70f72baceb8126cc4552253 0 False 2355665406
b(K) 3cc69ec37b71028a5ec9370dfcea4005dc67e409d0c5f1b6265b60cbe4d88beb 0 False 2356085177
F_K(P) 59a9699d9edf6cf7a84becf76cea4f6d2b0964790466ccb14ecfee29d5ad5918 0 False 2047388619
unique nodes including intermediates 104713
````

<a id="out-21"></a>
## sizes.log

````text
K, V(c,x), half, P, Hrow (104944, 22257) (308486651, 62943707) (434673017, 188964676) (869346035, 377929353) (1177832701, 440873066)
````
