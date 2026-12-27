# Recorded observations

Historical outputs for coordinator/no-delay-total. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## controls.log

````text
2366 stack endpoints, 30 partially open list checks, 160 driver controls
````

<a id="out-2"></a>
## lean-first.log

````text
<stdin>:58:4: error: Invalid target: Index in target's type is not a variable (consider using the `cases` tactic instead)
  w✝².app w✝¹
Offer.second {e z : Closed} {i : Nat} {t : Closed} (h : Rounds i (pair e z) t) :
  ∃ a b, t = (a.app b).lam ∧ Rounds i z (sub (plug ident) b)
Offer.special {e z K raw : Closed} {Z : Nat → Closed} {m n : Nat} (obs : Red raw (pair e z))
  (out : Red raw (pair K (Z m))) (link : m = 0 ∨ m = 1) (start : 1 ≤ n) : ∃ j, j < n + 1 ∧ Beta z (Z j)
Offer.noFiller {e z raw : Closed} (obs : Red raw (pair e z)) (out : Red raw ident) : False
'Offer.second' depends on axioms: [propext, Quot.sound]
'Offer.special' depends on axioms: [propext, Quot.sound]
'Offer.noFiller' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-3"></a>
## lean.log

````text
Offer.second {e z : Closed} {i : Nat} {t : Closed} (h : Rounds i (pair e z) t) :
  ∃ a b, t = (a.app b).lam ∧ Rounds i z (sub (plug ident) b)
Offer.special {e z K raw : Closed} {Z : Nat → Closed} {m n : Nat} (obs : Red raw (pair e z))
  (out : Red raw (pair K (Z m))) (link : m = 0 ∨ m = 1) (start : 1 ≤ n) : ∃ j, j < n + 1 ∧ Beta z (Z j)
Offer.noFiller {e z raw : Closed} (obs : Red raw (pair e z)) (out : Red raw ident) : False
'Offer.second' depends on axioms: [propext, Quot.sound]
'Offer.special' depends on axioms: [propext, Quot.sound]
'Offer.noFiller' depends on axioms: [propext, Quot.sound]
````
