# Recorded observations

Historical outputs for coordinator/chain-proof. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## chain.log

````text
m 2 nodes 18654 prices 24 3 paid/group 520 first 33
links 1 openings 4 last 2337 DAG 33139
links 2 openings 6 last 149793 DAG 36240
links 7 openings 16 last 160842843834657 DAG 51740
m 3 nodes 25762 prices 34 3 paid/group 780 first 289
links 1 openings 6 last 149793 DAG 69354
links 2 openings 9 last 76695841 DAG 73984
links 3 openings 12 last 39268272417 DAG 78614
````

<a id="out-2"></a>
## cross.log

````text
positions 0101001101 01001101
ok 1 links 4 openings 1040 operators
ok 2 links 6 openings 1560 operators
ok 3 links 8 openings 2080 operators
ok 4 links 10 openings 2600 operators
````

<a id="out-3"></a>
## direct.log

````text
prediction 1 260 33 16
prediction 2 260 289 144
prediction 3 260 2337 1168
MATCH 1 all payments and both exit binders
MATCH 2 all payments and both exit binders
MATCH 3 all payments and both exit binders
letter counts for openings 2,3,4,6,9,12,16: [33, 289, 2337, 149793, 76695841, 39268272417, 160842843834657]
````

<a id="out-4"></a>
## lean.log

````text
'WordChain.offset' depends on axioms: [propext]
'WordChain.excess' depends on axioms: [propext, Quot.sound]
WordChain.Block.reset {A : Type} {p : WordChain.Plan} {s t : WordChain.T A} {bs : List (WordChain.W A)}
  (h : WordChain.Block p s bs t) (u : WordChain.W A) : WordChain.Block p (WordChain.set u s) bs t
WordChain.offset {A B : Type} {p : WordChain.Plan} (u : Nat → WordChain.T A) (w : Nat → List (WordChain.W A))
  (a b : A → WordChain.W B) (y : Nat → WordChain.T B) (v : Nat → List (WordChain.W B)) (z z' : WordChain.W B)
  (hu : ∀ (n : Nat), WordChain.Block p (u n) (w n) (u (n + 1)))
  (hy : ∀ (n : Nat), WordChain.Block p (y n) (v n) (y (n + 1))) (ha : WordChain.relab a (u 0) = WordChain.set z' (y 1))
  (hb : WordChain.relab b (u 0) = WordChain.set z (y 0)) (n : Nat) :
  List.map (WordChain.W.hom a) (w n) = v (n + 1) ∧
    List.map (WordChain.W.hom b) (w n) = v n ∧
      WordChain.relab a (u (n + 1)) = y (n + 2) ∧ WordChain.relab b (u (n + 1)) = y (n + 1)
WordChain.excess (m limit : Nat) (hm : 2 ≤ m) : ∃ j, limit + j < (j + 1) * m
````

<a id="out-5"></a>
## reference.log

````text
1 1 1
2 1 3
3 1 5
4 1 7
5 1 9
6 1 21
7 251 23
8 1 29
9 1 31
10 1 33
PASS 33 5 4264
````
