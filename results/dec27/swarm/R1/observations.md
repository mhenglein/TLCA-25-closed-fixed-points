# Recorded observations

Historical outputs for swarm/R1. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## controls.log

````text
A at q(P), q(Q), r(Q) (1, 0, 1)
A at q(P), q(Q), r(Q) (1, 1, 0)
{'crossings': 47503, 'special': 150, 'pending': 4, 'path_counts': 191, 'walks': 15, 'visits': 659, 'groups': 75, 'edges': 58, 'inheritance': 52, 'balances': 52, 'losses': 51, 'nonzero_balance': 1, 'enclosing_uses': 1}
Separate control with jumps +1 and -1 passed.
````

<a id="out-2"></a>
## lean-attempt1.log

````text
<stdin>:85:13: error: Tactic `subst` failed: did not find equation for eliminating 'B'

case one
A G : Type
d : Data A G
a c : A
Q : G
e : d.edge c Q
B : G
a✝ : A
Q✝ : G
u : d.edge a✝ Q✝
he : d.group c = Q✝
⊢ d.Path a✝ Q
<stdin>:108:7: error: unknown tactic
<stdin>:107:55: error: unsolved goals
A G : Type
d : Data A G
L : d.Laws
a b : A
Q : G
start : d.s b (d.q (d.group a)) = 1
xs : List A
cross : ∀ (c : A), c ∈ xs → d.s c (d.r Q) = 1 ∧ d.q (d.group c) < d.q (d.group a) ∧ d.q (d.group a) ≤ d.time c
balance : d.s b (d.q (d.group a)) - d.s b (d.r Q) = (List.map (fun c => d.diff b (d.group c)) xs).sum
h : d.s b (d.r Q) - d.s b (d.q Q) = 0
kept : ¬d.s b (d.q Q) = 1
c : A
m : c ∈ xs
v : d.diff b (d.group c) ≠ 0
s : d.s c (d.r Q) = 1
p : d.q (d.group c) < d.q (d.group a)
w : d.q (d.group a) ≤ d.time c
eq : d.useBlock a = d.birth Q
z : d.s a (d.q Q) = 0
y : d.s a (d.r Q) = 1
lt : d.time a < d.time c
lo : d.useBlock a ≤ d.useBlock c
⊢ d.time c < d.r Q
<stdin>:98:2: error: unsolved goals
case neg
A G : Type
d : Data A G
L : d.Laws
a b : A
Q : G
start : d.s b (d.q (d.group a)) = 1
xs : List A
cross : ∀ (c : A), c ∈ xs → d.s c (d.r Q) = 1 ∧ d.q (d.group c) < d.q (d.group a) ∧ d.q (d.group a) ≤ d.time c
balance : d.s b (d.q (d.group a)) - d.s b (d.r Q) = (List.map (fun c => d.diff b (d.group c)) xs).sum
h : d.s b (d.r Q) - d.s b (d.q Q) = 0
kept : ¬d.s b (d.q Q) = 1
c : A
m : c ∈ xs
v : d.diff b (d.group c) ≠ 0
s : d.s c (d.r Q) = 1
p : d.q (d.group c) < d.q (d.group a)
w : d.q (d.group a) ≤ d.time c
eq : d.useBlock a = d.birth Q
z : d.s a (d.q Q) = 0
y : d.s a (d.r Q) = 1
lt : d.time a < d.time c
lo : d.useBlock a ≤ d.useBlock c
hi : d.useBlock c ≤ d.birth Q
⊢ d.Path b Q
<stdin>:96:38: error: unsolved goals
case neg
A G : Type
d : Data A G
L : d.Laws
a b : A
Q : G
e : d.edge a Q
start : d.s b (d.q (d.group a)) = 1
xs : List A
cross : ∀ (c : A), c ∈ xs → d.s c (d.r Q) = 1 ∧ d.q (d.group c) < d.q (d.group a) ∧ d.q (d.group a) ≤ d.time c
balance : d.s b (d.q (d.group a)) - d.s b (d.r Q) = (List.map (fun c => d.diff b (d.group c)) xs).sum
h : ¬d.diff b Q = 0
⊢ d.s b (d.q Q) = 1 ∨ d.Path b Q
'R1.Data.detect' depends on axioms: [propext, Quot.sound]
'R1.Data.inheritLoss' depends on axioms: [sorryAx]
````

<a id="out-3"></a>
## lean-attempt2.log

````text
'R1.Data.detect' depends on axioms: [propext, Quot.sound]
'R1.Data.inheritLoss' depends on axioms: [propext, Quot.sound]
````
