# Recorded observations

Historical outputs for coordinator/route-mass. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Align-0.log

````text
<stdin>:16:9: error: Only parameters appearing in the declaration header may have their binders kinds be overridden

Hint: If this is not intended to be an override, use a binder with a type: for example, `(x : _)`
<stdin>:24:24: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:26:4: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:41:23: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:42:24: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:43:4: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:61:9: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:61:33: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:62:4: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:64:2: error: No goals to be solved
<stdin>:89:37: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:90:19: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:119:24: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:120:19: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:143:37: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:144:19: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:148:11: error: Tactic `rcases` failed: `x✝ : Prop` is not an inductive datatype
<stdin>:152:23: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:153:19: error(lean.unknownIdentifier): Unknown identifier `Fill`

Note: It is not possible to treat `Fill` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
<stdin>:157:11: error: Tactic `rcases` failed: `x✝ : Prop` is not an inductive datatype
````

<a id="out-2"></a>
## Align-1.log

````text
[No output recorded]
````

<a id="out-3"></a>
## Align-2.log

````text
[No output recorded]
````

<a id="out-4"></a>
## Align-3.log

````text
<stdin>:340:38: error(lean.unknownIdentifier): Unknown identifier `zero_add`
<stdin>:341:4: error: Tactic `split` failed: Could not split an `if` or `match` expression in the type
  if q (0 + 1 + 1) = true then none = some z else none = some z
of `p`

Hint: Use `set_option trace.split.failure true` to display additional diagnostic information

case zero
A : Type
z : A
g x : T A
b : T (Option A)
h : Clear z g
q : Path
a : q 0 = true
c : q 1 = true
p : if q (0 + 1 + 1) = true then none = some z else none = some z
⊢ False
<stdin>:433:21: error: Tactic `simp` failed with a nested error:
maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
````

<a id="out-5"></a>
## Align-4.log

````text
[No output recorded]
````

<a id="out-6"></a>
## Align-5.log

````text
<stdin>:571:23: error: unsolved goals
A : Type
z : A
Y : T A → Prop
E : Nat → T A
b p : Nat
blocks : Blocks z Y
read : Readings E Y b p
l n : Nat
large : 0 * p ≤ n
e : T A
eq : Beta e (E n)
x✝ : Path
⊢ (List.finRange l).length ≤ l
'RouteTest.align' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.pulseOfExpansion' depends on axioms: [propext]
'RouteTest.suppress' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.count' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-7"></a>
## Align-6.log

````text
<stdin>:571:23: error: unsolved goals
A : Type
z : A
Y : T A → Prop
E : Nat → T A
b p : Nat
blocks : Blocks z Y
read : Readings E Y b p
l n : Nat
large : 0 * p ≤ n
e : T A
eq : Beta e (E n)
x✝ : Path
⊢ (List.finRange l).length ≤ l
<stdin>:571:32: error: This simp argument is unused:
  List.length_finRange

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'RouteTest.align' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.pulseOfExpansion' depends on axioms: [propext]
'RouteTest.suppress' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.count' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-8"></a>
## Align-7.log

````text
'RouteTest.align' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.pulseOfExpansion' depends on axioms: [propext]
'RouteTest.suppress' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.count' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-9"></a>
## Query-0.log

````text
List.finRange (n : Nat) : List (Fin n)
List.mem_finRange {n : Nat} (x : Fin n) : x ∈ List.finRange n
List.length_finRange {n : Nat} : (List.finRange n).length = n
List.length_map.{u_1, u_2} {α : Type u_1} {β : Type u_2} {as : List α} (f : α → β) : (List.map f as).length = as.length
List.mem_map.{u_1, u_2} {α : Type u_1} {β : Type u_2} {b : β} {f : α → β} {l : List α} :
  b ∈ List.map f l ↔ ∃ a, a ∈ l ∧ f a = b
List.mem_map_of_mem.{u_1, u_2} {α : Type u_1} {β : Type u_2} {l : List α} {a : α} {f : α → β} (h : a ∈ l) :
  f a ∈ List.map f l
List.mem_cons_self.{u_1} {α : Type u_1} {a : α} {l : List α} : a ∈ a :: l
List.mem_cons_of_mem.{u_1} {α : Type u_1} (y : α) {a : α} {l : List α} : a ∈ l → a ∈ y :: l
Classical.byCases {p q : Prop} (hpq : p → q) (hnpq : ¬p → q) : q
<stdin>:11:7: error(lean.unknownIdentifier): Unknown constant `List.mem_of_mem_cons_of_ne`
List.rec.{u_1, u} {α : Type u} {motive : List α → Sort u_1} (nil : motive [])
  (cons : (head : α) → (tail : List α) → motive tail → motive (head :: tail)) (t : List α) : motive t
Nat.add_le_add_right {n m : Nat} (h : n ≤ m) (k : Nat) : n + k ≤ m + k
Nat.succ_le_succ {n m : Nat} : n ≤ m → n.succ ≤ m.succ
FrontierResearch.Red.trans {A : Type} {m n p : FrontierResearch.T A} (h : FrontierResearch.Red m n)
  (k : FrontierResearch.Red n p) : FrontierResearch.Red m p
FrontierResearch.churchRosser {A : Type} {m n : FrontierResearch.T A} :
  FrontierResearch.Beta m n ↔ ∃ p, FrontierResearch.Red m p ∧ FrontierResearch.Red n p
````

<a id="out-10"></a>
## Query-1.log

````text
List.finRange (n : Nat) : List (Fin n)
List.mem_filterMap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → Option β} {l : List α} {b : β} :
  b ∈ List.filterMap f l ↔ ∃ a, a ∈ l ∧ f a = some b
List.mem_flatMap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {f : α → List β} {b : β} {l : List α} :
  b ∈ List.flatMap f l ↔ ∃ a, a ∈ l ∧ b ∈ f a
List.idxOf.{u} {α : Type u} [BEq α] (a : α) : List α → Nat
List.getElem_idxOf.{u_1} {α : Type u_1} [BEq α] [LawfulBEq α] {x : α} {xs : List α} (h : List.idxOf x xs < xs.length) :
  xs[List.idxOf x xs] = x
<stdin>:7:7: error(lean.unknownIdentifier): Unknown constant `List.idxOf_inj`
<stdin>:8:7: error(lean.unknownIdentifier): Unknown constant `List.mem_product`
List.finRange_reverse {n : Nat} : (List.finRange n).reverse = List.map Fin.rev (List.finRange n)
<stdin>:10:7: error(lean.unknownIdentifier): Unknown constant `List.mem_of_mem_cons_of_ne`
List.range (n : Nat) : List Nat
<stdin>:12:7: error(lean.unknownIdentifier): Unknown constant `List.getElem?_idxOf`
<stdin>:13:7: error(lean.unknownIdentifier): Unknown constant `List.idxOf_eq_iff`
````

<a id="out-11"></a>
## Query-2.log

````text
List.idxOf_lt_length_of_mem.{u_1} {α : Type u_1} {a : α} [BEq α] [EquivBEq α] {l : List α} (h : a ∈ l) :
  List.idxOf a l < l.length
List.getElem_mem.{u_1} {α : Type u_1} {l : List α} {n : Nat} (h : n < l.length) : l[n] ∈ l
List.mem_iff_get.{u_1} {α : Type u_1} {a : α} {l : List α} : a ∈ l ↔ ∃ n, l.get n = a
List.getElem?_eq_getElem.{u_1} {α : Type u_1} {l : List α} {i : Nat} (h : i < l.length) : l[i]? = some l[i]
<stdin>:6:7: error(lean.unknownIdentifier): Unknown constant `List.getElem?_idxOf_of_mem`
<stdin>:7:7: error(lean.unknownIdentifier): Unknown constant `List.getElem?_idxOf`
````

<a id="out-12"></a>
## replay.log

````text
'RouteTest.align' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.spread' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.pulseOfExpansion' depends on axioms: [propext]
'RouteTest.suppress' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteTest.count' depends on axioms: [propext, Classical.choice, Quot.sound]
````
