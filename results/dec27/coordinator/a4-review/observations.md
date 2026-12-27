# Recorded observations

Historical outputs for coordinator/a4-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean-first.log

````text
<stdin>:16:6: error(lean.unknownIdentifier): Unknown identifier `subBox`
<stdin>:14:58: error: unsolved goals
T Q x : Closed
⊢ Beta (sub (plug x) (box (ren some T ·ₗ fst (var none)) (ren some Q ·ₗ snd (var none))))
    (box (T ·ₗ fst x) (Q ·ₗ snd x))
<stdin>:21:6: error(lean.unknownIdentifier): Unknown identifier `subBox`
<stdin>:19:48: error: unsolved goals
s x : Closed
⊢ Beta (sub (plug x) (box (ren some (fst s)) (snd (var none)))) (box (fst s) (snd x))
'A4Review.allInputs' depends on axioms: [propext, sorryAx, Quot.sound]
'A4Review.fails' depends on axioms: [propext, sorryAx, Quot.sound]
'A4Review.noDecoder' depends on axioms: [propext, Quot.sound]
A4Review.allInputs {T Q m k u : Closed} (hk : Fixed Q k) (only : ∀ (v : Closed), Fixed Q v → Beta v k) :
  Fixed (comp (gate (box m k)) (op T Q)) u ↔ Beta u (box m k)
A4Review.fails {T Q m k u : Closed} (hk : Fixed Q k) (only : ∀ (v : Closed), Fixed Q v → Beta v k) (moves : ¬Fixed T m)
  (h : Fixed (comp (gate (box m k)) (op T Q)) u) :
  Fixed (gate (box m k)) u ∧
    ¬Beta (gate (box m k) ·ₗ (gate (box m k) ·ₗ (op T Q ·ₗ u))) (op T Q ·ₗ (gate (box m k) ·ₗ u))
A4Review.noDecoder {r F d : Closed} {level : Closed → Prop} (empty : ∀ (v : Closed), level v → ¬Fixed F v)
  (land : ∀ (v : Closed), Fixed (comp r F) v → level (d ·ₗ v)) :
  ¬∀ (v : Closed), Fixed (comp r F) v → Beta (d ·ₗ (r ·ₗ (F ·ₗ v))) (F ·ₗ (d ·ₗ v))
````

<a id="out-2"></a>
## lean.log

````text
'A4Review.allInputs' depends on axioms: [propext, Quot.sound]
'A4Review.fails' depends on axioms: [propext, Quot.sound]
'A4Review.noDecoder' depends on axioms: [propext, Quot.sound]
A4Review.allInputs {T Q m k u : Closed} (hk : Fixed Q k) (only : ∀ (v : Closed), Fixed Q v → Beta v k) :
  Fixed (comp (gate (box m k)) (op T Q)) u ↔ Beta u (box m k)
A4Review.fails {T Q m k u : Closed} (hk : Fixed Q k) (only : ∀ (v : Closed), Fixed Q v → Beta v k) (moves : ¬Fixed T m)
  (h : Fixed (comp (gate (box m k)) (op T Q)) u) :
  Fixed (gate (box m k)) u ∧
    ¬Beta (gate (box m k) ·ₗ (gate (box m k) ·ₗ (op T Q ·ₗ u))) (op T Q ·ₗ (gate (box m k) ·ₗ u))
A4Review.noDecoder {r F d : Closed} {level : Closed → Prop} (empty : ∀ (v : Closed), level v → ¬Fixed F v)
  (land : ∀ (v : Closed), Fixed (comp r F) v → level (d ·ₗ v)) :
  ¬∀ (v : Closed), Fixed (comp r F) v → Beta (d ·ₗ (r ·ₗ (F ·ₗ v))) (F ·ₗ (d ·ₗ v))
````
