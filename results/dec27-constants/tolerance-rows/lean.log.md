# tolerance-rows / lean.log

Historical output in the original run.

```text
Contact.countable.{u} {α : Type u} {a b : α} {cl : Rel α → Rel α} {p : Nat → Fin 3 → α} (h : Clean p cl) {is : List Nat}
  (n : is.Nodup) (g : Seq (fun i => cl (row a b p i)) is a b) :
  Three (Seq (fun i => cl (src a b p i)) is) (cl (mids p is)) (Seq (fun i => cl (dst a b p i)) is) a b
'Contact.pack' depends on axioms: [propext]
'Contact.rows' depends on axioms: [propext]
'Contact.countable' depends on axioms: [propext]

```
