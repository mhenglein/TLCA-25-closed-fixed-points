# Recorded observations

Historical outputs for coordinator/a7. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean.log

````text
theorem A7.Field.oneField : ∀ {A : Type} (f : Field A) (X : T A) (pay : Nat → T A),
  (∀ (i : Nat) (w : T A), Red (f.item i w) (f.grow i (f.print i) w)) →
    (∀ (i : Nat) (w : T A), Red (f.item i w) (f.grow i w f.back)) →
      (∀ (i : Nat), Red (f.print i) (pay i)) →
        Red f.back X →
          ∀ (j i : Nat), ∃ c, Shell c ∧ (∀ (w : T A), Red (f.item i w) (c w)) ∧ Red (f.item i X) (c (pay (i + j))) :=
fun {A} f X pay front rear delivery first j i =>
  Nat.recAux (motive := fun j =>
    ∀ (i : Nat), ∃ c, Shell c ∧ (∀ (w : T A), Red (f.item i w) (c w)) ∧ Red (f.item i X) (c (pay (i + j))))
    (fun i =>
      Exists.intro (fun z => f.grow i z X)
        ⟨Shell.left ((f.item (i + 1) X).app (f.term i)) (Shell.right (f.head i) (Shell.right f.wrap Shell.hole)),
          ⟨fun w =>
            Red.trans (rear i w)
              (Red.app Red.refl (Red.app (Red.app (Red.app Red.refl (Red.app Red.refl first)) Red.refl) Red.refl)),
            Red.trans (front i X) (Red.app (Red.app Red.refl (Red.app Red.refl (delivery i))) Red.refl)⟩⟩)
    (fun j ih i =>
      Exists.casesOn (ih (i + 1)) fun c h =>
        And.casesOn h fun s right =>
          And.casesOn right fun r p =>
            Exists.intro (fun z => (f.top i (f.print i)).app ((c z).app (f.term i)))
              ⟨Shell.right (f.top i (f.print i)) (Shell.left (f.term i) s),
                ⟨fun w => Red.trans (front i w) (Red.app Red.refl (Red.app (r w) Red.refl)),
                  Red.trans (front i X)
                    (Red.app Red.refl
                      (Red.app
                        (Eq.mp
                          (congrArg (fun _a => Red (f.item (i + 1) X) (c (pay _a)))
                            (have this := Decidable.byContradiction fun a => Field.oneField._proof_1_1 j i a;
                            this))
                          p)
                        Red.refl))⟩⟩)
    j i
'A7.Field.oneField' depends on axioms: [propext, Quot.sound]
'A7.exclude' does not depend on any axioms
````
