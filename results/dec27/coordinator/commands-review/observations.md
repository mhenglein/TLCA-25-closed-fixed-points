# Recorded observations

Historical outputs for coordinator/commands-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## pending.log

````text
theorem CommandsCheck.pending : ∀ {A : Type} {m : T A} {v : A} {spine u u' : T (Option A)},
  Path m ((var (some v)).app spine).lam →
    Red m u.lam →
      Par u u' →
        ∀ (P : Closed), Beta (sub (fun x => const P) u.lam) (const P) ∧ ∃ b, u' = (var (some v)).app b ∧ Red spine b :=
fun {A} {m} {v} {spine u u'} h d r P =>
  have f := expose h d;
  ⟨Exists.casesOn (rigidArg f) fun b h =>
      And.casesOn h fun left right =>
        Eq.ndrec (motive := fun {u} =>
          Red m u.lam → Par u u' → Red ((var (some v)).app spine) u → Beta (sub (fun x => const P) u.lam) (const P))
          (fun d r f =>
            id
              (Eq.mpr
                (id
                  (congrArg (fun _a => Beta ((ren some _a).app (sub (up fun x => _a) b)).lam (ren some P).lam)
                    (const.eq_1 P)))
                (Eq.mpr
                  (id
                    (congrArg (fun _a => Beta (_a.app (sub (up fun x => (ren some P).lam) b)).lam (ren some P).lam)
                      (ren.eq_3 some (ren some P))))
                  (Eq.mpr
                    (id
                      (congrArg
                        (fun _a => Beta (_a.lam.app (sub (up fun x => (ren some P).lam) b)).lam (ren some P).lam)
                        (renRen P some (Option.map some))))
                    (have e := rfl;
                    Eq.mpr
                      (id
                        (congrArg
                          (fun _a =>
                            Beta ((ren _a P).lam.app (sub (up fun x => (ren some P).lam) b)).lam (ren some P).lam)
                          e))
                      (Eq.mpr
                        (id
                          (congrArg
                            (fun _a => Beta (_a.lam.app (sub (up fun x => (ren some P).lam) b)).lam (ren some P).lam)
                            (Eq.symm (renRen P some some))))
                        (Beta.lam (constApply (ren some P) (sub (up fun x => (ren some P).lam) b)))))))))
          (Eq.symm left) d r f,
    rigidArg (Red.trans f (Red.step r Red.refl))⟩
'CommandsCheck.pending' depends on axioms: [propext, Quot.sound]
````
