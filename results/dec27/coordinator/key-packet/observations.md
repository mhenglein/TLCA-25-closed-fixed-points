# Recorded observations

Historical outputs for coordinator/key-packet. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean-first.log

````text
<stdin>:206:4: error: Invalid target: Index in target's type is not a variable (consider using the `cases` tactic instead)
  sub (plug t) b
theorem PaidMarker.Packet.force : ∀ {A : Type} {k : Mark} {m n p : T A} {i : Nat} {b : T (Option A)} {s t : T A},
  Never m →
    Path k i (m.app p) n →
      WeakHead.Path s b.lam →
        Red (s.app t) n → (∃ v u, n = v.app u ∧ Path k i m v ∧ Path k i p u) ∧ Red (sub (plug t) b) n :=
fun {A} {k} {m n p} {i} {b} {s t} hz l waits r =>
  have split := project hz l;
  ⟨split,
    Exists.casesOn (WeakHead.factor r) fun w h =>
      And.casesOn h fun f g =>
        Exists.casesOn (count f) fun w_1 d =>
          Or.casesOn (cut waits d)
            (fun h =>
              Exists.casesOn h fun u h =>
                And.casesOn h fun left right =>
                  Eq.ndrec (motive := fun w =>
                    WeakHead.Path (s.app t) w → WeakHead.Below w n → Trace w_1 (s.app t) w → Red (sub (plug t) b) n)
                    (fun f g d =>
                      And.casesOn right fun left a =>
                        WeakHead.Below.casesOn (motive := fun a a_1 t_1 =>
                          u.app t = a → n = a_1 → g ≍ t_1 → Red (sub (plug t) b) n) g
                          (fun x h => False.elim (noConfusion_of_Nat T.ctorIdx h))
                          (fun {a b_1} a_1 h => False.elim (noConfusion_of_Nat T.ctorIdx h))
                          (fun {m_1 n_1 p_1 q} h a_1 h_1 =>
                            app.noConfusion (Eq.refl A) (heq_of_eq h_1) fun A_eq a_eq =>
                              Eq.ndrec (motive := fun {m} =>
                                ∀ (h : WeakHead.Below m p_1),
                                  t ≍ n_1 → n = p_1.app q → g ≍ WeakHead.Below.app h a_1 → Red (sub (plug t) b) n)
                                (fun h a_eq =>
                                  Eq.ndrec (motive := fun {n_2} =>
                                    ∀ (a : Red n_2 q),
                                      n = p_1.app q → g ≍ WeakHead.Below.app h a → Red (sub (plug t) b) n)
                                    (fun a_2 h_2 =>
                                      Eq.ndrec (motive := fun {n} =>
                                        Path k i (m.app p) n →
                                          Red (s.app t) n →
                                            (∃ v t, n = v.app t ∧ Path k i m v ∧ Path k i p t) →
                                              ∀ (g : WeakHead.Below (u.app t) n),
                                                g ≍ WeakHead.Below.app h a_2 → Red (sub (plug t) b) n)
                                        (fun l r split g h_3 =>
                                          Exists.casesOn split fun w h_4 =>
                                            Exists.casesOn h_4 fun w_2 h_5 =>
                                              And.casesOn h_5 fun e right =>
                                                And.casesOn right fun j right =>
                                                  And.casesOn (app.inj e) fun left right_1 =>
                                                    Eq.ndrec (motive := fun w =>
                                                      p_1.app q = w.app w_2 →
                                                        Path k i m w → Red (sub (plug t) b) (p_1.app q))
                                                      (fun e j =>
                                                        Eq.ndrec (motive := fun w =>
                                                          Path k i p w →
                                                            p_1.app q = p_1.app w → Red (sub (plug t) b) (p_1.app q))
                                                          (fun right e =>
                                                            Exists.casesOn
                                                              (Red.confluent (WeakHead.Below.red h)
                                                                (WeakHead.Path.red a))
                                                              fun w h =>
                                                              And.casesOn h fun x y =>
                                                                Exists.casesOn (Shorten.binder y) fun w_3 h =>
                                                                  And.casesOn h fun left right => ⋯)
                                                          right_1 right e)
                                                      left e j)
                                        (Eq.symm h_2) l r split g)
                                    (eq_of_heq a_eq) a_1)
                                (eq_of_heq a_eq) h)
                          (Eq.refl (u.app t)) (Eq.refl n) (HEq.refl g))
                    (Eq.symm left) f g d)
            fun h => Exists.casesOn h fun w_2 h => And.casesOn h fun left tr => sorry⟩
theorem PaidMarker.Packet.restore : ∀ {A : Type} {k : Mark} {m n p q : T A} {i : Nat} {b : T (Option A)} {s t : T A},
  Never m →
    Path k i (m.app p) n →
      WeakHead.Path s b.lam → Red (s.app t) n → Path k 0 (sub (plug t) b) q → Meet k i (m.app p) q :=
fun {A} {k} {m n p q} {i} {b} {s t} hz l waits r safe =>
  Exists.casesOn (Path.rectangle safe (force hz l waits r).right) fun w h =>
    And.casesOn h fun u v => Exists.intro w ⟨Path.add l u, v⟩
'PaidMarker.Packet.force' depends on axioms: [propext, sorryAx, Quot.sound]
'PaidMarker.Packet.restore' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-2"></a>
## lean.log

````text
theorem PaidMarker.Packet.force : ∀ {A : Type} {k : Mark} {m n p : T A} {i : Nat} {b : T (Option A)} {s t : T A},
  Never m →
    Path k i (m.app p) n →
      WeakHead.Path s b.lam →
        Red (s.app t) n → (∃ v u, n = v.app u ∧ Path k i m v ∧ Path k i p u) ∧ Red (sub (plug t) b) n :=
fun {A} {k} {m n p} {i} {b} {s t} hz l waits r =>
  have split := project hz l;
  ⟨split,
    Exists.casesOn (WeakHead.factor r) fun w h =>
      And.casesOn h fun f g =>
        Exists.casesOn (count f) fun w_1 d =>
          Or.casesOn (cut waits d)
            (fun h =>
              Exists.casesOn h fun u h =>
                And.casesOn h fun left right =>
                  Eq.ndrec (motive := fun w =>
                    WeakHead.Path (s.app t) w → WeakHead.Below w n → Trace w_1 (s.app t) w → Red (sub (plug t) b) n)
                    (fun f g d =>
                      And.casesOn right fun left a =>
                        WeakHead.Below.casesOn (motive := fun a a_1 t_1 =>
                          u.app t = a → n = a_1 → g ≍ t_1 → Red (sub (plug t) b) n) g
                          (fun x h => False.elim (noConfusion_of_Nat T.ctorIdx h))
                          (fun {a b_1} a_1 h => False.elim (noConfusion_of_Nat T.ctorIdx h))
                          (fun {m_1 n_1 p_1 q} h a_1 h_1 =>
                            app.noConfusion (Eq.refl A) (heq_of_eq h_1) fun A_eq a_eq =>
                              Eq.ndrec (motive := fun {m} =>
                                ∀ (h : WeakHead.Below m p_1),
                                  t ≍ n_1 → n = p_1.app q → g ≍ WeakHead.Below.app h a_1 → Red (sub (plug t) b) n)
                                (fun h a_eq =>
                                  Eq.ndrec (motive := fun {n_2} =>
                                    ∀ (a : Red n_2 q),
                                      n = p_1.app q → g ≍ WeakHead.Below.app h a → Red (sub (plug t) b) n)
                                    (fun a_2 h_2 =>
                                      Eq.ndrec (motive := fun {n} =>
                                        Path k i (m.app p) n →
                                          Red (s.app t) n →
                                            (∃ v t, n = v.app t ∧ Path k i m v ∧ Path k i p t) →
                                              ∀ (g : WeakHead.Below (u.app t) n),
                                                g ≍ WeakHead.Below.app h a_2 → Red (sub (plug t) b) n)
                                        (fun l r split g h_3 =>
                                          Exists.casesOn split fun w h_4 =>
                                            Exists.casesOn h_4 fun w_2 h_5 =>
                                              And.casesOn h_5 fun e right =>
                                                And.casesOn right fun j right =>
                                                  And.casesOn (app.inj e) fun left right_1 =>
                                                    Eq.ndrec (motive := fun w =>
                                                      p_1.app q = w.app w_2 →
                                                        Path k i m w → Red (sub (plug t) b) (p_1.app q))
                                                      (fun e j =>
                                                        Eq.ndrec (motive := fun w =>
                                                          Path k i p w →
                                                            p_1.app q = p_1.app w → Red (sub (plug t) b) (p_1.app q))
                                                          (fun right e =>
                                                            Exists.casesOn
                                                              (Red.confluent (WeakHead.Below.red h)
                                                                (WeakHead.Path.red a))
                                                              fun w h =>
                                                              And.casesOn h fun x y =>
                                                                Exists.casesOn (Shorten.binder y) fun w_3 h =>
                                                                  And.casesOn h fun left right => ⋯)
                                                          right_1 right e)
                                                      left e j)
                                        (Eq.symm h_2) l r split g)
                                    (eq_of_heq a_eq) a_1)
                                (eq_of_heq a_eq) h)
                          (Eq.refl (u.app t)) (Eq.refl n) (HEq.refl g))
                    (Eq.symm left) f g d)
            fun h =>
            Exists.casesOn h fun w_2 h =>
              And.casesOn h fun left tr =>
                have erase := fun {x y} {j} trace =>
                  Trace.rec (fun {m} => Red.refl) (fun {m n p} {i} a a_1 ih => Red.step (WeakHead.Head.par a) ih) trace;
                Red.trans (erase tr) (WeakHead.Below.red g)⟩
theorem PaidMarker.Packet.restore : ∀ {A : Type} {k : Mark} {m n p q : T A} {i : Nat} {b : T (Option A)} {s t : T A},
  Never m →
    Path k i (m.app p) n →
      WeakHead.Path s b.lam → Red (s.app t) n → Path k 0 (sub (plug t) b) q → Meet k i (m.app p) q :=
fun {A} {k} {m n p q} {i} {b} {s t} hz l waits r safe =>
  Exists.casesOn (Path.rectangle safe (force hz l waits r).right) fun w h =>
    And.casesOn h fun u v => Exists.intro w ⟨Path.add l u, v⟩
'PaidMarker.Packet.force' depends on axioms: [propext, Quot.sound]
'PaidMarker.Packet.restore' depends on axioms: [propext, Quot.sound]
````
