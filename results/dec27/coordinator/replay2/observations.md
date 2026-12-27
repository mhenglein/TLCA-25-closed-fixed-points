# Recorded observations

Historical outputs for coordinator/replay2. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## a4-review-fixed.log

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

<a id="out-2"></a>
## a7-one-field.log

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

<a id="out-3"></a>
## lineage-control.log

````text
'FrontierResearch.Lineage.copies' does not depend on any axioms
'FrontierResearch.Lineage.gate' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-4"></a>
## mass.log

````text
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 (104944, 22257, 2708902, 1217593) Gtr (995252, 200319, 74771664, 30252996, Counter({'t': 66773}))
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf (21596, 5270, 406613, 69290) Gtr (232424, 47436, 9919071, 3942787, Counter({'t': 15812}))
U₀ 2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a (4789512, 1165614, 907617743, 10919538) Gtr (51414100, 10490532, 20850129279, 7076403821, Counter({'t': 3496844}))
W₀ 55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee (4789512, 1165614, 907617743, 10919537) Gtr (51414100, 10490532, 20850129279, 7076403820, Counter({'t': 3496844}))
````

<a id="out-5"></a>
## offset.log

````text
n=71 p=8 q=7 minimum rank 4717718768054198861823 charge 35039246669984689452320 offset 30321527901930490590497
REJECT alleged offset 0
REJECT alleged offset 30321527901930490590496
REJECT alleged offset 30321527901930490590498
````

<a id="out-6"></a>
## pattern-replay.log

````text
'D26.both' depends on axioms: [propext, Quot.sound]
'D26.boundary' does not depend on any axioms
'Replay26.replay' depends on axioms: [propext, Quot.sound]
'Replay26.unionActive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Check26.merge' depends on axioms: [propext]
'Check26.step' depends on axioms: [propext, Quot.sound]
'Check26.coincidence' depends on axioms: [propext, Classical.choice, Quot.sound]
Check26.coincidence {A : Type} (st : Stable A) (p q : P A) (e : A) (a : Active (inert e p)) (b : Active (inert e q))
  (eq : Beta (D26.get true p) (D26.get true q)) :
  ∃ r, Red (D26.get false p) (D26.get true r) ∧ Red (D26.get false q) (D26.get false r) ∧ Active (inert e r)
'Check26.commonPattern' depends on axioms: [propext, Classical.choice, Quot.sound]
Check26.commonPattern {A : Type} (p q : P A) (e : A) (a : Good (inert e p)) (b : Good (inert e q))
  (eq : Beta (D26.get true p) (D26.get true q)) :
  ∃ r, Red (D26.get false p) (D26.get true r) ∧ Red (D26.get false q) (D26.get false r) ∧ Good (inert e r)
'R1Pattern.restoreTwo' depends on axioms: [propext, Quot.sound]
'R1Pattern.regroup' depends on axioms: [propext, Quot.sound]
R1Pattern.restoreTwo {A : Type} (m : T (Option (Option A))) :
  Red (((ren some (ren some m.lam.lam)).app (var (some none))).app (var none)) m
R1Pattern.regroup {A B C : Type} {row : T A} {old : T B} {newH : T C} (a : B → T A) (c : C → T B)
  (givenRow : Beta row (sub a old)) (change : Beta old (sub c newH)) : Beta row (sub (fun x => sub a (c x)) newH)
````

<a id="out-7"></a>
## probe.log

````text
frame e8f37e35888695fef05c444daabfe4f1044eb2d9c88acc9e35f3dde4b2825259 4 2057
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 21596
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 104944
ok shortlex 0..8
ok unpack complete and six failures
ok zero pass
ok zero mismatch
ok shape before scope
ok no newly enabled mark
ok inner only
ok inner only result
ok lift below binder
ok lower above binder
ok two nested marks
ok one total step insufficient
ok split total two
ok gap via lower bound
ok malformed first
ok p>8 cost zero
ok out binds outer x
ok p>8 nontrivial length
ok p=8 bill
ok quote binder/app/variable
ok quote open index
ok ctrl tiny
ok front tiny vs named
ok back tiny vs named
ok frame slots
ok protected old
ok decoder with second projection
ok half
ok default with second projection
ok send mock field front
ok send mock field back
ok send equality gate
ok key all differ
ok key last match
U 2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a 4789512
W 55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee 4789512
ok p9 local exact seek
ok p9 local gap
ok hit price bound
ok zero key index
ok zero index kernel tiny k
````

<a id="out-8"></a>
## replay.log

````text
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 (104944, 22257, 2708902, 1217593) Gtr (995252, 200319, 74771664, 30252996, Counter({'t': 66773}))
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf (21596, 5270, 406613, 69290) Gtr (232424, 47436, 9919071, 3942787, Counter({'t': 15812}))
U₀ 2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a (4789512, 1165614, 907617743, 10919538) Gtr (51414100, 10490532, 20850129279, 7076403821, Counter({'t': 3496844}))
W₀ 55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee (4789512, 1165614, 907617743, 10919537) Gtr (51414100, 10490532, 20850129279, 7076403820, Counter({'t': 3496844}))
REJECT terminal instead of old incorrect residual
REJECT one bad direction
REJECT capture at internal j incorrect residual
REJECT shift z to h incorrect residual
p,q 9 20 bits 44315133411257 offset 30321527901930490590497 threshold constant 30321527901930490590535
key,source,end bits [1217953, 719570742016, 1608366500313]
REJECT key meets at 40
p,q 1 0 bits 2667827912284 offset 30321527901930490590497 threshold constant 30321527901930490590499
key,source,end bits [22, 762236546364, 1143354819531]
APPROVE by disjoint root shapes
A0 [2, 1, 1, 1, 1, 1, 62988223, 1, 2] ('5ecc215656b4aad5d027db0367afe20dbbddec5a40d182692a226a7879e6d068', 1608366500313)
right [5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] ('5ecc215656b4aad5d027db0367afe20dbbddec5a40d182692a226a7879e6d068', 1608366500313)
B0 [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] ('2bbb238e69dbe81c48e523a76c17c9746bc94e72c61f3c588b4711d9434564ba', 1227245791644)
first-right-residual [2] ('9e9ae6dea2cea2e31bdabc3a9597d5f6e4c43a5dc1c8194ac18daf3c9ea21c2a', 1227245791977)
first-left-residual [1] ('9e9ae6dea2cea2e31bdabc3a9597d5f6e4c43a5dc1c8194ac18daf3c9ea21c2a', 1227245791977)
A1 [1, 1, 1, 1, 1, 1, 62988223, 1, 2] ('f4e6325d45a5178f9a0ad4cdbcd0ad0b17a81ee5d9bb4c660799f141e0e58c6e', 1608366499953)
off [1] ('c4b37908d651dbe5e17c63045de76c8a671cf22f163c166705df975b74b15e8a', 1143354819531)
````

<a id="out-9"></a>
## small.log

````text
PASS: 3 small templates under 3 distinct outer binder arrangements
````

<a id="out-10"></a>
## v2record-start.log

````text
theorem R4v2.commonStart : ∀ (z : Closed) (f g : Under) {d d' p x : Closed},
  Par d d' →
    Par p x →
      have O := body z f g;
      Par (wait (O d p) p) ((O d x).app p) ∧
        Par (wait (O d p) p) (wait (O d' x) p) ∧
          Par ((O d x).app p) ((O d' x).app p) ∧ Par (wait (O d' x) p) ((O d' x).app p) :=
fun z f g {d d' p x} keys start =>
  ⟨supply p (liftBody z f g (Par.refl d) start),
    ⟨Par.app (Par.app (Par.lam (Par.rename (liftBody z f g keys start) some)) (Par.refl ident)) (Par.refl p),
      ⟨Par.app (liftBody z f g keys (Par.refl x)) (Par.refl p), supply p (Par.refl (body z f g d' x))⟩⟩⟩
'R4v2.commonStart' depends on axioms: [propext, Quot.sound]
````

<a id="out-11"></a>
## x3-Xi.log

````text
'FrontierResearch.X3.solves' depends on axioms: [propext, Quot.sound]
'FrontierResearch.X3.sourceBottom' depends on axioms: [propext, Quot.sound]
'FrontierResearch.X3.sourceI' does not depend on any axioms
````

<a id="out-12"></a>
## x6-review-X6.log

````text
'X6.unpack' depends on axioms: [propext, Quot.sound]
'X6.repack' depends on axioms: [propext, Quot.sound]
'X6.exposesBinder' depends on axioms: [propext, Quot.sound]
'X6.safeCode' depends on axioms: [propext, Quot.sound]
````
