# Recorded observations

Historical outputs for coordinator/v2record. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean-initial.log

````text
<stdin>:10:10: error: unexpected token 'prefix'; expected '_' or identifier
<stdin>:10:16: error: unexpected identifier; expected ':'
<stdin>:11:22: error: unexpected token '('; expected ':'
<stdin>:13:17: error(lean.unknownIdentifier): Unknown identifier `list`
<stdin>:15:8: error: declaration uses `sorry`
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
'R4v2.commonStart' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-2"></a>
## lean.log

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

<a id="out-3"></a>
## mass-initial.log

````text
Traceback (most recent call last):
  File "swarm/C0/v2record/mass-initial.py", line 11, in <module>
    src=(here/'LB/candidate-v2.md').read_text()
        ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "$LOCAL/Cellar/python@3.12/3.12.5/Frameworks/Python.framework/Versions/3.12/lib/python3.12/pathlib.py", line 1027, in read_text
    with self.open(mode='r', encoding=encoding, errors=errors) as f:
         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "$LOCAL/Cellar/python@3.12/3.12.5/Frameworks/Python.framework/Versions/3.12/lib/python3.12/pathlib.py", line 1013, in open
    return io.open(self, mode, buffering, encoding, errors, newline)
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
FileNotFoundError: [Errno 2] No such file or directory: 'swarm/C0/LB/candidate-v2.md'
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
## offset-initial.log

````text
Traceback (most recent call last):
  File "swarm/C0/v2record/offset-initial.py", line 27, in <module>
    gap=offset()
        ^^^^^^^^
  File "swarm/C0/v2record/offset-initial.py", line 14, in offset
    assert least(n,8,7)==int('1'+'1'*8+'0'+'1'*7+'0'+'000'*18,2)-1
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
AssertionError
````

<a id="out-6"></a>
## offset.log

````text
n=71 p=8 q=7 minimum rank 4717718768054198861823 charge 35039246669984689452320 offset 30321527901930490590497
REJECT alleged offset 0
REJECT alleged offset 30321527901930490590496
REJECT alleged offset 30321527901930490590498
````

<a id="out-7"></a>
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

<a id="out-8"></a>
## small.log

````text
PASS: 3 small templates under 3 distinct outer binder arrangements
````
