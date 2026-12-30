# Recorded observations

Historical outputs for swarm/B3. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## capture.log

````text
plain V path b00000bbbbb01101bbb nearest binder first ('j', '_', '_', 'z', 'y', 't', 'g', 'f', 'a') depth 9
protected V guard path b0101010101bbbbb0111011bbb00
at unprotected V path, operator spine ((('t', ('x', ('y', 'x', None), None)), ('_', ('_', ((('t', ('x', ('y', 'x', None), None)), ('_', ('_', ((('t', ('x', ('y', 'x', None), None)), ('_', ('_', '?0@9', None), None)), (
Python named protection gives 0
object protect Z gives 13
frame at this application is a pair of 2 children
half path b001bbbbb1b0101010101bbbbb0111011bbb00 0
````

<a id="out-2"></a>
## index.log

````text
excess, n, p, q, first word, rank, floor (30321527901930490590497, 71, 8, 7, '11111111011111110000000000000000000000000000000000000000000000000000000', 4717718768054198861823, 35039246669984689452320)
````

<a id="out-3"></a>
## lean.log

````text
'B3.exactPrice' depends on axioms: [propext, Quot.sound]
````

<a id="out-4"></a>
## lengths.log

````text
e8f37e35888695fef05c444daabfe4f1044eb2d9c88acc9e35f3dde4b2825259 4 2057
1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 104944
0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 21596
2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a 0 4789512
55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee 0 4789512
key, front insert, back insert, V(K,hole) without hole bits (1217593, 22257, 2708902) (7114869105, 10490532, 20850129279) (7107875416, 10490532, 20850129279) (42669457350, 62965964, 125984738733)
D, B, P, X, Y 169225016628 169225016668 338450033338 846125083326 846125083337
p q c x T bit lengths 8 18 1217917 846125884913 1227245791970
left [846125884913, 846125884900, 846125884887, 846125884880, 720011659540, 719570741962, 888795758612, 1227245791968] right [1227246593870, 1227246549320, 1227246504770, 1227246460220, 1227246415670, 1227246371120, 1227246326570, 1227246282020, 1227246237470, 1227246192920, 1227246148370, 1227246103820, 1227246059270, 1227246014720, 1227245970170, 1227245925620, 1227245881070, 1227245836520] n 31103932260000
p q c x T bit lengths 9 20 1217953 719570742016 1608366500313
left [719570742016, 1227245791995, 1227245792006, 1227245791993, 1227245791980, 1227245791973, 1101132367885, 1100691450307, 1269916466957] right [1100691451045, 1608366500997, 1608366500961, 1608366500925, 1608366500889, 1608366500853, 1608366500817, 1608366500781, 1608366500745, 1608366500709, 1608366500673, 1608366500637, 1608366500601, 1608366500565, 1608366500529, 1608366500493, 1608366500457, 1608366500421, 1608366500385, 1608366500349] n 44315133411257
p q c x T bit lengths 1 0 22 762236546364 1143354819531
left [762236546364] right [] n 2667827912284
````

<a id="out-5"></a>
## recheck-v2.log

````text
Both pins and guard-only diff PASS
Guard index 13 whole protected V matches
key, front insert, back insert, V(K,hole) without hole bits (53, 5, 10) (259, 15, 63) (945, 51, 510) (9859, 718, 9358)
D, B, P, X, Y 25848 25888 51778 129426 129437
Small V and B both match
Guard index 13 whole protected V matches
````

<a id="out-6"></a>
## small.log

````text
key, front insert, back insert, V(K,hole) without hole bits (53, 5, 10) (259, 15, 63) (945, 51, 510) (9859, 718, 9358)
D, B, P, X, Y 25848 25888 51778 129426 129437
Traceback (most recent call last):
  File "swarm/B3/small.py", line 14, in <module>
    assert measure(ns['db']​(ns['half']​(named(k),list0('?old'))))==B
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
AssertionError
````
