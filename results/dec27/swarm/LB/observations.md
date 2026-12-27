# Recorded observations

Historical outputs for swarm/LB. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## check.txt

````text
PASS shortlex, data quotation, translation, shell, marked paths, budget, open field and decoder. Machine ticks 1702811
PASS actual controller fillers, toy field gate, both approved packets, sextuple controls. Total ticks 1781172
````

<a id="out-2"></a>
## error.txt

````text
[No output recorded]
````

<a id="out-3"></a>
## lean.txt

````text
'FrontierResearch.LB.aliasGate' depends on axioms: [propext, Quot.sound]
````

<a id="out-4"></a>
## roots.txt

````text
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 False 104944
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 False 21596
front 2f868d1c29e49375612888739b91137be9e64ef242a04a349d667181a3eda70a 0 False 4789512
back 55d109eac03d40814a06c7c8881808f37f9136ac9a536ec10ffaa713770367ee 0 False 4789512
half 25c02eef75e5e1a1583d7476992f6c3e023c4101be619d2ac5b231ddf57f9867 0 True 434673017
P 77754fa5881c664efe850678f2075b9745566fda4b4c91cc6762426678ce921a 0 False 869346035
Hrow 7592cf9bfae99e9a3bc2895042d4c4d31a1858d3461ff89584e1d55e9b518e5d 0 False 1177832701
b bd0aa2fa7fc700097919f2044f605eb8c4cf224ce70f72baceb8126cc4552253 0 False 2355665406
b(K) 3cc69ec37b71028a5ec9370dfcea4005dc67e409d0c5f1b6265b60cbe4d88beb 0 False 2356085177
F_K(P) 59a9699d9edf6cf7a84becf76cea4f6d2b0964790466ccb14ecfee29d5ad5918 0 False 2047388619
unique nodes including intermediates 104713
````

<a id="out-5"></a>
## sizes.txt

````text
K, V(c,x), half, P, Hrow (104944, 22257) (308486651, 62943707) (434673017, 188964676) (869346035, 377929353) (1177832701, 440873066)
````

<a id="out-6"></a>
## v1failure.txt

````text
Traceback (most recent call last):
  File "swarm/LB/check.py", line 102, in <module>
    if __name__=='__main__':check()
                            ^^^^^^^
  File "swarm/LB/check.py", line 100, in check
    assert tree(out)==expected
           ^^^^^^^^^^^^^^^^^^^
AssertionError
````
