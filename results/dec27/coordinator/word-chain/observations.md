# Recorded observations

Historical outputs for coordinator/word-chain. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## cross.txt

````text
positions 0101001101 01001101
ok 1 links 4 openings 1040 operators
ok 2 links 6 openings 1560 operators
ok 3 links 8 openings 2080 operators
ok 4 links 10 openings 2600 operators
real 13.93
user 13.68
sys 0.19
````

<a id="out-2"></a>
## cross1.txt

````text
Traceback (most recent call last):
  File "swarm/C0/word-chain/cross.py", line 29, in <module>
    front=heads(toy("old"),"010",5)
          ^^^^^^^^^^^^^^^^^^^^^^^^^
  File "swarm/C0/word-chain/cross.py", line 21, in heads
    if good: assert two(a) or two(b) or a==p.I or b==p.I
                    ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
AssertionError
real 0.17
user 0.13
sys 0.01
````

<a id="out-3"></a>
## lean1.log

````text
[No output recorded]
````

<a id="out-4"></a>
## lean2.log

````text
[No output recorded]
````

<a id="out-5"></a>
## lean3.log

````text
'WordChain.offset' depends on axioms: [propext]
'WordChain.excess' depends on axioms: [propext, Quot.sound]
````

<a id="out-6"></a>
## ref.txt

````text
1 1 1
2 1 3
3 1 5
4 1 7
5 1 9
6 1 21
7 251 23
8 1 29
9 1 31
10 1 33
PASS 33 5 4264
real 0.35
user 0.33
sys 0.01
````

<a id="out-7"></a>
## test.txt

````text
Traceback (most recent call last):
  File "swarm/C0/word-chain/chain.py", line 202, in <module>
    run(2,7)
  File "swarm/C0/word-chain/chain.py", line 141, in run
    a0,w0=left(y,0)
          ^^^^^^^^^
  File "swarm/C0/word-chain/chain.py", line 135, in left
    field,paid=unfold(at(y,path))
               ^^^^^^^^^^^^^^^^^^
  File "swarm/C0/word-chain/chain.py", line 96, in unfold
    t,r=advance(t,rr)
        ^^^^^^^^^^^^^
  File "swarm/C0/word-chain/chain.py", line 73, in advance
    t,out[path]=step(t,path)
                ^^^^^^^^^^^^
  File "swarm/C0/word-chain/chain.py", line 67, in step
    assert closed(value)
           ^^^^^^^^^^^^^
AssertionError
real 0.19
user 0.15
sys 0.01
````

<a id="out-8"></a>
## test2.txt

````text
m 2 nodes 18654 prices 24 3 paid/group 520 first 33
links 1 openings 4 last 2337 DAG 33139
links 2 openings 6 last 149793 DAG 36240
links 7 openings 16 last 160842843834657 DAG 51740
m 3 nodes 25762 prices 34 3 paid/group 780 first 289
links 1 openings 6 last 149793 DAG 69354
links 2 openings 9 last 76695841 DAG 73984
links 3 openings 12 last 39268272417 DAG 78614
real 8.11
user 7.87
sys 0.21
````
