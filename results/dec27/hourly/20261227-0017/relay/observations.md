# Recorded observations

Historical outputs for hourly/20261227-0017/relay. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## checks.log

````text
PASS: four-letter rotation, five-token positive bill, direct readbacks
````

<a id="out-2"></a>
## demand.log

````text
0 blocks 1 required, 1 seen for origin 1 max length 0
1 blocks 2 required, 4 seen for origin 1 max length 8
2 blocks 4 required, 29 seen for origin 1 max length 16
3 blocks 8 required, 192 seen for origin 1 max length 24
4 blocks 16 required, 1258 seen for origin 1 max length 32
````

<a id="out-3"></a>
## phase-controls.log

````text
relay 1 rounds 8 nodes 7163 max_mass 39 depth 5
   ARRRRRAA edges 57524 max_match 4 ('CERT', 0)
   ARRARRAA edges 57528 max_match 4 ('CERT', 0)
   ARRRRRAAARRARRAA edges 115052 max_match 4 ('CERT', 0)
relay 2 rounds 12 nodes 7211 max_mass 209 depth 8
   ARRRRRAA edges 58186 max_match 6 ('CERT', 0)
   ARRARRAA edges 58184 max_match 7 ('CERT', 0)
   ARRRRRAAARRARRAA edges 116370 max_match 7 ('CERT', 0)
relay 3 rounds 16 nodes 7307 max_mass 1059 depth 11
   ARRRRRAA edges 59408 max_match 8 ('CERT', 0)
   ARRARRAA edges 59392 max_match 9 ('CERT', 1)
   ARRRRRAAARRARRAA edges 118800 max_match 9 ('CERT', 1)
relay 4 rounds 20 nodes 7499 max_mass 5309 depth 14
   ARRRRRAA edges 61750 max_match 10 ('CERT', 3)
   ARRARRAA edges 61704 max_match 12 ('UNKNOWN', (3, 8))
   ARRRRRAAARRARRAA edges 123454 max_match 12 ('UNKNOWN', (5, 8))
synthetic ARRRRRAA [('CERT', 0), ('CERT', 0)]
synthetic ARRRRRAAARRRRRAA [('UNKNOWN', (1, 8)), ('CERT', 0)]
synthetic RRRRRRRRRRRRRRRRRRRRR [('CERT', 0), ('CERT', 0)]
synthetic AAAAAAAAAAAAAAAAAAAAA [('CERT', 0), ('CERT', 0)]
````
