# Recorded observations

Historical outputs for hourly/20261227-0728/headline. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## head_loop.log

````text
weak-head cycles=8, persistent z copies=1, non-head endpoint=R I
G(a) =beta R I =beta G(b), while z survives every weak-head cycle
````

<a id="out-2"></a>
## parked.log

````text
depth=0 parked copies=1
depth=1 parked copies=2
depth=2 parked copies=4
depth=3 parked copies=8
depth=4 parked copies=16
depth=5 parked copies=32
depth=6 parked copies=64
H(t) = (λz.Ω) D^n(Ω t) is root-active, H(a)=βH(b)=Ω, and the head path never reads t
````
