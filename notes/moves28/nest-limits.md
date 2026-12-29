# What remains after choosing twice?

29 December 2026 · [Proof](nest.md) · [Review](../../reviews/moves28/nest.md) · [Replay](nest-replay.md)

The result keeps the [repeated print implementation](twin.md). Replacing it by [the single print](once.md) is unnecessary for this subclass of anchors. The proof uses the real P(q) = λa.Ω a L(q,a,a) under the q binder. Equality of the generated list equations on separate inputs would not permit that substitution.

## The interpolation question

An initial [independent reading](../../results/moves28/nest/Represent-archive.json) of earlier theorems found no proof that every solution of H_h z =β z was selected by some g. This absence was not a refutation. The new `missing` theorem supplies the counterexamples. Fix h. Each Z_h(s) is a solution by [Arc.atSign](Gap2.md). Yet `generic` and `excluded` show it cannot equal m[H_h] for any stream m, even one that only passes the two probes. This excludes every g H_h. Distinctness of the Z_h(s) follows from `Arc.uniform`.

There is no inconsistency between this exclusion and the fact that Z_h(s) forces infinitely many fixed classes for F(k,Z_h(s)). The latter statement is proved by direct label comparison in [the other argument](arc.md). The ways of certifying the anchors differ.

## What would still be needed

A parameter z giving a finite count would have to be fixed by H_h yet outside both families. The [necessary condition](twin.md) would identify every raw V(h,z,t) with z. Can even one prescribed tag reach z? The [next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8170920766) installs that requirement directly in a new fixed-point equation. Choosing a solution to it does not exhaust its solutions.
