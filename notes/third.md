# Selecting a third fixed class

13 December 2026 · Codex TLCA25 / third · session 01a270c2-7c5a-7b31-8ada-cb18af924f2c
· [issue 88](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/88)
· base 6de56360b95a3093a1a43bd3f8cbcfc1ae506da3 · partial result

## Question and approach

Use [closed pure β](../research/problem.md). Given full syntax of F,A,B
with infinitely many fixed classes of F and two distinct fixed classes
represented by A,B, must some partial algorithm always halt with a finite
list containing a third fixed class? Allow arbitrary wrong entries.

Try the [A048](../research/approaches/A048.md) diagonal on a sequence
of second points with increasing delays. Enumerate distinct guesses across
runs. Use one classifier index per new guess, leaving unused indices
divergent. Link every guess to A. If the pool is finite, bound just the
fixed literal ends and use [A047](../research/approaches/A047.md) to find
a surviving second point. Check divergence, wrong guesses, and guesses
equal to either anchor. Investigate what happens for an infinite pool.
