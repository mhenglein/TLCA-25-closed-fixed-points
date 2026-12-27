"""Bounded controls for a halting-gated finite-count construction.

The gate has two possible payloads.  OMEGA is the non-halting proxy and K is
the halting proxy.  These checks do not decide fixed-point cardinalities.  They
record the first observable obstruction in five small contexts: an erased gate
cannot switch, while a retained gate stays head-opaque on the OMEGA branch.
"""

from pathlib import Path
import sys

repo = Path.cwd()
if not (repo / "experiments" / "route-c" / "beta.py").is_file():
    raise SystemExit("run from the TLCA repository root")
sys.path.insert(0, str(repo / "experiments" / "route-c"))
import beta


def p(source):
    return beta.parse(source)


I = p(r"\ x . x")
K = p(r"\ x y . x")
OMEGA = p(r"(\ x . x x)(\ x . x x)")


def apply(f, *args):
    for arg in args:
        f = (f, arg)
    return f


def show(name, source0, source1):
    t0, t1 = p(source0), p(source1)
    h0, h1 = beta.head(t0, 40, 2000), beta.head(t1, 40, 2000)
    c0, c1 = beta.cone(t0, limit=400, nodes=2000), beta.cone(t1, limit=400, nodes=2000)
    print(name)
    print("  nonhalting head:", h0)
    print("  halting head:   ", h1)
    print("  cones:          ", len(c0.parents), c0.complete, len(c1.parents), c1.complete)
    print("  comparison:     ", beta.compare(t0, t1, limit=400, nodes=2000, depth=4, fuel=40))


# 1. Erasure.  The gate is in an argument that is discarded.  Both branches
# reduce to the same constant, so the gate cannot change the fixed equation.
show("erased gate",
     r"\ x . (\ g . \ z . ((\ u . u u)(\ u . u u))) (\ u . u u)",
     r"\ x . (\ g . \ z . ((\ u . u u)(\ u . u u))) (\ x y . x)")

# 2. Retained zero.  The gate is the whole result.  Replacing a zero by K
# changes the output, but the nonhalting branch is opaque rather than a known
# finite operator.
show("retained gate",
     r"\ x . (\ u . u u)(\ u . u u)",
     r"\ x . \ a b . a")

# 3. Direct observation.  The halting branch exposes x, while the nonhalting
# branch remains unsolvable at the head.
show("direct observed gate",
     r"\ x . ((\ u . u u)(\ u . u u))(\ q . x)",
     r"\ x . (\ a b . a)(\ q . x)")

# 4. A tempting fallback still erases the gate on both branches.  It cannot
# return a richer operator only when the gate terminates.
show("fallback after erased search",
     r"\ x . (\ g . \ z . z) ((\ u . u u)(\ u . u u))",
     r"\ x . (\ g . \ z . z) (\ a b . a)")

# 5. Duplication does not create a conditional switch.  The nonhalting branch
# retains an opaque gate in each copy, and the halting branch exposes x.
show("duplicated retained gate",
     r"\ x . (((\ u . u u)(\ u . u u))(\ q . x)) (((\ u . u u)(\ u . u u))(\ q . x))",
     r"\ x . ((\ a b . a)(\ q . x)) ((\ a b . a)(\ q . x))")

# Negative control.  Retaining a gate alone does not force infinitely many
# fixed classes.  Both branches here are constant operators, each with one
# fixed beta-class, although their retained payloads differ.
show("retained constant negative control",
     r"\ x . ((\ u . u u)(\ u . u u))",
     r"\ x . (\ a b . a)")
