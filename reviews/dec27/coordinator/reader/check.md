# Which claims survived the checks?

27 December 2026, S26-2040/C0. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. #149/8112620377 and #149/8112825684.

The two precise statements are in tests.md. Independent R1 verdict PASS on those two statements, with the qualifications below. Ordinary proofs in normal.md and adaptive.md. These restrict every possible finite nonunique count for zero G z, without assuming that distinct solutions can be separated by observations. They give no unconditional answer for the total count.

The original working draft statement.md went too far about global readers. Keep it as a failed inference with mismatch.md. It is superseded by tests.md. The global arbitrary-label theorem in adaptive.md needs its extra premise. This does not weaken the necessary condition in normal.md or the claim about a fixed local view. From the latter the particular closed term λt.U_a(t) is a uniform injection under the stated lower bound. Passing to n-th roots uses fixed a and fixed p once a collision is supposed. The full fixed count and the efficiency of any specific program are different questions.

## Checks and boundaries

* Renew.lean over the actual FrontierResearch.T. firstCall unfolds the prefix. rotate proves forward reduction for any two edited labels and terminal supply, using only two stipulated decoder reductions. fixed proves the closed result with the same two premises. The guarding construction supplies normal decoders in the ordinary argument. sameHead compares the first i levels, depths strictly below i, of a stack of any number of cloaks over the renewed call against T_j for j≥i and k≥i. It is uniform in the label. Take i=k=a+1. Initial elaboration failed on dependent substitution, a local induction and syntax (Renew-0.log). A separate wait lemma and directed rewriting fixed these. Renew-1.log checked just regeneration. Renew-2.log and renew-final.log include the prefix theorem and printed axiom reports. No admitted obligations. Axioms reported are propext, Quot.sound and, for sameHead, Classical.choice.
* Sibling test in sibling.py uses its own de Bruijn implementation with shifting. For a=0…24 the two actual paths in adaptive.md §7 reduce as printed. A joint local policy has maximum one, by exact joint path recursion and the existence of z in each input. A global policy checking the discarded child at depth two reaches z in both. For a=0…8 the same reducer also checks the unique initial redex on distinct atomic labels and spent payload, the resulting mark, both guarded restorations and twelve prefix pairs at each a, with G=Ω. This is a control for the syntax, not a basis for a universal claim.
* R1 report and first-verdict under ../eyes-review. Replayed window2.lean on the pinned library. The decoder uses a fixed one-hole exterior, shifts bound references through lambdas and sees the cutoff node. It is applied only once other sites have been conditioned upon, with conditional independence within each row. Neither the probabilistic induction nor the general residual arguments are formalized. For marks restored below other marks use the earlier single-history cut and common-exterior replay in ../route-mass/readings.md, only after the marks have become disjoint in each individual reading. No unsound simultaneous relabeling of doubly occupied material is needed.

## Commands

Python 3.12.5, Lean 4.33.1 with the two-slot single-thread wrapper, Git 2.50.1. Deterministic, no random seed. From the repository with EY and LIVE set to the private reader and live directories, run

    shasum -a 256 -c "$EY/inputs.sha256"
    cd "$EY"
    nice -n 16 python3.12 -B "$LIVE/lean-slot.py" < Renew.lean
    nice -n 16 python3.12 -B "$LIVE/lean-slot.py" < ../eyes-review/window2.lean
    python3.12 -B sibling.py
    shasum -a 256 -c evidence.sha256

Both kernel replays and direct tests passed. No repository changes or release builds. The private evidence is released. Next question for the count itself is whether nonuniqueness forces successful recovery of the open input, possibly after passing to a different presentation. No unconditional recovery or unqualified global injection is inferred.
