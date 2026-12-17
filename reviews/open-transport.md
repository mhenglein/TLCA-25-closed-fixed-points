# Review of transport through arguments and tuples

17 December 2026 · [Question and proof](../notes/open-transport.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7805913650) · [Programs](../experiments/open-transport/trace.py) · [Counts](../results/open-transport/check.json)

**Status.** Ordinary proofs in pure β. The first injection alone follows from [Erasing arguments](../notes/erasing-arguments.md), as two independent attempts found. What matters for the count is its failure to transfer to a finite base, even with returns on whole programs, and the two-sided restriction on iterates. TLCA 25 is open.

## Review and limitations

* The supplied p is required to satisfy both parts of (1). The protected list must already consist of actual inequalities. It can include the finitely many distinctions of a proposed exhaustive list, with no effective way to certify them assumed. The proof does not enumerate all true inequalities. Independent review of §§1–2 checked simultaneous protection and nested open labels. The final wording makes explicit that no normal part at a waiting stage contains a reduct of W and closes remaining ambient names in the contradiction.
* The original constant lift test does not require any count assumption. It does require an equation at a free argument to identify the transported solutions with the fixed abstractions. Agreement on closed values alone cannot replace this. The failure in §1 concerns a particular injection built with the protected list. Other families or computable procedures on syntax are not ruled out by the equation.
* Independent review of §3 checked the split and identified the cost that needs no finite hypothesis. The other direction uses an open positive power on a free input. The proof permits arbitrary changes to the field programs by open β, and the joins in the split argument are simultaneous across each entire fiber. This avoids charging a new change for each occurrence of an identified variable. Finite count alone does not require H to act by the particular proposed rows in §5 openly.
* Independent review of §4 checked both directions of the estimate. The lower inequality follows also from [Positive rate §2](../notes/positive-rate.md#2-projection-and-attainment). The upper estimate uses the running maximum and the unrestricted arm at B. It yields exact **rates**, with no claim that the last cost bounds all earlier costs up to an additive constant. The logarithmic estimate needs a rigid self-map. No such self-map is known here in general.
* The [initial price description](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7806245275) of 3n counted the contracted template. At the literal λ-term there is one further round, giving 1+3n for n positive. This preserves the unbounded difference used in §§3–4.

## Reproduction

From the repository root run

    python3.12 experiments/open-transport/trace.py | diff - results/open-transport/check.json
    cd formal
    python3.12 ../experiments/open-transport/trace.py --stdin | lake env lean --stdin

The first control enumerated parallel successors from syntax, independently of the development argument. Breadth-first search to the normal pair checked n = 0 through 8 plus one open test, expanding 2,012 states summed across searches. Another 650 developments matched the serial calculation at n = 1 through 20. For a positive control use H z = ⟨z K,I(z K′)⟩ for the two selectors K,K′. Four complete developments recovered the input pair for 40 tests at n = 0 through 7, covering repeated and independent fields, including open and divergent samples. No general statement on costs follows from these samples.

Lean stdin checked that pointwise paths of equal parallel length through independent rows suffice for the same bound on all literal iterates. It uses the repository's parallel substitution theorem. The last example checks the base-q estimate f(n) ≤ (C+R)k at n < qᵏ assuming subadditivity, f(0) = 0, the one-sided bound at q multiples, and the residue bound R. A first proof tried dependent elimination at two fixed endpoints and failed. A separate zero-length lemma solves that step. The script does not formalize the waiting construction, the open display theorem or the asymptotic claim.

**Resumption.** Check §5 for pointwise agreement at every closed argument, controlling the reverse direction at an actual second fixed class. Preserve the distinction between the two charge directions.
