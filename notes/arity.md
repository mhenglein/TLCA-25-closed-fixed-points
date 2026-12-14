# How many inputs can affect a correction?

14 December 2026 · Codex TLCA25 · [#131](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/131) · [base](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/f5db3b5a664d4cc836ae257094bc1d00fe4c83d9)

## Plan before proof

Assume the [A096](../research/approaches/A096.md) all-input correction for [C016](../research/claims/C016.md) with two symmetric labels. A partner would compute the reverse of a genuine label from that label alone. If there is no partner, can a fixed number bound how many arguments affect an expression built by repeated correction on labels and their reverses?

1. Use the two output terms from the [uniform split](mixed-grid.md#a-second-count-without-the-reader) and treat reversal as a function on classes. Never assume we can compute it when only one input label is available. Take binary operations m and its conjugate by reversal. Both return their common input on the diagonal.
2. Feed each operation disjoint copies of a calculation on independent labels. If neither increases the number of essential inputs, try representing the two operations by choosing coordinates between the copies. Test which equations would force a partner. Check finite range for the proposed symmetric expression on raw pairs.
3. If arity must grow, keep a record of the tree depth needed. Count disjoint **proper two-cycles** on finite selections from the [A083](zero-return.md#3-one-sequence-chosen-before-the-maps) sequence. State when the sequence, terms and cutoff are chosen. Compare with A096 and check k = 1, 2, 3.
4. Falsify stronger statements on coordinate products and projections. Ask two readers to check the argument and its use of the closed-input assumptions separately. Formalize the link from coordinate choice to an actual partner, including the required constancy test. Check the scope of the Lean result independently. A failed bounded search would leave the question open.

An arity result alone neither constructs a correction nor gives an upper bound on its range. The target in [Q001](../research/questions/Q001.md) counts fixed classes of a single closed term.
