# What a closed return can read from one label

14 December 2026 · [issue 129](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/129) · base `3d7898d446c78be64770440ad319c3235be94b56`

## Plan before implementation

Work on [C016](../research/claims/C016.md) at n = 1 in [pure closed λβ](../research/problem.md). Take arbitrary exact classifiers. Can we reduce the laws to returning data from the first label alone? If that is impossible, what must a closed return do on a grid whose entries are genuine labels but whose ordered pairs need not be data?

1. Keep the first equation on data separate. Compare the original laws with returning on two exposed inputs and on one. Try to recover the reverse label by a fixed point of a row, including the case of extra fixed points. Test both directions of every reduction, with no restriction to normalizing arguments.
2. Form the grid from independent raw pairs. Test equalities between outputs in both orders. Include diagonal cells, cells sharing just one index, transposed cells and reversed input labels. Check how far [A077](../research/approaches/A077.md) and [A083](zero-return.md) allow the maps to vary. Separate a closed term supplying values everywhere from the distinct equations in [A088](scalar-return.md).
3. Seek either a contradiction in every case or a construction with the full kernel. Test distinctions on old classifiers and applications admitting extra fixed points outside the data. Count all fixed classes of any proposed solution. Keep [Q001](../research/questions/Q001.md) separate.
4. Formalize stable implications. Check hypotheses, statements, axioms and kernel replay using isolated outputs and one Lean worker. Record ordinary arguments separately. A bounded failure is UNKNOWN.
