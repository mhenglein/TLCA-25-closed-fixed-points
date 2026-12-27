# The interrupted arithmetic control

Private S26-2040/C0-B, 26 December 2026. Claim in #150, comment 8106273346. Main 2d6fe3160a8816a06a16f183d0a870122a509a89, formal 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. No repository path reserved. Inputs are frozen, with the original limit failure retained as UNKNOWN for its original run.

**Result.** In the artificial local state w = 00(01000)³, supplied in reverse to seek, i = lo = fuel = 0, the parser-success continuation returns true. This says nothing about reachability of that state or the validity of any script. An independent positive control reaches the first priced shape, and its preceding gap fails. This resolves the arithmetic uncertainty only. It does not settle a minimizing switch or β-separation.

## Exact replacement

Scott Z = λz s.z, S = λn z s.s n, N(n+1) = λz s.s N(n). N(0) = Z. The local program in ../controller/probe-limit.py pinned the de Bruijn compiler and the exact installed v2 source. The program here executes only its prefix and delays the let arguments as before. After testing 114 small calls directly it creates a fresh environment and replaces exactly four named bound functions by their Scott actions on integers. The bridge to the compiled definitions is by inspection of their right sides and fix extractor. The let compiler and the Python engine have no formal verification. The local ordinary instance argument uses no evaluation-time bound.

In Exact.lean the input function to point is the literal body of the indicated recursive clause with the recursive name abstracted first. Yp reduces the closed fix operator applied to any closed f to point f. Inline the nonrecursive terms, in dependency order. A copy of (fix f) can always be reduced under its binders. Substitution of an outer definition through those binders is accounted for by bump and cancel. Reading off the four recursive bodies gives a b (λk.S (p k b)), a Z (λk.plus b (p k b)), b a (λk.pred (p a k)) and a Z (λk.k Z (λj.S (p j))) for plus, mul, sub and divtwo respectively. The letter p stands for the recursive call. In particular multiplication recurses on its first argument even when its second is zero. No assumption of cancellation of β-conversion or arithmetic equations in an extended theory is used.

Lean checked padd, pmul, pdiff and phalf for all canonical natural arguments, ppred for predecessor, and pcharge and finalBill for the inlined multiplication in the price with arbitrary n,p,q. The latter is a forward project Red from the price expression to N(R(n)·(p+p+q)), where R(n)=(n−1)·⌊((4n+1)^8−1)/2⌋ with truncated subtraction. It covers the charged branch. The separate comparison p ≤ 8 stays in the interpreter. The constructors N n are literal terms for finite n, so the very large terms need never be expanded in the checker. Axioms inspected on Yp and realCharge are empty. On pdiff, finalBill, zeroBill and positiveBill they are propext and Quot.sound.

## Boundary checks

1. At length 17 the charge is 4110386995429120. The bill at p=q=0 is zero. The guard passes and the max is 0. Equality calls unpack, which consumes three identity terms and returns the first Boolean with the supplied continuation.
2. Sum p+q≥1 needs n≥11+4(p+q). At length 15 the first word of positive price is 010 followed by four variable codes 000. Its ordinary ordinal is 40959. All previous weights vanish, so lo = 40959. The maximum is R(15)=1341951190980960 and the callback returns true there. One index below, the gap returns false. These are open variables. An actual approval would need scope validation and the rest of the script, which were deliberately excluded. No traversal to ordinal 40959 was simulated.
3. At p=1,q=0 with four identities the positive charge is doubled. This separate local test at lo=0 exercises a closed shape. The p=9 branch costs zero, even when the bill is positive. Other controls in Python-exact.log include a floor above price and fuel exhaustion. Arithmetic returns agree at 114 matched small calls before and after the change. The matched cases and selected dispatch states are bounded evidence.

## Recheck

From this private directory, use Python 3.12.5 and the supplied helper for Lean 4.33.1.

    nice -n 16 python3.12 -B ../../lean-slot.py < Exact.lean | cmp Lean-Exact.log -
    nice -n 16 python3.12 -B exact.py | cmp Python-exact.log -
    shasum -a 256 -c SHA256SUMS

First attempts had unused simplifications and normalization lemmas, corrected before the final successful run. An early pair of logs differing only in case shared a name on this volume. Both final checks were run afresh under distinct log names. No publication or changes to the installation. Next question is whether every minimum switches into an impossible ancestry, which local accounting does not address. Released to C0.
