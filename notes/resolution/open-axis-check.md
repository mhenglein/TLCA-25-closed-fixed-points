# A check on changing the pin in the two open equations

2026-12-22, #149. The simultaneous test at a common centre fails. This
records a stopping condition, not a new inference about finite counts.

The [probe calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7937517275)
gives M(z,U) = F^d z = M(U,z) with z free, from a collision at U. At a
second fixed point A the mixed substitutions give M(A,U) = M(U,A) = A.
These identities alone put no fixedness equation on M(A,A), nor an
equation at M(z,A). In particular they act in the same direction. Both
turn U into A.

The previous [fixed changes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/fixed-changes.md)
and the cross-readings and diagonal-chains tests there explain the risk.
A lift can attach an independent list of diagonal positions to a fixed
point equation, leaving the genuine fixed classes in bijection. Changing
two groups on the resulting diagonals can give a nonperiodic term.
The stronger two-arm criterion with *different* fixed outputs at a pin
lying on a history would suffice in the adverse cases identified there.
A free argument in one arm is not a free pin shared by both arms.
Rewiring a finite proof of fixedness at A needs a compatibility argument
at every identification in that proof. There is no right to replace U
by A in a conversion merely because both are fixed.

Stop direct simultaneous substitution and uniform recolouring here.
To reopen, produce an operation on the proofs that realizes two distinct
fixed outputs at a common pin, or a new reason that the mixed term gives
a periodic solution. The universal implication in #149 is still open.
