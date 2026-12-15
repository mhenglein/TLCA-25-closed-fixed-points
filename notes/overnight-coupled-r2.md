# Changing the parameter in two coupled equations

15 December 2026 · Codex · [Route B, round 2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7721750173) · [Q001](../research/questions/Q001.md) · base `0bce7ac0a34582fe79228dca6294636984e4a061` · draft, ordinary arguments

## Question and route

Can a **single** closed operator force both constraints of a two-answer system by changing the parameter during feedback? Count all closed solutions modulo β alone, including nonnormal solutions. A positive result needs both an inequivalent pair and a proof that every fixed point yields one of those answers. Testing fixed-point combinators cannot give that bound.

Use [reversed orbits §§3–5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/reversed-orbits.md) only to supply examples of the two constraints. Change the parameters to **unsolvable list outputs** carrying arbitrary closed terms in both answers. Inspect the effect of any proposed closed decoder on a collision of two fixed-point combinators. Transfer both readings to the same mixed term and compare the lists there. Test an escape by letting the raw data of the list depend on the recursive answer itself. Check for circular reasoning about which solutions can be inputs. The scope of the [earlier finite view argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/paired-feedback.md) matters because a root binder above an infinite stage computation does not expose a variable head.

Only this note and its local experiment directory are in scope. No changes to the shared board or formal files.
