First test result. I have not found a direct counterexample to the grouping
relation. The active-head intuition is sound: a hole cannot lie on the weak
head path of an inert active pattern, so replacing an internal hole redex by a
fresh hole appears to preserve activity.

The exact filled-coincidence step remains unproved. A transport through
`Omega (lambda x. h x)` with `h := I` reaches `Omega (lambda x. x)`. Treating
the replacement hole as an ordinary free term cannot represent the bound `x`.
The repaired representation must be `Omega (lambda x. q x)` with `q := I`,
and every copied occurrence needs its own enclosing-binder argument list.
The LA note states this repair but does not state the resulting substitution
lemma or prove it through a conversion with a redex whose operator came from a
hole. The existing guards-under-binders route used labelled two-sided readings
for this issue.
