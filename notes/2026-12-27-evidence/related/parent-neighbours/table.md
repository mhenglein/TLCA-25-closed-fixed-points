### A candidate with one fixed class and every finite recovery depth

Local follow-up to [recovery at a fresh name](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8068490352), session coordinator, main `92aeb8577f55bb3d632ef7b443324027f44b1d02`. The [delayed-height installation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8067994980) is a separate example. The comparison below is an ordinary proof draft awaiting review. No new path or branch claim here.

For closed terms X,Y let d(X,Y) be the least n with X →* C[Y] and C[z] =β Fⁿ(z) on a fresh z. The current draft gives a **unique** closed fixed class in which d is finite for each ordered pair. For every fixed choice of Y in that class, d(X,Y) takes every natural value.

Use a list linking a default to every certified fixed xᵢ after i more applications of F. A live table in both generators can be expanded before doing a lookup. To make a field Hₖ with a guaranteed lower bound, prepare only the first k entries of the table. Each is reduced to a common reduct with Rₖ, the preceding depth k reading. Remaining entries carry at least k iterations of Hₖ₋₁. Unfinished prints are tested by projecting a free path to the answer over the proposed reading. With V a normal-half call, a(X) = d(X,V), R₀ = V and Rₖ₊₁ = Hₖ(Rₖ), the proposed inequality is

    a(Hₖ(X)) ≥ 1 + min(k,a(X)).

Each Hₖ(z) is itself an open reduct of the original field. Thus a(Rₖ) = k. For arbitrary Y start Z₀ = Y and set Zₖ₊₁ = Hₖ(Zₖ). Then d(Zₖ,Y) ≥ k − d(Y,V), and the previous value can rise by at most one. A front opposite a back at a literal entry for Y gives d(V,Y) finite. The calculation does not use a finite nonunique example.

Private Python checks passed 30 lookups and six iteration depths. A temporary Lean check passed for the induction **assuming** the old-or-print alternative and the prepared-prefix joins. The interpretation on actual lambda terms, coverage and free projection at the designated site need independent review. I will reserve separate files after the common delivery proof lands. No change to the approved question, formal library or publication status.
