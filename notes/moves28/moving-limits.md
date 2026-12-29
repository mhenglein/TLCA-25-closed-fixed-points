# Which quantifiers survive a change of program?

29 December 2026 · [Proof](moving-depth.md) · [Reviews](../../reviews/moves28/moving.md) · [Replay](moving-replay.md)

## Two different uses of finiteness

A finite total for F would force every closed R(t) to equal z. The proof of the depth bound does not require this. It uses only that A has no abstraction reduct, that h is a selector on closed inputs, and the actual syntax of the tag, list and powers. No closed value or even the existence of an open axis was needed to show that R on a free input has no closed reduct. Thus an inference from the hypothetical equalities at all closed t to open equality would lose precisely the information used in the proof.

Finiteness enters when comparing the entire closed actions and identifying the possible fixed centre. The [separate alternative](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8178867450) would then apply at each specified guarded call for each Dⱼ. A finite total for F transfers to each of those programs by the [bijection and pointwise equality](moving-depth.md). Conditional on that alternative, each call must equal z, and any accompanying pair of open equations needs at least j+2 layers on each side.

This conditional statement concerns a sequence of **different** finite programs. No two-axis proof for D₀ has been shown to hold unchanged for Dⱼ. Nor does an upper bound computed from Dⱼ have to be independent of j. Writing an infinite string of copies of H around a term would not give the required finite syntax. Making a term wait for a proof before choosing j would also need a fixed-count argument during endless waiting.

## The exact escape in the descent

At j = 0 the left old value after one step is x. The other side can give a raw call, but that still retains x, as do the other choices. This contradicts the required reduct of A. After two steps the first old value is already D₀ x. A raw call on the opposite side can itself open to a list with the **original constant z** as one of its prints. The argument for a surviving name no longer applies to every endpoint. At A = z the specialization test also permits that exit. The failed extension `Shifted4Plus` illustrates the missing hypothesis.

## Diagnostic on the original proposal

The [small grammar test](../../results/moves28/moving/MovingBreak-archive.json) tried simply replacing the base of the [earlier merge](axes.md). Its retained loop executes levels 0 and 1, despite the broader initial docstring. It counts 228 entries including the six atoms twice. In this grammar an output with base Rx on the first substitution and base Ry on the second cannot arise by either root rule. No composite can become a bare atom by the rules. The only possible base giving Rx in the first substitution is the atom Rx itself. It gives the constant z in the other one. This argument also rules out merely nesting more expressions of that grammar. It has no force against using other constructors, an expression that computes the two required bases, or later powers. The larger interrupted search does not independently establish a negative result.

The [next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8180012540) tries to interpolate the moving parameters and the two old slots separately at the first power left open by the bound. A solution must specify what is known on free arguments.
