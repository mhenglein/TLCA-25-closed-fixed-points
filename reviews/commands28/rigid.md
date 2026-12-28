# Can the two commands be selected by a normal tag?

28 December 2026 · Independent attack on [C027](../../research/claims/C027.md) · [Lean evidence](../../notes/commands28/Obs.md)

## First verdict and plan

An operator with exactly two fixed points A and B supplies no known separator on live inputs. Test the weakest normal branch that would let one dispatch to the desired rows. Prove coverage for every input, including a non-pair, then try to contradict the finite-view theorem. Check products, exchanges, certificates, injective lifts and common contexts before handing back an unresolved nonnormal case.

## Exact conditional construction

Write K = λa b.a, I = λa.a and f = K I. Suppose S(F) = {A,B} with A ≠ B. Assume P A = K and P B = f in β. Using Church pairs and projections L,R put

    A′ = ⟨K,A⟩,       B′ = ⟨f,B⟩,
    H X = ⟨P(R X),F(R X)⟩,        Q X = (L X) H (λy.B′).

If H X = X, projection forces F(R X) = R X. The assumption about S(F) gives the two possibilities for R X. Substitution in the entire fixed equation gives X = A′ or X = B′. Both are indeed fixed. Also Q A′ = H, and Q B′ is constant at B′. These are precisely the two [rows](../../notes/commands28/two.md). Their commands are distinct by projection and the distinct normal forms λa b.a and λa b.b.

## Refutation

The first projection distinguishes the two fixed values of H on a finite observation, contradicting [C004](../../research/claims/C004.md). One can cut out H entirely. If a closed context P takes a recurrent value at A, its image at B must agree. Otherwise [Contexts.recurrentImage](../../formal/FrontierResearch/Contexts.lean) would give infinitely many fixed points of F. K is normal, hence recurrent. The recorded Lean check proves the conditional row construction and this direct contradiction, including distinctness of K and f. In fact only one of the outputs of the separating context needs to be recurrent.

## Other attempts and limits

1. Applying F any positive number of times to A,B fixes them. Copying these values into a pair preserves the distinction, but it does not turn it into a readable bit. A fixed normal field gives the same answer on both.
2. Adding S with S A = B and S B = A is an extra premise. Compositions involving that swap still cannot produce a normal branch. [C028](../../research/claims/C028.md) uses additional hypotheses.
3. With A,B already given and distinct, a promised proof of fixedness *can* be classified on syntax. Dovetail the searches for equality with A and B. One must finish and both cannot finish. This gives no live P. A proposed list assignment used to construct the very A,B in question must also justify its own consistency. Opposite links at equivalent inputs identify their outputs.
4. [C010](../../research/claims/C010.md) preserves the two-class count by an injection with a projection back. The normal branch remains impossible on that row. The individual rows in [A105](../../notes/joint-images.md) are infinite even when their intersection has two elements.
5. The same restriction applies to any common closed context, including a composition of encodings. Giving A and B distinct outer normal tags in a finite row would contradict C004 applied to that row.

Freeze these normal branch attempts. The original C027 problem still allows different rows at two commands that cannot be told apart by any finite observation. This argument supplies no construction or contradiction for that case.

## Original check

From formal, with D an external directory and Tagged extracted as tagged_rows.lean, the independent run was

```sh
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < "$D/tagged_rows.lean"
```

Exit 0. Output empty. SHA-256 `bb68a27f4ad7a010d5749a9ba9ec94ac64695ec2eba276f0e7573fb59a8d5258`. [The replay](../../experiments/commands28/replay.py) includes this exact check and the extensions.
