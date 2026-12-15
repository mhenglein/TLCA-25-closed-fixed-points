# Review of the one-sided power test

15 December 2026 · [Argument](../notes/periodic-retraction.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753261540) · Base `f327bee5152d54168b59bcca156d32b1bd212fb5`

**Review.** An independent check of the multiplicity argument confirmed the lifting of a newly made marker and the exact product at inert substitutions. The proof uses a count at each finite stage, so it remains informative even when the supremum is infinite. Two independent attempts to dispense with the growth condition could not exclude arbitrarily late competing weak head stops. In particular an input marker may still be forming inside a term that can supply a binder. The last section now specifies the common budget on unboundedly many tests needed for the finite menu statement. A single sufficiently large marker gives (2) on its own.

A separate reading checked H against P P at a free variable and the descent through J. Another checked the written proof, including (4) for arbitrary labels. No descent in the size of an argument after unfolding is asserted. It is the common reduct which strictly decreases. The pending operator in Cₜ(a) separates the cases independently of a. The other side of the upper bound may reduce the label and the pending operator simultaneously. Width one in the experiment checks the count-one case, where counting alone fails to give a lower bound.

**Lean question.** Does complete development commute with a simultaneous substitution if no value of the substitution is syntactically a binder? Tested on Lean 4.33.1 with one thread, in `formal/` by `lake env lean --stdin`. Import [Development](../formal/FrontierResearch/FastestPoint/Development.lean) and use the project's [substitution](../formal/FrontierResearch.lean#L20). In namespace FrontierResearch.PowerTest the successful declarations included

    def NoBinder (m : T A) : Prop := ∀ x, m ≠ lam x
    theorem lifted (s : A → T B) (h : ∀ x, NoBinder (s x)) :
        ∀ x, NoBinder (up s x)
    theorem inert (m : T A) (s : A → T B) (h : ∀ x, NoBinder (s x)) :
        dev (sub s m) = sub (fun x => dev (s x)) (dev m)

The proof is by structural induction on m, generalizing the target variable type. Use lifted and devRen at a binder. For an application split on the left child. Split the variable case further on the value of s, using h to exclude a binder. Use contractSub at an existing redex. The final axiom check for inert gave propext and Quot.sound. Only one round was checked. The iterated argument needs the hypothesis again at each round. No library or full theorem formalization.

**Experiments.** Run `python3.12 -B experiments/periodic-retraction/trace.py` with Python 3.12.4. [Script](../experiments/periodic-retraction/trace.py) SHA-256 `416531d5d11fa6720576f972f76e61a6214c9696bd89960ecad2dfbbd5a077d6`, [fixture](../results/periodic-retraction/trace.json) `f8eb8f90e815847caa4d14bac78754a11baf2629b32bd8c0207042fcd623a4f5`, [named contraction](../experiments/fixed-descent/control.py) `1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f`.

The program stores identical subtrees once. It computes the actual developments by simultaneous de Bruijn substitution, counting with multiplicities. It compares syntax against the predicted iterates at 23 pairs of endpoints. The four triples (number of recursive calls in L, arguments of Ω, last round) are (2,2,6), (3,2,5), (4,3,4), (3,1,4), starting at zero. The fixture records round, occurrences of Ω I after filling the free input of the developed F, and occurrences in the developed W(Ω I). At round three in the stated example the last two numbers are 512 and 262144. Named substitution replays the two initial unfoldings at each setting. These deterministic checks test the formulas on those inputs only. Liveness, costs, unbounded growth, injection and all other claims are ordinary proofs.
