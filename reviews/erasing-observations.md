# Review of erasing observations

15 December 2026 · [Argument](../notes/erasing-observations.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7745694516) · Local base `98de43c2dd9a971c9cb0ed1ec95e203e2c0ef00a`. Exact local commit and clean reproduction on #149.

## Proof checks

* Independent review of the stack and graph proofs confirmed the need to save enclosing substitutions on absorbed arguments. In the stack witness it would be wrong to substitute for z throughout the term. Instead rename the free occurrences in the operands beforehand, replay, then close the extra names. For the graph, a successful path of length m already repeats a vertex and gives arbitrarily long successful lengths. Monotonicity gives every shorter length. This agrees with the decreasing-set proof including the empty case.
* The same review supplied the extension to a finite image using A137. Another reading checked (2), the preorder and the two open axes. It caught an implicit convention in (2), now explicit. T has no free input outside the placeholders. Without this condition m = 0 would admit the counterexample in §4. The same seed family is used to get U on both axes and for independent fillings. A137 supplies both the replay at a large normal tag and the separate filling rule. The new inference in §3 is the open contradiction at p+D with just this one finite predecessor requirement.
* Independent challenge to §§4–5 verified the shift laws, including at varying arguments, and suggested the pairwise condition on selected positions. A second check confirmed the quantifier on **every** pair. The new count argument needs just one smaller comparison with another row in the selected set. It does not require that the next row be known in advance or that the same fixed tuple witness need in all rows.
* Why positions matter was tested as follows. Put R(a,b) = D D a b with D = λd a b.d d b a and take T solving T = λs.R(s T T,s T T) by self-application. Then T solves X = λs.R(s X T,s T X). R(a,b) advances to R(b,a). Swapping on just one side at T can match each designated X with a literal T at the corresponding position. Thus just one protected use somewhere at each occurrence does not give the claimed alignment by tracing. This does not disprove infinitude in a wider class.
* A further check at one solution with a finite tree of closed zeros uses only the display, open omission and cycle conclusions of the cited arguments. No normal-form premise on the leaves is needed. A single binder with a dependent zero leaf is a counterexample to deducing the bound from the tree alone. It does not refute the bound under finite count.

## Checks and scope

The Lean question was whether specializing opposite variables to obtain closed results yields **one open reduct** on which all substitutions are literally identical. A Lean 4.33.1 stdin check in formal/ with the specified ELAN_HOME, its bin prepended to PATH and LEAN_NUM_THREADS=1 used `lake env lean --stdin`. It imported FrontierResearch.Recurrence. The successful statement in namespace TwoAxes was

    theorem fixedReduct {m n p : T Bool} {X Y : Closed}
        (left : Mask false m n) (right : Mask true m p)
        (a : Beta n (closedIn X)) (b : Beta p (closedIn Y)) :
        ∃ r, Red m r ∧ ∀ (s t : Bool → T Bool), sub s r = sub t r := by
      obtain ⟨_,r,_,u⟩ := pullClosed left a
      obtain ⟨_,d,_,w⟩ := pullClosed right b
      obtain ⟨_,v,z⟩ := r.confluent d
      obtain ⟨P,h⟩ := pushClosed u v
      obtain ⟨Q,k⟩ := pushClosed w z
      refine ⟨_, r.trans v, ?_⟩
      intro s t
      exact fillUnique (s := s) (t := t) P Q h k (by decide)
        (fun x => nomatch x) (fun x => nomatch x) (fun x => nomatch x)

Here T Bool has two possible free variables. The masks come from specializing one of them. The last equation is syntactic equality at arbitrary substitutions, including the identity and swap. `#print axioms fixedReduct` reported propext and Quot.sound. This is the only new Lean probe. All other reasoning in the note is ordinary. No new formal sources, library build, PDF or kernel replay.

Run `python3.12 -B experiments/erasing-observations/trace.py` from the project root. Python 3.12.4, deterministic, no random seed. The [trace](../experiments/erasing-observations/trace.py) compares with a [fixture](../results/erasing-observations/trace.json). For j from 0 through 8 and five inputs including a free variable there are 45 joins. There are four tagged fixed unfoldings. Together 237 contractions are checked by de Bruijn and fresh-name substitution. These tests supply equality witnesses only. Distinctness uses the size descent.

For 531 directed graphs on zero through three vertices we checked each initial set of live vertices. Of these 1,845 were compatible with monotonicity, 2,320 were rejected. At 14,537 compatible choices including an observer subset we compared iteration against transitive closure and reachability of an initially live cycle. The longest strict decreases were respectively 0,1,2,3. This does not establish that all graphs can occur, or give a cutoff on arbitrary terms.

SHA-256 for script, fixture, experiments/regular-separation/probe.py and experiments/fixed-descent/control.py in order

    6e62d2a4df6e0b704a6b61068bcd655bcc069ed9662da5713874dc9e14d19054
    5e38902d5e997fcaadf82fe9db10be7a6758f1937c6f186b240bb83a005d4580
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f

The [unrestricted problem](../research/questions/Q001.md) remains open.
