# Checking the occurrence and return tests

16 December 2026 · [Argument](../notes/masked-returns.md) · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7766428286)

Base 2ec44f81fa3331d3efd6de0d020d4a7bd8f9f7e9. The ordinary argument relies on the earlier manuscript for the printer, separation proof with the §95 test and exact generator behavior. This is an additional instruction for that family of programs. It does not establish an upper bound of two.

## Adversarial review

* A single hole in a duplicated argument cannot be instantiated by two different values using ordinary substitution. The added certificate uses preservation of finite observations with independently filled sites and union of masks on the same term. Two independent readings checked the distinction and the extra rule. No claim about literal membership in the previous certificate format is needed.
* The earlier sketch stated label form up to β. The proof uses forward reducts with actual witnesses as in §4 of the source. This avoids any reliance on the syntactic shape of expansions. The chosen representatives of labels include their initial protected syntax. The installed names are kept fresh.
* The simultaneous exposure and parallel-step argument were independently checked. An unbounded sequence of contractions need not preserve the last-origin property. A separate reader produced another example by duplicating a function returning a pair and taking different projections. In the written example every possible source reaching an ancestor of the first label also reaches the final pair or its second copy of that field constructor. The erased copy explains why this is only a failure at the given endpoint.
* The finite union and infinite-route arguments were independently checked for arbitrary later joins. All arms must be refined with bits retained before matching old wrappers. Fresh names can be aligned or removed by continuing to a closed common reduct. The two starting bits need the same split. The path evades earlier states in **that tree**, with no assertion that one choice works simultaneously for every tree.
* The open-term consequence uses substitutions on the other external names whose images omit z. Otherwise the join could contain z from an unmarked source. A further check covered application of the marked label, erasure and the corresponding open join. For the last extension the added z occurrences are all inside D at the earlier label site and are covered by that site's root bit on the common reduct.

## Controls

Run from this checkout with Python 3.12.4, no additional packages or seeds.

```sh
python3.12 experiments/masked-returns/trace.py | diff - results/masked-returns/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,labelled-cut/trace,masked-returns/trace}.py results/masked-returns/check.json
```

The [script](../experiments/masked-returns/trace.py) enumerates all de Bruijn terms of sizes 1 to 8 inclusive with one available free variable. Each node has size one. For every nonempty subset of the original redexes take precisely those steps, innermost first. At each last number the shapes of all its copies must coincide modulo renaming free variables and its bit must have no other destinations. The [output](../results/masked-returns/check.json) gives 2,411 terms, 1,596 parallel choices, 1,721 ordinary contractions and 46 parallel choices with repeated last numbers. This is a small exhaustive test, not a proof beyond the bound.

For the two-stage example use small stand-ins L(x) = λa.a x and the entries Ω and K. Nine steps check duplication, different instantiations and the final projection. All 13 source numbers reaching the first label or an ancestor also reach the route to the surviving label. An initial fixture addressed the entire first pair instead of its application to snd. Correcting the address gave the recorded result. The test uses the ordered histories from the [cut control](../experiments/labelled-cut/trace.py) and checks the ordinary contractions on indices and by fresh-name substitution. It does not implement the self-referential printer.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  labelled-cut/trace.py
3e69f3a56a9f07047fb0750168c238574ed806886f8f7bc047940d94122b06d5  masked-returns/trace.py
b37bf850a5febfce9f014dd8f116b8123f52a045b069b4773b0141219d4a5cca  check.json
```

## Focused Lean check

Does failure of simultaneous coverage give one bit failing at **every** later common endpoint? Use the reflexive transitive labelled relation with join and take ok i b to mean that reported right arms cover the descendants of bit i at b. Postcomposition preserves this predicate. Witness lists at the same endpoint can be combined by union. Under the stated assumptions Lean 4.33.1 checked the abstract quantifier step below via `LEAN_NUM_THREADS=1 lake env lean --stdin` in `formal/`, with propext, Classical.choice and Quot.sound. No judgement on the λ-calculus hypotheses or the full printer is inferred from this check.

```lean
import Std
theorem persistentBit {A I : Type} (R : A → A → Prop)
    (refl : ∀ a, R a a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (join : ∀ {a b c}, R a b → R a c → ∃ d, R b d ∧ R c d)
    (ok : I → A → Prop)
    (stable : ∀ {i a b}, R a b → ok i a → ok i b)
    (a : A) (bits : List I)
    (fail : ¬ ∃ b, R a b ∧ ∀ i ∈ bits, ok i b) :
    ∃ i ∈ bits, ∀ b, R a b → ¬ ok i b := by
  classical
  by_cases h : ∃ i ∈ bits, ∀ b, R a b → ¬ ok i b
  · exact h
  exfalso
  apply fail
  clear fail
  induction bits with
  | nil => exact ⟨a, refl a, by simp⟩
  | cons i is ih =>
    obtain ⟨b, ab, hb⟩ := ih (fun ⟨j, hj, hj'⟩ =>
      h ⟨j, List.mem_cons_of_mem i hj, hj'⟩)
    have hi : ∃ c, R a c ∧ ok i c := by
      by_cases k : ∃ c, R a c ∧ ok i c
      · exact k
      · exact False.elim (h ⟨i, by simp, fun c p q => k ⟨c,p,q⟩⟩)
    obtain ⟨c, ac, hc⟩ := hi
    obtain ⟨d,bd,cd⟩ := join ab ac
    refine ⟨d, trans ab bd, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with e | hj
    · subst j
      exact stable cd hc
    · exact stable bd (hb j hj)
#print axioms persistentBit
```
