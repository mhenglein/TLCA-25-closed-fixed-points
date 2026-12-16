# Review of simultaneous changes on fixed inputs

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783844382) · [Argument](../notes/fixed-changes.md) · Base b701351d24f1d090a4f8a71a10d1025dbfaafbf7 on codex/tlca-25-20261214.

**Status.** Ordinary proof of an infinite example. The obstruction applies to all the tested operations, including choices made at different common reducts. No table rule here assumes finite count. The count above one in pure β is open. Two focused Lean runs checked the forward compiler and decoder calculations below. No full formal build.

## Independent checks and changes

* For the [first proposal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7784004534) independent checks confirmed restoration of the literal calls and pointed out the difference between a single source for both marked input groups and two separate histories. The two arms of a fork can use distinct tags. At two occurrences of the same input in **one** reduction their separate origins persist even with the same tag. A common successor of U and X alone proves nothing since X itself suffices. The three prescribed corners retain the two separate changes.
* Extending from two prints to arbitrary closed tags defeats a test just counting literal seeds. An entire redex can hide in a tag even at a finished endpoint. The repairs are (1) for independent fillings and a finite cut using closed z. An independent review of §1 also proposed cutting directly at U in the second exclusion. The two-binder packed call has the same substitution property even though its third tag is in the code field. The old route always retains a single updated terminal. A full development of a call with a reducible tag also develops that tag, not a recursively created seed. The equality of all ordinary tags comes from the printed links. We did not assume constancy before constructing those links.
* A separate check sharpened the indicator in §2 to the ordered word and supplied the three-variable example. At one layer read the **β-classes of the whole payloads**. Recurse only after padding to equal heights. Dropping an interior default is a word operation. It need not be a β-contraction. After the first comparison with a periodic answer there is at most one surviving payload, so induction on the height is legitimate. This treats arbitrary periodic targets and arbitrary fixed leaves.
* For §3 the reading on tails must ignore trailing defaults and propagate failures. Otherwise the last expansion need not preserve it. The direct gluing construction needs infinitely late occurrences of each required constant. A first attempted separation using two axes overlooked that [C012](../research/claims/C012.md) can already interpolate on those axes. The four tests instead force incompatible orders.
* The initial proposal for §4 used one projection leaving a selected nondefault seed. That would need enough rows to test the total number of projections. An independent check pointed out the failure on just the two axes. Formula (2) only prescribes the sum of contributions on the available rows. Both the previously named family with normal tags and the unrestricted X(t) extension were checked independently. Counting colours requires the stated normality restriction. A naked label test cannot be iterated by assuming that every intermediate entry is again a label. The lexicographic coordinate prevents an intermediate class entering the finished forests unnoticed, including with negative scores.
* A separate proof check supplied the join of §5. In the left history one reads the G call at V using a backwards history, and in the right one reads the D call at W. The **unchanged** readings are at W and V, respectively. A single history of V alone need not provide a closed map fixing W. The finite-depth sufficient condition makes that extra requirement explicit. We do not have it for a general second fixed class.

## Finite tests

Run `python3.12 -B experiments/fixed-changes/trace.py | diff - results/fixed-changes/check.json` at the root. [Source](../experiments/fixed-changes/trace.py) and [result](../results/fixed-changes/check.json). Python 3.12.4 and 3.13.13 gave the same output. No random inputs.

1. With a literal identity code, check two consecutive openings with different left, right and outer tags. Include Ω and nested ordinary and packed calls. Use the packed call and d = 0 through 4, with zero a control outside the positive arities. Every one of 512 contractions is checked both by de Bruijn substitution and [independent fresh names](../experiments/fixed-descent/control.py) using the [existing driver](../experiments/regular-separation/probe.py). A segment not reaching its declared stop within the head limit of 24 raises an error.
2. Enumerate all 34,491 ordered trees on three colours with one to six nodes. Check folding by back deletion and front promotion against direct word length. Check both elementary expansions on each. This only tests finite trees with common default U.
3. The four-row check uses at most two children in each φ, so a sole surviving item folds by the indicated laws. It only compares the required sufficient equations. Each argument contributes in exactly two rows. Total length ten forces five positions. Exhaustively rejecting the 243 words of that length checks the final combinatorics.

The tests do not construct the self-referential printer or prove the cofinality and separation arguments.

SHA-256

```
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
c42a01347d78235d1b83f4e070390af04e2a32452e5ce3098a6d80f6be6a31b7  experiments/fixed-changes/trace.py
863b26e950506beb23ffa643bfeaecd501b62d0d7c942734b86ef3990c9f14f5  results/fixed-changes/check.json
```

## Lean stdin

From the formal directory run each block separately with `lake env lean --stdin`, pinned Lean 4.33.1, LEAN_NUM_THREADS=1. The three final axiom reports gave propext and Quot.sound. We require actual forward reductions of the literal [programs](../formal/FrontierResearch/Generator.lean#L81), since a change of spelling by arbitrary conversion could lose the tracked calls.

The first block checks the ordinary one-argument normal tags, including restoration from normal code. General printing uses the same final two library lemmas directly on each output term.

```lean
import FrontierResearch.Probes
import FrontierResearch.Generator
namespace FrontierResearch.FixedChanges
open T Factor BohmSeed Probes Generator
local infixl:70 " ·ₗ " => T.app

theorem literal (F : Closed) (i : Nat) :
    Red (sol F i) (F ·ₗ sol F i) :=
  (Red.app (Red.app (loopRed (compile F) i) .refl) .refl).trans
    (readPackRed F (sol F i))

theorem print (F : Closed) (i : Nat) :
    Red (dataTerm (compile (sol F i)) ·ₗ J ·ₗ S ·ₗ K ·ₗ I) (sol F i) :=
  (decodeRed _).trans (compileRed _)
#print axioms literal
#print axioms print
end FrontierResearch.FixedChanges
```

The first packed decoder calculation failed at substitutions under the four code binders. Commuting substitution with weakening and reducing the renaming of the fold corrects the proof. This check requires literal reduction at **all** closed F,t,z.

```lean
import FrontierResearch.Generator
namespace FrontierResearch.FixedChanges
open T Factor Generator
local infixl:70 " ·ₗ " => T.app

def packet (F t : Closed) : Closed :=
  lam (var none ·ₗ dataTerm (compile F) ·ₗ ren some t)
def reader : Closed :=
  lam (lam (var none ·ₗ lam (lam (var (some none) ·ₗ J ·ₗ S ·ₗ K ·ₗ I
    ·ₗ var (some (some (some none)))))))

theorem packed (F t z : Closed) :
    Red (pack z ·ₗ reader ·ₗ packet F t) (F ·ₗ z) := by
  unfold pack reader packet
  apply Red.trans (Red.app fire .refl)
  rw [sub, cancel]
  apply Red.trans (Red.app fire .refl)
  have shift {A B : Type} (s : A → T B) (m : T A) :
      sub (up s) (ren some m) = ren some (sub s m) := by
    rw [subRen, renSub]; rfl
  simp only [sub, up, plug, ren, S, K, J, I]
  apply Red.trans fire
  simp only [sub, up, plug, shift, cancel, ren]
  apply Red.trans fire
  simp only [sub, subFold, cancel, dataTerm, up, ren, plug]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, up, shift, cancel, ren, plug]
  apply Red.trans fire
  simp only [sub, up, cancel, ren]
  simp only [renFold, subFold, ren, sub, up, plug]
  exact .app ((decodeRed _).trans (compileRed F)) .refl
#print axioms packed
end FrontierResearch.FixedChanges
```
