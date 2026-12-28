# Adversarial review of the two-input example

28 December 2026 · [Normal seeds](../../notes/commands28/zeros.md) · [Final installation](../../notes/commands28/restricted.md) · [Checks](../../notes/commands28/inert-replay.md)

The independent reviewer checked the projection argument, the changed input at a tail already in the image, the possibility of a mark covering a whole reduct, the nonuniformity of the bounds and the difference between all fixed values and the displayed family. The final InImage Lean input was separately replayed successfully with two Lake threads, one Lean thread and warnings as errors. Its SHA-256 was `e7bb20401d7128954be1b12bde256aa3dd33e164e2f3950a230ace158e5fcb1b`. The axiom report matched the expected inventory. See the [complete manifest](../../results/commands28/inert/checksums.tsv).

## Failed tests and corrections

1. Reusing the [constant first projection](../../notes/commands28/sections.md) fails. Every old value is then selected by its own constant program over the whole classifier image.
2. A first variation put a single Ω wrapper around the new first coordinate and left a general classifier term in the second coordinate. The single-input argument cannot justify changing both, and that second value may be an abstraction. Use zeros in **both** coordinates, with the original classifier in the second under an Ω. The simultaneous proof permits changing both occurrences independently.
3. A preliminary alternative made the first comparison accept a fixed frame or a pair with a tail that is itself a pair. That would make the first projection constant on all tails that are classifier outputs. The final test compares R(h x) with R x instead. Its value at a frame whose first coordinate is old-fixed is the first marker exactly when the tail is the full marker. This works even for a tail already in the image.
4. An inert term can have redexes. Treating every zero like rigid Ω would invalidate the replay. The relation permits independent reductions inside the two replacements and is stable under capture-free substitution. A mark covering the whole comparison is excluded only when the old marked value differs from the seed. In the first theorem one class may need to be discarded. For the actual Ω-wrapped marker no discard is necessary.
5. The initial reviewer read the possibility of excluding every image-section as open. In fact there is always a global section by [self-application](../../notes/commands28/Selector.md). Here even s w = Y (L w) works for any ordinary fixed-point combinator Y. This shows directly that the displayed Xᵢ cannot exhaust all u-fixed classes. The reviewer's objection to such an exhaustion is correct. What is exhaustive is the correspondence between the two full fixed sets. A separated infinite subset suffices for the count.

## Limits

The bound depends on the chosen common reduct and original term. There is no single bound asserted for all programs or all indices. The family of pairs using a prescribed first coordinate can vary with that coordinate. The last part of [the proof](../../notes/commands28/restricted.md) also explains how to fix the very same two test parameters for the whole family. The proof does not show a loss of fixed classes.
