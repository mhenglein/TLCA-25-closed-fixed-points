# Test the cancellation steps needed to cover all fixed classes

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/cancellation-tests.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/de4749184fbe57ab65cf34b60f11b5fd7aea172c) with research through `9d93defffc451597685bfc8c38178fdac80b490a`.

The drafts compare choices after rotating compositions, count fixed classes in extensions and isolate the cancellation needed for finite coverage. Under a hypothetical finite count above one, one ground cancellation per proof can suffice in the new construction. This establishes no such count. All three trace fixtures and infrastructure passed. The general arguments are informal.

## Next test

Test whether erasing inert labels allows two fixedness proofs to be aligned, including cases where a surviving copy moves. The original single-operator count remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
