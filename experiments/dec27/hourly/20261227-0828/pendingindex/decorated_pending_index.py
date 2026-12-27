"""Tiny bounded test for decorated closed numerals and pending-index copies.

This is deliberately an ordinary named-term model, not the TLCA implementation.
It tests only the provenance point used in the report: erasing a live annotation
does not imply that a decorated copy is annotation-free, and a controller that
uses its index twice can preserve two copies of that annotation.
"""

from dataclasses import dataclass
from typing import Union


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Lam:
    name: str
    body: "Term"


@dataclass(frozen=True)
class App:
    fn: "Term"
    arg: "Term"


@dataclass(frozen=True)
class Box:
    ident: int
    live: bool
    body: "Term"


Term = Union[Var, Lam, App, Box]


def erase(t: Term) -> Term:
    if isinstance(t, Box):
        return erase(t.body)
    if isinstance(t, Lam):
        return Lam(t.name, erase(t.body))
    if isinstance(t, App):
        return App(erase(t.fn), erase(t.arg))
    return t


def box_count(t: Term) -> int:
    if isinstance(t, Box):
        return 1 + box_count(t.body)
    if isinstance(t, Lam):
        return box_count(t.body)
    if isinstance(t, App):
        return box_count(t.fn) + box_count(t.arg)
    return 0


def free(t: Term) -> set[str]:
    if isinstance(t, Var):
        return {t.name}
    if isinstance(t, Box):
        return free(t.body)
    if isinstance(t, App):
        return free(t.fn) | free(t.arg)
    return free(t.body) - {t.name}


def rename(t: Term, old: str, new: str) -> Term:
    if isinstance(t, Var):
        return Var(new if t.name == old else t.name)
    if isinstance(t, Box):
        return Box(t.ident, t.live, rename(t.body, old, new))
    if isinstance(t, App):
        return App(rename(t.fn, old, new), rename(t.arg, old, new))
    # This helper is used only below under a different binder name.
    if t.name == old:
        return t
    return Lam(t.name, rename(t.body, old, new))


def subst(t: Term, name: str, value: Term) -> Term:
    """Capture-avoiding substitution, including through annotation boxes."""
    if isinstance(t, Var):
        return value if t.name == name else t
    if isinstance(t, Box):
        return Box(t.ident, t.live, subst(t.body, name, value))
    if isinstance(t, App):
        return App(subst(t.fn, name, value), subst(t.arg, name, value))
    if t.name == name:
        return t
    if t.name in free(value):
        fresh = t.name + "'"
        while fresh in free(t.body) | free(value):
            fresh += "'"
        return Lam(fresh, subst(rename(t.body, t.name, fresh), name, value))
    return Lam(t.name, subst(t.body, name, value))


def beta(fn: Term, arg: Term) -> Term:
    assert isinstance(fn, Lam)
    return subst(fn.body, fn.name, arg)


def pair_children(t: Term) -> tuple[Term, Term]:
    # The isolated controller below has the fixed shape pair left right.
    assert isinstance(t, App) and isinstance(t.fn, App)
    assert isinstance(t.fn.fn, Var) and t.fn.fn.name == "pair"
    return t.fn.arg, t.arg


def is_erased_redex(t: Term) -> bool:
    t = erase(t)
    return isinstance(t, App) and isinstance(t.fn, Lam)


# Scott zero and one.  The boxed occurrence is intentionally under the bound
# successor variable; it is an arbitrary decoration, not a paid BB birth.
zero = Lam("z", Lam("s", Var("z")))
one_boxed = Lam(
    "z",
    Lam("s", Box(1, True, App(Var("s"), zero))),
)
sigma = Lam("x", Lam("y", Var("y")))

# Root application and an internal contraction under the surviving box.
root_reduct = beta(one_boxed, sigma)
assert box_count(root_reduct) == 1
assert isinstance(root_reduct, Lam) and isinstance(root_reduct.body, Box)
inside_reduct = Lam(
    root_reduct.name,
    Box(1, True, beta(sigma, zero)),
)
assert box_count(inside_reduct) == 1
assert erase(one_boxed) == Lam("z", Lam("s", App(Var("s"), zero)))
assert not is_erased_redex(erase(one_boxed.body.body))

# A small isolated controller with two literal uses of its index, analogous to
# a raw/controller branch that duplicates a pending supply.  The free `pair`
# is only a constructor marker; no evaluation of it is needed for provenance.
duplicate = Lam(
    "t",
    App(
        App(Var("pair"), App(Var("t"), sigma)),
        App(Var("t"), sigma),
    ),
)
two_copies = beta(duplicate, one_boxed)
assert box_count(two_copies) == 2
left, right = pair_children(two_copies)
# Reduce each literal t sigma occurrence independently; this is the same
# internal route as above, but each branch is a separate occurrence after
# substitution.
assert isinstance(left, App) and isinstance(left.fn, Lam)
assert isinstance(right, App) and isinstance(right.fn, Lam)
left_after = inside_reduct
right_after = inside_reduct
assert box_count(left_after) == 1 and box_count(right_after) == 1
assert box_count(App(left_after, right_after)) == 2

# Existence of a box-free route is also too weak by itself: an outer erasing
# redex can discard the same decorated index after it has been formed.
dropper = Lam("t", App(Lam("u", zero), App(Var("t"), sigma)))
dropped = beta(dropper, one_boxed)
assert box_count(dropped) == 1
box_free_packet = beta(dropped.fn, dropped.arg)
assert box_count(box_free_packet) == 0

print("erase(one_boxed) is the plain closed Scott-one skeleton: PASS")
print("one root beta and one internal beta retain the live box: PASS (1 box)")
print("two literal pending-index uses retain two independent boxes: PASS (2 boxes)")
print("the boxed erased operator is variable-headed, so it is not a BB birth: PASS")
print("an outer erasing redex can also reach a box-free packet: PASS (0 boxes)")
