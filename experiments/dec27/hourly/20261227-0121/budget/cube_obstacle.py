from dataclasses import dataclass


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Lam:
    name: str
    body: object


@dataclass(frozen=True)
class App:
    fn: object
    arg: object


def subst(term, name, value):
    if isinstance(term, Var):
        return value if term.name == name else term
    if isinstance(term, Lam):
        if term.name == name:
            return term
        return Lam(term.name, subst(term.body, name, value))
    return App(subst(term.fn, name, value), subst(term.arg, name, value))


def root_beta(term):
    assert isinstance(term, App) and isinstance(term.fn, Lam)
    return subst(term.fn.body, term.fn.name, term.arg)


B = Lam("x", Var("x"))
A = App(Lam("u", B), B)
P = App(B, B)
U = App(Lam("z", App(Var("z"), Var("z"))), A)

# R contracts U's root: U -> A A.  V contracts the displayed A in U's arg.
R_endpoint = root_beta(U)
V_endpoint = App(U.fn, root_beta(U.arg))

# After R, V has two residuals, one in each duplicated A; develop both.
RV_endpoint = App(root_beta(R_endpoint.fn), root_beta(R_endpoint.arg))
# After V, R remains at the root and contracts the supplied B.
VR_endpoint = root_beta(V_endpoint)

assert R_endpoint == App(A, A)
assert V_endpoint == App(U.fn, B)
assert RV_endpoint == P == VR_endpoint
print("PASS: R;(V/R) and V;(R/V) both end at P, and R/V creates P without contracting that new redex")
