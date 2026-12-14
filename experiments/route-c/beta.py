"""Pure beta, including under binders. Terms are indices, (body,) or (fn, arg)."""
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
import re


def parse(source):
    r"""Closed lambda term. Use whitespace between names, λ or \ and a dot."""
    tokens = deque(re.findall(r"[^\s().λ\\]+|[().λ\\]", source))

    def read(env):
        term = None
        while tokens and tokens[0] != ")":
            token = tokens.popleft()
            if token == "(":
                atom = read(env)
                if not tokens or tokens.popleft() != ")":
                    raise ValueError("missing )")
            elif token in ("λ", "\\"):
                names = []
                while tokens and tokens[0] not in (".", "λ", "\\", "(", ")"):
                    names.append(tokens.popleft())
                if not names or not tokens or tokens.popleft() != ".":
                    raise ValueError("expected binders and .")
                atom = read(names[::-1] + env)
                for _ in names:
                    atom = (atom,)
            elif token in env:
                atom = env.index(token)
            else:
                raise ValueError(f"free name or unexpected token {token!r}")
            term = atom if term is None else (term, atom)
        if term is None:
            raise ValueError("empty expression")
        return term

    term = read([])
    if tokens:
        raise ValueError("unmatched )")
    return term


def lam(t):
    return isinstance(t, tuple) and len(t) == 1


def app(t):
    return isinstance(t, tuple) and len(t) == 2


@lru_cache(maxsize=8192)
def size(t):
    return 1 if isinstance(t, int) else 1 + sum(map(size, t))


def lift(t, n, cutoff=0):
    if not n:
        return t
    if isinstance(t, int):
        return t + n if t >= cutoff else t
    return tuple(lift(u, n, cutoff + lam(t)) for u in t)


def subst(t, arg, depth=0):
    if isinstance(t, int):
        if t == depth:
            return lift(arg, depth)
        return t - (t > depth)
    return tuple(subst(u, arg, depth + lam(t)) for u in t)


def steps(t):
    """All single redex contractions, including loops. Paths index tuple children."""
    if isinstance(t, int):
        return
    if app(t) and lam(t[0]):
        yield (), subst(t[0][0], t[1])
    for i, u in enumerate(t):
        for p, v in steps(u):
            yield (i,) + p, t[:i] + (v,) + t[i+1:]


@dataclass
class Cone:
    parents: dict
    complete: bool

    def path(self, end):
        proof = []
        while self.parents[end] is not None:
            end, pos = self.parents[end]
            proof.append(pos)
        return tuple(reversed(proof))


def cone(t, limit=128, nodes=256):
    """Breadth first. A dropped edge prevents a closed-cone verdict."""
    if limit < 1 or size(t) > nodes:
        return Cone({t: None}, False)
    todo, parents = deque([t]), {t: None}
    complete = True
    while todo:
        u = todo.popleft()
        for p, v in steps(u):
            if v in parents:
                continue
            if len(parents) >= limit:
                return Cone(parents, False)
            if size(v) > nodes:
                complete = False
                continue
            parents[v] = (u, p)
            todo.append(v)
    return Cone(parents, complete)


def head(t, fuel, nodes):
    """One Böhm node. A repeated head with extra trailing arguments proves ⊥."""
    binders, seen = 0, set()
    for used in range(fuel + 1):
        if size(t) > nodes:
            return None
        while lam(t):
            binders += 1
            t = t[0]
            seen.clear()
        # A previous weak-head segment M ->+ M A1 ... Ak repeats for any
        # extra stack, including k=0. No abstraction was crossed on that segment.
        start, args = t, []
        while app(t):
            if t in seen:
                return "⊥"
            t, a = t
            args.append(a)
        if isinstance(t, int):
            return binders, t, tuple(reversed(args))
        if used == fuel:
            return None
        seen.add(start)
        t = subst(t[0], args.pop())
        while args:
            t = t, args.pop()


def mismatch(s, t, depth=3, fuel=32, nodes=256):
    """Find a finite conflict. Equal or unknown observations give no verdict."""
    if depth <= 0 or s == t:
        return None
    a, b = head(s, fuel, nodes), head(t, fuel, nodes)
    if a is None or b is None:
        return None
    if a == "⊥" or b == "⊥":
        return () if a != b else None
    if a[:2] != b[:2] or len(a[2]) != len(b[2]):
        return ()
    for i, (u, v) in enumerate(zip(a[2], b[2])):
        p = mismatch(u, v, depth-1, fuel, nodes)
        if p is not None:
            return (i,) + p
    return None


def compare(s, t, limit=128, nodes=256, depth=3, fuel=32):
    """Return status and witness: two paths, a Böhm address or closure sizes."""
    try:
        return _compare(s, t, limit, nodes, depth, fuel)
    except RecursionError:
        return "UNKNOWN", "Python recursion limit"


def _compare(s, t, limit, nodes, depth, fuel):
    if s == t:
        return "JOIN", ((), ())
    p = mismatch(s, t, depth, fuel, nodes)
    if p is not None:
        return "HEAD_CONFLICT", p
    a, b = cone(s, limit, nodes), cone(t, limit, nodes)
    for u in a.parents:
        if u in b.parents:
            return "JOIN", (a.path(u), b.path(u))
    status = "DISJOINT" if a.complete and b.complete else "UNKNOWN"
    return status, (len(a.parents), len(b.parents))
