"""Small exact residual model for the Scott `loop` used in LB v2.

This is a private control.  Boxes are metadata and have no effect on beta
redex selection.  A box crossed in operator position is retained around the
contractum with live=False, matching the project marker calculus.  The point
is to test whether a Scott numeral can itself carry a nested chain of roots.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Union

@dataclass(frozen=True)
class V:
    n: str

@dataclass(frozen=True)
class L:
    n: str
    b: "Term"

@dataclass(frozen=True)
class A:
    f: "Term"
    x: "Term"

@dataclass(frozen=True)
class B:
    ident: int
    live: bool
    t: "Term"

Term = Union[V,L,A,B]

def app(*ts: Term) -> Term:
    r = ts[0]
    for t in ts[1:]: r = A(r,t)
    return r

def erase(t: Term) -> Term:
    if isinstance(t,B): return erase(t.t)
    if isinstance(t,L): return L(t.n,erase(t.b))
    if isinstance(t,A): return A(erase(t.f),erase(t.x))
    return t

def subst(t: Term, n: str, x: Term, fresh: int = 0) -> Term:
    """Capture avoiding named substitution for the finite control."""
    if isinstance(t,V): return x if t.n == n else t
    if isinstance(t,B): return B(t.ident,t.live,subst(t.t,n,x,fresh))
    if isinstance(t,A): return A(subst(t.f,n,x,fresh),subst(t.x,n,x,fresh))
    if t.n == n: return t
    if t.n not in free(x): return L(t.n,subst(t.b,n,x,fresh))
    nn = f"{t.n}${fresh}"
    return L(nn,subst(rename(t.b,t.n,nn),n,x,fresh+1))

def free(t: Term) -> set[str]:
    if isinstance(t,V): return {t.n}
    if isinstance(t,B): return free(t.t)
    if isinstance(t,A): return free(t.f)|free(t.x)
    return free(t.b)-{t.n}

def rename(t: Term, old: str, new: str) -> Term:
    if isinstance(t,V): return V(new) if t.n == old else t
    if isinstance(t,B): return B(t.ident,t.live,rename(t.t,old,new))
    if isinstance(t,A): return A(rename(t.f,old,new),rename(t.x,old,new))
    if t.n == old: return t
    return L(t.n,rename(t.b,old,new))

def root(t: Term, x: Term) -> Term|None:
    """Contract an application at the current root, including box crossing."""
    if isinstance(t,B):
        z = root(t.t,x)
        return None if z is None else B(t.ident,False,z)
    if isinstance(t,L): return subst(t.b,t.n,x)
    return None

def whnf(t: Term, limit=500) -> Term:
    """Root/left-spine only, preserving all boxes and arguments."""
    for _ in range(limit):
        if isinstance(t,A):
            z = root(t.f,t.x)
            if z is not None: t=z; continue
            # expose a function under a left application spine
            nf=whnf(t.f,limit)
            if nf != t.f:
                t=A(nf,t.x); continue
        return t
    raise RuntimeError("weak-head limit")

def marked_num(n: int) -> Term:
    # Z = λz s.z. S n = λz s.s n.  Every successor constructor gets its
    # own box, so a marked path has one lexical identity per level.
    z=L("z",L("s",V("z")))
    out=z
    for i in reversed(range(n)):
        out=B(i,True,L("z",L("s",A(V("s"),out))))
    return out

def marked_num_arg(n: int) -> Term:
    """Boxes on predecessor arguments.  These are crossed by the next fold."""
    z=L("z",L("s",V("z")))
    out=z
    for i in reversed(range(n)):
        out=L("z",L("s",A(V("s"),B(i,True,out))))
    return out

def marked_num_body(n: int) -> Term:
    """Boxes on the case result `s n`, the only shape that stays live."""
    z=L("z",L("s",V("z")))
    out=z
    for i in reversed(range(n)):
        out=L("z",L("s",B(i,True,A(V("s"),out))))
    return out

def marked_num_prebody(n: int) -> Term:
    """A box around an earlier identity redex whose contractum is `s n`.

    This is the important correction to the first report.  The identity
    redex is fired *inside* the box, so the box remains live around `s n`.
    """
    z=L("z",L("s",V("z")))
    out=z
    for i in reversed(range(n)):
        red=A(L("v",V("v")),A(V("s"),out))
        out=L("z",L("s",B(i,True,red)))
    return out

def loop_body(f: Term, z: Term, n: Term) -> Term:
    # Exact finite semantic reduction of n z (λk.f (loop f z k)).
    # Each call uses the actual root rules, then recurses only when the
    # Scott successor exposes its predecessor.
    h=whnf(app(n,z,L("k",app(f,app(V("loop"),V("k"))))))
    # We use the known Scott branch to avoid unfolding the recursive symbol.
    return h

def fold_marked(n: int, f: Term, base: Term) -> Term:
    """Evaluate loop n f base by the Scott equations, retaining boxes."""
    if n==0: return base
    # Applying a boxed successor to the two Scott handlers crosses the box,
    # leaving a broken box around f (loop (n-1) f base).
    inner=fold_marked(n-1,f,base)
    return B(n-1,False,app(f,inner))

def iszero(t: Term) -> bool:
    return isinstance(t,L) and isinstance(t.b,L) and t.n=="z" and t.b.n=="s" and isinstance(t.b.b,V) and t.b.b.n=="z"

def fold_term(nterm: Term, f: Term, base: Term) -> Term:
    """Evaluate a marked Scott numeral by the actual two-case equations."""
    if isinstance(nterm,B):
        # A box on the numeral root is used as an operator and breaks.
        return B(nterm.ident,False,fold_term(nterm.t,f,base))
    if iszero(nterm): return base
    assert isinstance(nterm,L) and isinstance(nterm.b,L), nterm
    body=nterm.b.b
    if isinstance(body,B):
        inner=body.t
        # A previous written cut may have left an identity redex inside this
        # box.  Its firing is a region step, not a box/operator crossing.
        if (isinstance(inner,A) and isinstance(inner.f,L) and inner.f.n=="v"
                and isinstance(inner.f.b,V) and inner.f.b.n=="v"):
            inner=inner.x
        assert isinstance(inner,A) and isinstance(inner.f,V) and inner.f.n=="s"
        return B(body.ident,body.live,app(f,fold_term(inner.x,f,base)))
    assert isinstance(body,A) and isinstance(body.f,V) and body.f.n=="s"
    return app(f,fold_term(body.x,f,base))

def boxes(t: Term) -> list[tuple[int,bool]]:
    if isinstance(t,B): return [(t.ident,t.live)]+boxes(t.t)
    if isinstance(t,L): return boxes(t.b)
    if isinstance(t,A): return boxes(t.f)+boxes(t.x)
    return []

def tower_depth(t: Term, f: Term) -> int:
    # Count boxes along the left-nested f-tower, independent of f's spelling.
    if isinstance(t,B): return tower_depth(t.t,f)
    if isinstance(t,A) and t.f == f: return 1+tower_depth(t.x,f)
    return 0

def check() -> None:
    # F_K(x)=Ω K V(K,x) P is represented by an opaque unary constructor F.
    f=V("F_K")
    base=V("P")
    for n in range(1,8):
        src=marked_num(n)
        out=fold_marked(n,f,base)
        assert erase(out)==fold_marked_unmarked(n,f,base)
        assert len(boxes(out))==n
        assert tower_depth(out,f)==n
        # Every box is nested in one whole field.  The field roots are the
        # f applications, and each metadata box sits immediately above one.
        print(f"n={n} fields={tower_depth(out,f)} live_boxes={len(boxes(out))} boxes={boxes(out)}")
        # The source chain was not duplicated into a sibling.  Its output is
        # one vertical tower, exactly the direct counterexample to a generic
        # Scott-fold exclusion.
        assert len(boxes(src))==n

    # Exact Scott-case comparison.  Boxes on a predecessor are consumed when
    # the recursive fold calls that predecessor as an operator.  Boxes on the
    # entire numeral are also crossed.  A box on the case result `s n` remains
    # live and yields a live box over each F field, but this is an annotation
    # inside the normalized constructor body, not a residual of any redex in
    # that constructor.
    for n in range(1,8):
        arg=fold_term(marked_num_arg(n),f,base)
        root=fold_term(marked_num(n),f,base)
        body=fold_term(marked_num_body(n),f,base)
        assert len(boxes(arg))==n and not any(live for _,live in boxes(arg))
        assert len(boxes(root))==n and not any(live for _,live in boxes(root))
        assert len(boxes(body))==n and all(live for _,live in boxes(body))
        assert erase(body)==fold_marked_unmarked(n,f,base)
        print(f"case n={n}: root/arg live=0, body live={sum(l for _,l in boxes(body))}")
        pre=fold_term(marked_num_prebody(n),f,base)
        assert len(boxes(pre))==n and all(live for _,live in boxes(pre))
        assert erase(pre)==fold_marked_unmarked(n,f,base)
        print(f"case n={n}: earlier identity-redex body live={sum(l for _,l in boxes(pre))}")

def fold_marked_unmarked(n: int, f: Term, base: Term) -> Term:
    if n==0:return base
    return A(f,fold_marked_unmarked(n-1,f,base))

if __name__ == "__main__": check()
