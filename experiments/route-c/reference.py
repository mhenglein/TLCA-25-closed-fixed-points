"""Small named-binder reference reducer for closed de Bruijn terms."""


def _named(t, env, next_id):
    if isinstance(t, int):
        if t < 0 or t >= len(env):
            raise ValueError("input is not closed")
        return ("v", env[t]), next_id
    if len(t) == 1:
        name = "x" + str(next_id)
        body, next_id = _named(t[0], [name] + env, next_id + 1)
        return ("l", name, body), next_id
    if len(t) == 2:
        fn, next_id = _named(t[0], env, next_id)
        arg, next_id = _named(t[1], env, next_id)
        return ("a", fn, arg), next_id
    raise ValueError("bad term shape")


# Names are globally unique for this input, so body binders cannot be free in
# the sibling argument. Shadowing still stops substitution under a binder.
def _subst(t, name, repl):
    if t[0] == "v":
        return repl if t[1] == name else t
    if t[0] == "a":
        return ("a", _subst(t[1], name, repl),
                _subst(t[2], name, repl))
    if t[1] == name:
        return t
    return ("l", t[1], _subst(t[2], name, repl))


def _paths(t, path=()):
    if t[0] == "a":
        if t[1][0] == "l":
            yield path
        yield from _paths(t[1], path + (0,))
        yield from _paths(t[2], path + (1,))
    elif t[0] == "l":
        yield from _paths(t[2], path + (0,))


def _contract(t, path):
    if not path:
        fn, arg = t[1], t[2]
        return _subst(fn[2], fn[1], arg)
    child = path[0]
    if t[0] == "l":
        return ("l", t[1], _contract(t[2], path[1:]))
    if child == 0:
        return ("a", _contract(t[1], path[1:]), t[2])
    return ("a", t[1], _contract(t[2], path[1:]))


def _debruijn(t, env):
    if t[0] == "v":
        try:
            return env.index(t[1])
        except ValueError as exc:
            raise ValueError("internal free variable") from exc
    if t[0] == "l":
        return (_debruijn(t[2], [t[1]] + env),)
    return (_debruijn(t[1], env), _debruijn(t[2], env))


def steps(term):
    """Yield (redex path, one-step reduct) for every beta redex."""
    named, _ = _named(term, [], 0)
    for path in _paths(named):
        yield path, _debruijn(_contract(named, path), [])
