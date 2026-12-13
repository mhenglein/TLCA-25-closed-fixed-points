"""Two exact seed formation paths. This checks syntax, not C022 equality."""
import json
from pathlib import Path
import runpy


syntax = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixed-descent/control.py"))
I, V, R = syntax["I"], syntax["half"], syntax["seed"]
app, run, count, check = (syntax[k] for k in ("app", "run", "count", "check"))


def expose_half_pair(right):
    # The root is already a head redex. The left step is under its binder.
    start = app((app(I, V[0]),), app(I, right))
    check(count(start, R) == 0)
    for a, b in [((0, 0), (1,)), ((1,), (0, 0))]:
        mid = run(start, a)
        check(count(mid, R) == 0)
        end = run(mid, b)
        check(end == app(V, right))
    return count(end, R)


def controls():
    # Same normal syntax except for u_3 in place of u_2.
    other = syntax["lam"](3, (0, app(2, 2, syntax["tag"](3),
                                    syntax["decoder"], syntax["code_i"])))
    for t in (V, other):
        check(next(syntax["steps"](t), None) is None)
    check(other != V)
    same, different = expose_half_pair(V), expose_half_pair(other)
    check(same == 1 and different == 0)
    return {"status": "PASS", "orders_per_input": 2, "steps_per_order": 2,
            "matching_seeds": same, "different_tag_seeds": different}


if __name__ == "__main__":
    try:
        result = controls()
    except (TimeoutError, RecursionError, MemoryError) as error:
        result = {"status": "UNKNOWN", "reason": str(error)}
    print(json.dumps(result, sort_keys=True))
