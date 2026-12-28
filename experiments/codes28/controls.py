"""Direct beta-step controls. No simulated choice rule or decoding assumptions."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "route-c"))
from beta import parse, steps


def join(x, target, fuel=192):
    moves = []
    while x != target and len(moves) < fuel:
        p, x = next((p, y) for p, y in steps(x) if y != x)
        moves.append("".join(map(str, p)) or "r")
    if x != target:
        raise ValueError(f"No certificate in {fuel} steps")
    return " ".join(moves) or "same"


def main():
    omega = "(λx.x x) (λx.x x)"
    z = f"({omega}) (λa b.b)"
    T = parse("λx f.f (x (λv.f v))")
    probe = parse(z)
    observed = set()
    for n in range(13):
        b = f"({z}) (λv.f v)"
        for _ in range(n):
            b = f"f ({b})"
        end = parse(f"λf.{b}") if n else parse(z)
        assert end not in observed
        observed.add(end)
        assert [y for _, y in steps(end)] == [end]
        print("probe", n, join(probe, end))
        probe = T, end  # one more application to the preceding verified display

    yes, no = "(λa b.a)", "(λa b.b)"
    Y = "(λh.(λu.h (u u))(λu.h (u u)))"
    for n in range(1, 6):
        q = "z"
        for _ in range(n):
            q = f"a ({q}) b"
        t = f"(λz a b.{q})"
        x = parse(f"{Y} {t}")
        v = parse(f"λu.{t} (u u)")
        target = v, v
        print("reader", n, "right", join(x, target))
        for r in range(1, 4):
            g = parse("λx.x" + f" {yes} {no}" * r)
            print("reader", n, "probes", r, "left", join((g, x), target))
    print("PASS 13 rigid displays and 15 fixed-point joins")


if __name__ == "__main__":
    main()
