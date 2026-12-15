"""Finite controls for online cancellation queries and chains of implications."""
from itertools import product, permutations
from pathlib import Path
import json


def need(condition, message):
    if not condition:
        raise AssertionError(message)


def histories(s, same, order):
    # Vertices stand for waiting terms, except endpoints 0 and s.
    link = {}
    active = set()

    def resolve(i):
        seen = set()
        while i in link:
            need(i not in seen, "cycle")
            seen.add(i)
            i = link[i]
        return i

    def value(i):
        r = resolve(i)
        return 0 if same and r == s else r

    def connected(i, j):
        # Independent undirected reachability, closing endpoints if equal.
        frontier = {i}
        while True:
            prev = set(frontier)
            for k in active:
                if k in prev or k+1 in prev:
                    frontier.update((k, k+1))
            if same and ({0, s} & prev):
                frontier.update((0, s))
            if prev == frontier:
                return j in frontier

    def audit():
        nodes = range(s+1)
        for i, j in product(nodes, repeat=2):
            need((value(i) == value(j)) == connected(i, j), "wrong merge")
        for i in range(s):
            left = (value(i), "I" if i in active else "wait")
            right = (value(i+1), "I")
            need((left == right) == (i in active), "inexact truth tag")

    audit()
    for i in order:
        active.add(i)
        x, y = resolve(i), resolve(i+1)
        if x in (0, s) and y in (0, s):
            if not same:
                need(len(active) == s, "premature endpoint clash")
                return False
        else:
            if x in (0, s):
                x, y = y, x
            need(x not in (0, s) and x not in link, "instruction overwritten")
            link[x] = y
        audit()
    return True


def paths():
    runs = rejected = 0
    for s in range(1, 6):
        for same, order in product((False, True), permutations(range(s))):
            # Prefixes cover every possible subset in every arrival order.
            result = histories(s, same, order)
            need(result == same, "negative control missed")
            runs += 1
            rejected += int(not result)
    return [runs, rejected]


def schedules():
    # Each proof line may require any contiguous suffix of earlier results.
    # 0 means beta true, 1 and 2 mean observational only with the two
    # possible responses, 3 means failure of observation.
    runs = declined = 0
    backwards = None
    for length in range(5):
        for types in product(range(4), repeat=length):
            for starts in product(*(range(i+1) for i in range(length))):
                promised = [3 not in types[s:i] for i, s in enumerate(starts)]
                result = True
                for i, label in enumerate(types):
                    need(promised[i], "used an unpromised test")
                    if label in (2, 3):
                        result = False
                        break
                need(not result or 3 not in types, "unsound positive")
                need(result or any(types), "unsound negative")
                if backwards is None and length and not promised[-1]:
                    backwards = [list(types), list(starts)]
                runs += 1
                declined += int(not result)
    need(backwards is not None, "order control missed")
    return [runs, declined, backwards]


def check():
    return {"paths": paths(), "schedules": schedules()}


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    out = root / "results/cancellation-tests/trace.json"
    result = check()
    print(json.dumps(result, sort_keys=True))
    need(json.loads(out.read_text()) == result, "result changed")
