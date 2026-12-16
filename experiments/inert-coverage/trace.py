"""Root-active coverage. Real beta walks and abstract deletion checks."""
from itertools import count
from pathlib import Path
import json
import runpy

base = Path(__file__).resolve().parents[1]
lab = runpy.run_path(str(base / "labelled-cut/trace.py"))
at, label, depth, plain, step, probe = (
    lab[k] for k in ("at", "label", "depth", "plain", "step", "probe"))
app, lam, I, O, K, redex, need = (
    probe[k] for k in ("app", "lam", "I", "omega", "K", "redex", "need"))


def tick(t, path, event):
    if path:
        w, v = t
        i = path[0]
        return w, v[:i] + (tick(v[i], path[1:], event),) + v[i+1:]
    return lab["pref"]((-event,), t)


def transmission(limit):
    # d, g, l, r, v bind in this order. The two new arguments
    # grow on opposite sides. The final argument is never read.
    left = lam(1, app(3, app(4, 0)))
    right = lam(1, app(4, app(2, 0)))
    rec = app(4, 4, 3, left, right, 0)
    d = lam(5, app(2, app(1, app(O, rec))))
    origin = label(app(d, d, I, I, I, app(O, K)), count())
    cur, event, pairs, rows = origin, 0, 0, []
    g_number = at(origin, (0, 0, 0, 1))[0][0]
    for n in range(limit+1):
        ranks, ids = [], []
        for _ in range(10+5*n):
            x, p = plain(cur), ()
            if x[0] == O:
                break
            while not redex(x):
                x, p = x[0], p+(0,)
            sites = depth(at(cur, p+(0,))[0])
            event += 1
            if g_number in sites:
                need(not p and x[0] == I, "g is a unary identity")
                need(not any(-i in sites for i in ids), "transmission within group")
                pairs += len(ids)
                ids.append(event)
                ranks.append(max(sites.values()))
            cur = step(tick(cur, p+(0,), event), p)
        else:
            raise AssertionError("walk fuel")
        need(plain(cur)[1][-1] == app(O, K), "stored tag")
        need(len(ranks) == 2*n and ranks == ranks[::-1], "symmetry")
        rows.append(ranks)
        cur = at(cur, (1,))
    return dict(steps=event, incomparable_pairs=pairs, rows=rows)


def blocks(limit):
    total = blocks_seen = edges = comparisons = 0
    for n in range(1, limit+1):
        for a in range(1 << n):
            for b in range(1 << n):
                if a.bit_count() != b.bit_count():
                    continue
                total += 1
                l, r, start = [], [], 0
                for i in range(n):
                    if a >> i & 1:
                        l.append(i)
                    if b >> i & 1:
                        r.append(i)
                    if len(l) != len(r):
                        continue
                    if i != start:
                        blocks_seen += 1
                        if l[0] > r[0]:
                            l, r = r, l
                        nxt = dict(zip(l, r, strict=True))
                        need(all(x < y for x, y in nxt.items()), "direction")
                        edges += len(nxt)
                        reached = set()
                        for x in sorted(set(l)-set(r)):
                            chain = [x]
                            while chain[-1] in nxt:
                                chain.append(nxt[chain[-1]])
                            need(reached.isdisjoint(chain), "non-disjoint chains")
                            reached.update(chain)
                            for j in range(len(chain)):
                                for k in range(j):
                                    # Push these two places until a retained
                                    # vertex would transmit to a deletion.
                                    u, v = chain[k], chain[j]
                                    while v in nxt:
                                        u, v = nxt[u], nxt[v]
                                    need(u in nxt and v not in nxt, "missing endpoint")
                                    comparisons += 1
                        need(reached == set(l+r), "missed a retained event")
                    l, r, start = [], [], i+1
                need(start == n, "unfinished")
    return dict(join_masks=total, nonsingletons=blocks_seen, edges=edges,
                shifted_pairs=comparisons)


if __name__ == "__main__":
    print(json.dumps(dict(trace=transmission(8), masks=blocks(8)), sort_keys=True))
