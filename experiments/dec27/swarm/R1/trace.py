# Instrument the pinned experiment in memory. All S bits below use raw stamps.
import sys
src = sys.stdin.read()
needle = "                        stats['inheritance'] += 1"
assert src.count(needle) == 1
extra = """
                        x, v, t = a[0], d[0], special(child)[1]
                        first = acts[d][loc[child[0]]][0]
                        assert x < v and bit(first,t)
                        picked = [(B,c[0]) for B,labelsB in acts.items()
                                  for c in labelsB.values() if B[0] < v <= c[0] and bit(c[0],t)]
                        raw = crossing(v,t)
                        assert all(pop[b] < v for b in raw)
                        assert sorted(b for B,_ in picked for b in B) == sorted(raw & moves)
                        assert all(jump(x,b)==0 for b in raw-moves)
                        assert bit(x,v)-bit(x,t) == sum(bit(x,special(B)[1])-bit(x,B[0]) for B,_ in picked)
                        stats['balances'] += 1
                        if bit(x,v) != bit(x,t):
                            print('nonzero', x, v, child[0], t, bit(x,v), bit(x,child[0]), bit(x,t), picked)
                        for B,c in picked:
                            assert first < c < t and loc[c]==loc[first]
                            assert not bit(c,child[0])
                            assert all(bit(c,u) <= bit(first,u) for u in range(len(marks)))
                            stats['enclosing_uses'] += 1
"""
src = src.replace(needle, needle+extra)
exec(compile(src, 'walk_cuts+balance', 'exec'))
