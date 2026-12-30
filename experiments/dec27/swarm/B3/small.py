# Check bookkeeping only on the explicit small frame (no full install).
from pathlib import Path
script=Path('lengths.py').read_text()
exec(script[:script.index("k,u,w=ns")])
k,u,w=[ns['db'](ns[name]) for name in ('E','delta','E')]
frame=ns['frame']()
exec(script[script.index('# Triples'):script.index('def record(')])
def measure(t):
    if type(t)==int: return 3+t
    return 2+sum(map(measure,t))
def named(m):return ns['names'](m)
def list0(x):return ns['listterm'](named(u),named(w),ns['pair'](named(k),x))
assert measure(ns['db'](list0(ns['I'])))==V[0]+5
assert measure(ns['db'](ns['half'](named(k),list0('?old'))))==B
print('Small V and B both match')
