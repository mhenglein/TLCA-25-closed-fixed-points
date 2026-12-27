"""Supplement for the mistaken 'last-whole' label in controls.py.

The original 32 reduction endpoints were P, one extra operator step
beyond the corresponding clip. Here the innermost wrapper is literal
eta of a lambda, with no pending I. The clip ends at P itself.
"""
from pathlib import Path
src=Path(__file__).with_name('controls.py').read_text()
exec(compile(src.split('for n in range(1,33):')[0], 'controls.py','exec'))
inner=bind('z',a(B,v('z')))
for n in range(1,33):
    start=a(many(inner,n-1),B)
    u=start
    for _ in range(n-1):
        assert head(u)==''
        u=step(u,{''})
        assert head(u)=='0'
        u=step(u,{'0'})
    assert u==a(inner,B) and head(u)==''
    exact=step(u,{''})
    assert exact==P
    prefix={'0'+'001'*i+'00' for i in range(n-1)}
    assert all(node(start,p+'0')==I for p in prefix)
    waiting=step(start,prefix)
    roots={'00'*i for i in range(n)}
    assert all(red(node(waiting,p)) for p in roots)
    assert step(waiting,roots)==exact
    # Deliberately omit the outermost supply.
    assert step(waiting,roots-{''})!=exact
print('32 genuine clips ending at P, 32 missing outer supplies rejected')
