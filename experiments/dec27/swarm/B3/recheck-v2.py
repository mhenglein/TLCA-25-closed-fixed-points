from pathlib import Path
from hashlib import sha256
def constructor(name,dh,sh):
    doc=Path('../LB/'+name).read_bytes()
    src=doc.split(b'```python\n')[1].split(b'```')[0]
    assert sha256(doc).hexdigest()==dh and sha256(src).hexdigest()==sh
    return src
old=constructor('candidate.md','a81cf79b7abae3bb9042e3ff1f95cc3b8f2c5f15816866d90a30d67a2c1362fe','8f1d6517393e3dcae43881da5cd5f6b967a760493ebcbcd185c6b0d9839711f6')
new=constructor('candidate-v2.md','7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c','ad1ed73b313234736c96b2500027f011c7485f5bf19717c73a5a87572a045736')
assert old.replace(b"ap('j',prot(",b"ap('outerJ',prot(").replace(b"lam('j r s t u',ap('j',",b"lam('outerJ r s t u',ap('outerJ',")==new
print('Both pins and guard-only diff PASS')
ns={}
exec(new[:new.index(b'def install(')],ns)
def check(v):
    plain=ns['db'](v)
    observed=ns['db'](ns['half'](ns['I'],v))
    for ch in 'b001bbbbb1':observed=observed[0 if ch=='b' else int(ch)]
    def protected(t,d=0):
        if t=='?old':return (d+2,d+2)
        if isinstance(t,(str,int)):return t
        if len(t)==1:return (protected(t[0],d+1),)
        return ((d+4,protected(t[0],d)),protected(t[1],d))
    assert observed==protected(plain)
    node=observed
    for ch in 'b0101010101bbbbb0111011bbb00':node=node[0 if ch=='b' else int(ch)]
    assert node==13
    print('Guard index',node,'whole protected V matches')
check(ns['listterm']('?0','?1',ns['pair']('?c','?old')))
script=Path('lengths.py').read_text()
k,u,w=[ns['db'](ns[name]) for name in ('E','delta','E')]
frame=ns['frame']()
exec(script[script.index('# Triples'):script.index('def record(')])
exec(Path('small.py').read_text().split("exec(script[script.index('# Triples'):script.index('def record(')])")[1])
check(list0('?old'))
