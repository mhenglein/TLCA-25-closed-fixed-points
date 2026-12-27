# Locate an installation-independent discrepancy on the actual named frame.
from pathlib import Path
script=Path('lengths.py').read_text()
exec(script[:script.index("k,u,w=ns")])
# The placeholders are leaves below the witnessed node. No control is expanded.
v=ns['listterm']('?0','?1',ns['pair']('?c','?old'))
pv=ns['prot'](v)
def first(t,p='',env=()):
    if isinstance(t,str):return
    if len(t)==3:
        yield from first(t[1],p+'b',(t[0],)+env)
    else:
        if 'j' in env: yield p,env
        for i,k in enumerate(t):yield from first(k,p+str(i),env)
p,env=next(first(v))
def at(t,p):
    for c in p:t=t[0 if c=='b' else int(c)]
    return t
def under(t,p):
    for c in p:t=t[1 if c=='b' else int(c)]
    return t
guardpath=p.replace('0','01')+'00'
rawenv=('u','t','s','r','j')
print('plain V path',p,'nearest binder first',env,'depth',len(env))
print('protected V guard path',guardpath)
print('at unprotected V path, operator spine',str(under(v,p))[:180])
print('Python named protection gives',at(ns['db'](pv,rawenv),guardpath))
print('object protect Z gives',len(env)+4)
assert at(ns['db'](pv,rawenv),guardpath)==0 and len(env)+4>0
print('frame at this application is a pair of',len(at(ns['frame'](),p)),'children')
assert len(at(ns['frame'](),p))==2
# Cross-check in the actual half() on a small list, avoiding the whole install.
def check(t):
    half=ns['db'](ns['half'](ns['I'],t))
    path='b001bbbbb1'+guardpath
    print('half path',path,at(half,path))
    return at(half,path)
small=ns['listterm'](ns['I'],ns['I'],ns['pair'](ns['I'],'?old'))
assert check(small)==0
