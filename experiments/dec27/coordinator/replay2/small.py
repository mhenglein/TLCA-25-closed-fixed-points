"""Cross-check transformed sizes on small syntax with direct de Bruijn counting."""
from mass import spec,calc
def direct(t,d=0):
    if isinstance(t,int):
        assert 0<=t<d
        return 3+t
    return 2+sum(direct(x,d+(len(t)==1)) for x in t)
for t in ('[x.x]','[f.[x.f (x x)] [x.f (x x)]]','[f x.f [q.x (f q)]]'):
    source=spec['parse'](t)
    db=spec['db']
    tr=spec['tr']
    guard=spec['guard']
    prot=spec['prot']
    lam=spec['lam']
    ap=spec['ap']
    _,plain,(nodes,apps,depth,bits,fr)=calc(db(source))
    assert plain[3]==direct(db(source))
    body=guard(tr(source),ap('t',spec['pi']))
    for j in ('t a b outerJ','outerJ t','outerJ b t a'):
        scopes=j.split()[::-1]
        term=lam(j,prot(body))
        exact=direct(db(term))
        expected=2*len(scopes)+bits+fr['t']*scopes.index('t')+depth+(5+scopes.index('outerJ'))*apps
        assert exact==expected
print('PASS: 3 small templates under 3 distinct outer binder arrangements')
