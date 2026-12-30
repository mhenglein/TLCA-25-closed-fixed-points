"""Small call-by-need checks on v2 let bodies. No full controllers or install()."""
import sys, hashlib
from pathlib import Path
src=Path(sys.argv[1]).read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src)=='7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c'
code=src.split(b'```python\n')[1].split(b'```')[0]
assert sha(code)=='ad1ed73b313234736c96b2500027f011c7485f5bf19717c73a5a87572a045736'
g={'__name__':'audit_input'}
exec(code,g)
sys.setrecursionlimit(5500)
H=g['kernel']()
for name,term in [('frame',g['frame']()),('H',H),('K',g['key']())]:
    print(name,*g['summary'](term),flush=True)
# Environment entries are delayed expressions. Neutral variables use levels.
class Lazy:
    def __init__(self,t,e=()):self.t=t;self.e=e
    def force(self):
        if self.t is not None:
            self.val=wh(self.t,self.e);self.t=self.e=None
        return self.val
def wh(t,e):
    if type(t)==int:return e[t].force()
    if len(t)==1:return lambda arg:wh(t[0],(arg,)+e)
    op=wh(t[0],e);arg=Lazy(t[1],e)
    return op(arg) if callable(op) else (op,arg)
def normal(v,d=0):
    if callable(v):
        a=Lazy(None);a.val=d
        return (normal(v(a),d+1),)
    if type(v)==int:return d-v-1
    return (normal(v[0],d),normal(v[1].force(),d))
def lets(t,defs,extra=()):
    e=(); result={}
    for name in list(extra)+[s.split()[0].lstrip('!') for s in defs.splitlines() if s.strip()]:
        assert len(t)==2 and len(t[0])==1
        result[name]=Lazy(t[1],e)
        e=(result[name],)+e;t=t[0][0]
    assert t==0
    return result
h=lets(H,g['base']+g['main'],['frame'])
k=lets(g['compile_lam'](g['base']+g['keydefs'],'kmain',{}),g['base']+g['keydefs'])
def val(f):return h[f].force() if type(f)==str else f
def call(f,*args):
    v=val(f)
    for a in args:
        if type(a)==str:a=h[a]
        elif not isinstance(a,Lazy):
            if callable(a):b=Lazy(None);b.val=a;a=b
            else:a=Lazy(a)
        v=v(a)
    return v
def test(tag,f,args,expected):
    r=normal(call(f,*args))
    assert r==expected,(tag,str(r)[:300],str(expected)[:300])
    print('ok',tag,flush=True)
T=((1,),);F=((0,),);I=(0,);N=g['num'];A=g['data']
def ls(xs):
    a=val('nil')
    for x in reversed(xs):a=call('cons',x,a)
    return a
def bits(word):return ls(['T' if b=='1' else 'F' for b in word])
def tree(word):return call('tree',bits(word),T,'F')
def out(word):return call('unpack',bits(word),g['db'](g['parse']('[p q c x a b t.[x y.x]]')),'F')
for j,s in enumerate(['','0','1','00','01','10','11','000','001']):
    assert normal(call('bits',call('loop',N(j),'inc','nil')))==normal(bits(s))
print('ok shortlex 0..8',flush=True)
z='000';i='01'+z;w='00'+i*3
assert normal(out(w))==T
for u in ['',w[:-1],w+'0','11','0'+i,'00'+i*2]:assert normal(out(u))==F
print('ok unpack complete and six failures',flush=True)
test('zero pass','path',('nil',A(I),A(I)),T)
test('zero mismatch','path',('nil',A(I),A(T)),F)
test('shape before scope','plain',(tree(z),N(0)),F)
both=tree('01'+'11'+'11'+i+i+z)
inner=tree('01'+'10'+'11'+i+i+z)
test('no newly enabled mark','valid',(both,N(0)),F)
test('inner only','valid',(inner,N(0)),T)
test('inner only result','act',(inner,),A(((I,0),)))
test('lift below binder','put',(A((1,)),N(0),A(0)),A((1,)))
test('lower above binder','put',(A((2,)),N(0),A(0)),A((1,)))
test('two nested marks','act',(tree('11'+i+'11'+i+i),),A(I))
test('one total step insufficient','meet',(N(1),A((I,I)),A(((I,0),))),F)
test('split total two','meet',(N(2),A((I,I)),A(((I,0),))),T)
test('gap via lower bound','seek',(N(2),N(0),'nil',N(3),'T','F'),F)
test('malformed first','seek',(N(0),N(0),'nil',N(0),'T','F'),F)
test('p>8 cost zero','cost',(N(1),N(9),N(2),*(['id']*5)),N(0))
test('out binds outer x','out',(A(T),),(((0,((1,(1,)),)),),))
test('p>8 nontrivial length','cost',(N(2),N(9),N(2),*(['id']*5)),N(0))
test('p=8 bill','bill',(N(8),N(3)),N(19))
# Budget miss. test('exact word seek','seek',(N(0),N(0),bits(w[::-1]),N(0),g['db'](g['parse']('[p q c x a b t.[x y.x]]')),'F'),T)
test('quote binder/app/variable','quote',(A((((1,0),),)),),A(A((((1,0),),))))
test('quote open index','quote',(A(3),),A(A(3)))
tiny=g['ap'](I,A(I),A(T),T)
test('ctrl tiny','ctrl',(A(I),A(T),A(T)),A(tiny))
for direction,side,d in [('front',T,11),('back',F,9)]:
    sample=g['ap'](I,A(I),A(T),side)
    shell=g['guard'](g['tr'](g['names'](sample)),g['ap']('t',g['pi']))
    expect=g['db'](shell,('free',)*d+('t',))
    test(direction+' tiny vs named',direction,(A(I),A(T)),A(expect))
# Synthetic four-hole term under one binder, external slot references pre-targeted.
test('frame slots','fill',(N(0),A(11),A(9),A(I),A((0,0)),A((((0,1),((2,3),4)),))),A((((0,11),((9,I),(1,1))),)))
test('protected old','protect',(N(0),A(((0,1),))),A((((5,0),(3,3)),)))
decoder=g['lam']('outerJ r s t u',g['ap']('outerJ',g['delta'],g['delta'],g['prot'](g['I']),g['ap']('s','s')))
test('decoder with second projection','decoder',(A(I),F),A(g['db'](decoder)))
test('half','half0',(A(g['db'](decoder)),),A(g['db'](g['half'](g['I'],'?old'))))
test('default with second projection','default',(F,A(I)),A((((0,0),),((0,0),))))
for side,x in [(T,I),(F,(((0,0),),((0,0),)))]:
    test('send mock field '+('front' if side==T else 'back'),'send',(A(I),F,side,N(0),N(0),N(0),'nil','nil',A(I),A(T),A(I)),A((((0,T),x),)))
test('send equality gate','send',(A(I),F,T,N(0),N(0),N(0),'nil','nil',A(I),A(I),A(I)),A(I))
test('key all differ',k['key'].force(),(ls([A(I),A(T)]*3),),A(I))
test('key last match',k['key'].force(),(ls([A(I),A(T)]*2+[A(F),A(F)]),),A((g['ap'](0,I,T,I,T,F,F),)))
# Compute structural digests for controls without constructing their expanded trees.
from functools import cache
def node(tag,*children):
    return sha((tag+''.join(h for h,n in children)).encode()),1+sum(n for h,n in children)
def var(n):return node('v'+str(n))
def app(x,y):return node('a',x,y)
def la(x):return node('l',x)
@cache
def numeral(n):
    return la(la(var(1) if n==0 else app(var(0),numeral(n-1))))
@cache
def data_digest(t):
    if type(t)==int:b=app(var(2),numeral(t))
    elif len(t)==1:b=app(var(1),data_digest(t[0]))
    else:b=app(app(var(0),data_digest(t[0])),data_digest(t[1]))
    return la(la(la(b)))
def root(t):
    h,n,size=g['summary'](t);assert n==0;return h,size
base=app(app(root(H),data_digest(H)),data_digest(g['key']()))
for label,side in [('U',T),('W',F)]:print(label,*app(base,root(side)),flush=True)
# Local seek states with p=9 to avoid normalizing a huge unary price.
uncosted='1'*9+'00'+i*12
accept=g['db'](g['parse']('[p q c x a b t.[x y.x]]'))
test('p9 local exact seek','seek',(N(3),N(0),bits(uncosted[::-1]),N(3),accept,'F'),T)
test('p9 local gap','seek',(N(2),N(0),bits(uncosted[::-1]),N(3),accept,'F'),F)
test('hit price bound','send',(A((I,I)),F,T,N(0),N(0),N(0),'nil','nil',A(I),A(I),A(I)),A(I))
test('zero key index',k['kmain'].force(),(N(0),),(((0,(0,)),),))
test('zero index kernel tiny k',wh(H,()),(A(H),A(I),T,N(0)),(((0,(0,)),),))
