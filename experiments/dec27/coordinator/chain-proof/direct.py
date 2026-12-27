"""One independent word calculation. No substitutions or producer word operations
to predict the lists. Locate the raw decoder leaves, then write down the ten
spine words and the parallel guard payments as flat strings of tokens."""
from pathlib import Path
import sys
import payments as p
def indexed(t):
    m={}
    def visit(t,path):
        m[path]=len(m)
        if isinstance(t,tuple):
            for i,child in enumerate(t): visit(child,path+str(i))
    visit(t,'')
    return m
raw=indexed(p.P)
def src(path):return (raw[path],)
def wrap(kind,w):return (kind+'[',)+w+(']',)
def A(w):return wrap('A',w)
def R(w):return wrap('R',w)
def count(w):return sum(type(x) is int for x in w)
def uses(t,want,path='',depth=0):
    if isinstance(t,tuple):
        for i,k in enumerate(t):
            yield from uses(k,want,path+str(i),depth+(len(t)==1))
    elif t==want+depth:yield path
body=p.D[0][0][0][0][0]
guards=sorted(uses(body,4))
ss=sorted(uses(body,2))
assert len(ss)==2 and ss[0][:-1]==ss[1][:-1]
def calculate(l,r,L,Q):
    # L,Q prefix the interior of the left and right halves.
    left=lambda s: src(L+'0'+s)
    right=lambda s: src(Q+'0'+s)
    selector=lambda n:left('00001'+'0'*n)
    decoder=lambda n:right('001'+'0'*n)
    g=left('00000')+A(l)+r
    supplied=left('0001')+A(l)+r
    i=right('00000')+A(g)+selector(0)
    k=right('0000')+R(i)+selector(1)
    d=right('000')+R(k)+selector(2)
    j=right('00')+R(d)+selector(3)+A(d)+decoder(0)
    skip=right('0')+R(j)+decoder(1)
    s=left('0000')+R(g)+right('')+R(skip)+decoder(2)
    t=left('000')+R(s)+decoder(3)
    u=left('00')+R(t)+decoder(4)
    use=lambda suffix:right('00100000'+suffix)
    bills=[l,g,i,k,d,j,skip]+[use(path)+A(j)+right('01') for path in guards]+[s,t,u]
    exits=[use(path)+A(s)+supplied for path in ss]
    assert all(count(w)==4*(count(l)+count(r))+25 for w in exits)
    return bills,exits
l,r=src('0'),src('1')
expected=[]
for n in range(3):
    paid,(l,r)=calculate(l,r,'1' if n else '0','1')
    expected.append((paid,l,r))
    print('prediction',n+1,len(paid),count(l),sum(x in ('A[','R[') for x in l))
# Only now inspect the producer output. Translate each word to a linear stream.
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'word-chain'))
import chain as supplied
def decode(n):
    for k,i in supplied.nodes[n]:
        if k=='s':yield i
        else:
            yield k+'['
            yield from decode(i)
            yield ']'
q=supplied.number(p.P)
for n,(bills,l,r) in enumerate(expected,1):
    out,words=supplied.unfold(q)
    q=supplied.at(out,supplied.OLD)
    actual=[tuple(decode(x)) for x in words]
    assert actual==bills, (n,next((i for i,(a,b) in enumerate(zip(actual,bills)) if a!=b),None))
    assert tuple(decode(supplied.at(q,'0')[0]))==l
    assert tuple(decode(supplied.at(q,'1')[0]))==r
    print('MATCH',n,'all payments and both exit binders')
print('letter counts for openings 2,3,4,6,9,12,16:',[(32*8**(n-1)-25)//7 for n in (2,3,4,6,9,12,16)])
