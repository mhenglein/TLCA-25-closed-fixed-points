"""Post-verdict comparison only. Run at pin from repo root with -B."""
import sys,json,hashlib,subprocess
from pathlib import Path
assert __debug__
pin='779e9762f19ac47d5ebc4315a6453ad8c396325a'
here=Path(__file__).parent
files=Path('experiments/resolution')
for name in ['payments.py','heights.py','walk_words.py']:
    path=files/name
    assert path.read_bytes()==subprocess.check_output(['git','show',pin+':'+str(path)])
sys.path.insert(0,str(files.resolve()))
import payments as p
def enc(t):
    if type(t)==int:return str(t)+'.'
    assert isinstance(t,tuple)
    return ('L' if len(t)==1 else 'A')+''.join(map(enc,t))
def hashterm(t):return hashlib.sha256(enc(t).encode()).hexdigest()
raw=json.loads((here/'raw.json').read_text())
traces=json.loads((here/'traces.json').read_text())
x=p.candidate(18)
start=p.field(36,x)
data=dict(K=p.KEY,B=p.B,P=p.P,D=p.D,D18=p.decoder(18),x=x,c=p.delay(36,p.KEY),
          d=p.delay(18,p.KEY),Y=p.Y,Fcx=start,T=p.field(18,p.Y))
assert raw=={n:enc(t) for n,t in data.items()}
print('MATCH',len(raw),'raw terms')
def compare(arm,t,marks):
    for step,s in zip(traces[arm],marks,strict=True):
        assert hashterm(t)==step['src']
        assert s=={m.translate(str.maketrans('LbR','001')) for m in step['marks']}
        t=p.round_at(t,s)
        assert hashterm(t)==step['dst']
    print('MATCH',arm,len(traces[arm]),'rounds, all marks and endpoints')
    return t
def right():
    for k in reversed(range(18)):
        yield p.disjoint(p.field(19+k,p.candidate(k+1)),p.field(18+k,p.candidate(k)))
assert compare('left',x,p.path(x,p.B,p.D,p.P))==compare('right',start,right())==data['T']
