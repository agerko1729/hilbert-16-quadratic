"""Check pagination, index, labels and the computed companion curves."""
from pathlib import Path
from collections import Counter
import sys
import json
import math
import csv
from pypdf import PdfReader

def winding(c,pt):
    vs = [complex(x-pt[0],y-pt[1]) for x,y in c]
    ds = [v/u for u,v in zip(vs,vs[1:]+vs[:1])]
    return round(sum(math.atan2(x.imag,x.real) for x in ds)/(2*math.pi))

folder,pdf = map(Path,sys.argv[1:])
scenes=json.loads((folder/'frames.json').read_text())
traces=[json.loads(t) for t in (folder/'flow.jsonl').read_text().splitlines()]
with (folder/'index.tsv').open() as f:
    index=list(csv.DictReader(f,delimiter='\t'))
reader=PdfReader(pdf,strict=True)
assert not reader.metadata.author
assert len(reader.pages)==len(scenes)==len(traces)==len(index)==261
assert len(set(r['key'] for r in index))==261
counts=Counter()
for n,(page,s,t,d) in enumerate(zip(reader.pages,scenes,traces,index),1):
    assert int(d['page'])==n
    assert d['key']==s['key']==t['key']
    text=page.extract_text()
    for v in (s['integer'],s['key'],s['weak_limit'],'%03d / 261'%n):
        assert v in text,(n,v)
    assert len(t['lines'])>=15
    A,B=s['size']
    counts[A+B]+=1
    curve=t['cycle']
    assert bool(curve)==(A>B>0)
    if curve:
        assert max(math.hypot(*x) for x in curve)<.91
        assert math.dist(curve[0],curve[-1])<1e-5
        for p in s['zeros']:
            assert winding(curve,p['pt'])==(p['spin'] if p['tag']=='B' else 0)
    assert len(s['poles']) in (2,6)
assert counts=={0:39,1:84,2:98,3:32,4:8}
assert sum(len(x) for x in reader.outline if isinstance(x,list))==261
print('Checked',len(index),'pages, with cycle counts',dict(counts))
