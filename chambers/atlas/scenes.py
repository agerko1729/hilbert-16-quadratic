"""Build the finite and boundary data for the phase portraits with interval arithmetic."""
from pathlib import Path
from collections import Counter
import argparse
import json
import sys
import math
import csv

def make(a,row,key,weak):
    F = [[int(row[f+k]) for k in ('00','10','01','20','11','02')] for f in 'PQ']
    m,n = map(int,(row['size1'],row['size2']))
    assert a.key(F,m,n,weak) == key
    def mid(x):
        return (x.a+x.b)/(2*a.S)
    # Eliminate x with t = 41*x+y, exactly as in anc/alternativekeys.py.
    def eliminate(f):
        A,B,C,D,E,G = f
        return ([A,C,G],[B-41*C,E-82*G],[D-41*E+41**2*G])
    L,H = map(eliminate,F)
    def minor(i,j):
        return a.diff(a.prod(L[i],H[j]),a.prod(H[i],L[j]))
    u,v,w = minor(2,0),minor(2,1),minor(1,0)
    R = a.diff(a.prod(u,u),a.prod(v,w))
    zeros=[]
    for t in a.roots(R):
        x = -a.poly(u,t)/a.poly(v,t)
        y = t-41*x
        k,tag,r = 0,'',None
        if weak:
            for l in ([0,-1,1] if n==m else [0]):
                if t.has(41*l) and all(f[0]+l*f[1]+l*l*f[3]==0 for f in F):
                    x,y = a.I(l),a.I(0)
                    k,tag,r = (m,'A',0) if l==0 else (n,'B',l)
        J = a.lin(F,x,y)
        D = a.cross(*J)
        T = J[0][0]+J[1][1]
        spin=st=0
        if D.sign()>0:
            st = a.focal(F,r,k) if k else T.sign()
            if (T*T-4*D).b<0:
                spin=J[1][0].sign()
        if spin and m>n>0 and not k:
            tag,k = 'B',1
        zeros.append(dict(x=mid(x),y=mid(y),st=st,spin=spin,k=k,tag=tag,small=r is not None))
    assert sorted(d['k'] for d in zeros if d['k']) == sorted(h for h in (m,n) if h)
    assert sum(d['st']>0 for d in zeros) == int(key[3])
    assert len(zeros) == int(key[0])+int(key[1])
    for d in zeros:
        if d['k']: assert abs(d['spin'])==1
    P,Q=F
    g=[-P[5],Q[5]-P[4],Q[4]-P[3],Q[3]]
    poles=[]
    def add(x,y,stable_ratio):
        # Choose the end with positive tangential eigenvalue.
        r=math.hypot(x,y)
        for h in [1,-1]:
            poles.append(dict(x=x/r*h,y=y/r*h,st=h if stable_ratio<0 else 0,tan=h))
    if not g[3]:
        add(a.s(g[2]),0,a.s(P[3]*g[2]))
    for z in a.roots(g):
        tangent = -a.poly([g[1],2*g[2],3*g[3]],z)
        s=tangent.sign()
        add(s*mid(z),s,(a.force(F,(z,a.I(1)))[1]/tangent).sign())
    assert len(poles)==2*int(key[2])
    return dict(zeros=zeros,poles=poles,f=F,size=[m,n])

def run(anc,folder):
    sys.path.insert(0,str(anc.resolve()))
    import alternativekeys as a
    a.bits=256
    a.S=1<<a.bits
    folder.mkdir(exist_ok=True,parents=True)
    W={r['field']:r for r in a.read('weak-limits')}
    E={r['field']:r for r in a.read('integer-fields') if r['size1']=='0'}
    pages=sorted(a.read('chamber-keys'),key=lambda z:(int(z['key'][4])+int(z['key'][5]),int(z['key'][5]),z['key']))
    assert len(pages)==len({z['key'] for z in pages})==len({z['integer'] for z in pages})==261
    with (folder/'index.tsv').open('w',encoding='utf-8',newline='') as h:
        wr=csv.writer(h,delimiter='\t',lineterminator='\n')
        wr.writerow(('page','key','integer','weak_limit','size1','size2'))
        for i,z in enumerate(pages,1):
            row=W[z['weak_limit']] if z['weak_limit'] else E[z['integer']]
            z.update(make(a,row,z['key'],bool(z['weak_limit'])))
            wr.writerow([i,z['key'],z['integer'],z['weak_limit'],*z['size']])
    assert Counter(sum(z['size']) for z in pages)=={0:39,1:84,2:98,3:32,4:8}
    (folder/'scenes.json').write_text(json.dumps(pages),encoding='utf-8')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('anc',type=Path)
    p.add_argument('out',type=Path)
    args=p.parse_args()
    run(args.anc,args.out)
