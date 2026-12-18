"""Place each portrait in an orientation-preserving affine chart before compactification."""
import numpy as np
from itertools import combinations
from decimal import Decimal as D, localcontext
import json
from pathlib import Path
import sys

def matrix_choices(inf):
    yield np.eye(2),0
    for v in np.eye(2):
        for j in (0.7,0.45,0.25,0.1,0.04,0.015,0.004,0.001):
            yield np.eye(2)+(j-1)*np.outer(v,v),abs(np.log(j))
    for p,q in combinations(inf[::2],2):
        if p@q<0:q=-q
        if np.linalg.norm(p-q)>.6:continue
        v=(p+q)/np.linalg.norm(p+q)
        w=np.array([-v[1],v[0]])
        for j in np.linalg.norm(p-q)*np.array([.45,.85,1.6,2.8,4.8,7]):
            if j<1:yield j*np.outer(v,v)+np.outer(w,w),abs(np.log(j))

def frames(ps):
    z=np.array([[d['x'],d['y']] for d in ps['zeros']]).reshape((-1,2))
    e=np.array([[d['x'],d['y']] for d in ps['poles']])
    groups=list(combinations(np.arange(len(z)),2))
    if len(z)<2:
        origins=z.copy() if len(z) else np.zeros((1,2))
    else:
        subsets=[k for j in range(len(z),0,-1) for k in combinations(range(len(z)),j)]
        origins=np.array([z[list(k)].mean(axis=0) for k in subsets])
    for A,penalty in matrix_choices(e):
        v=e@A.T
        v/=np.linalg.norm(v,axis=1)[:,None]
        arc=min(np.linalg.norm(q-p) for p,q in combinations(v,2))
        if groups:
            spans=[np.linalg.norm(A@(z[l]-z[r])) for l,r in groups]
            sc=np.geomspace(.07*min(spans),1.1*max(spans),37)
        else:
            F=np.array(ps['f'],dtype=float)
            scale=max(1,np.max(abs(F[:,:3])))/max(1,np.max(abs(F[:,3:])))
            sc=np.array([scale**(1 if len(z) else .5)*0.65])
        arr=((z-origins[:,None,:])@A.T)[:,None,:,:]/sc[None,:,None,None]
        w=arr/(1+np.sqrt(1+(arr**2).sum(axis=-1,keepdims=True)))
        dist=np.full(w.shape[:2],arc)
        crowd=np.zeros_like(dist)
        if len(z):
            r=np.linalg.norm(w,axis=-1)
            dist=np.minimum(dist,(1-r.max(axis=-1))*1.9)
            t=np.linalg.norm(w[:,:,:,None,:]-v,axis=-1)
            dist=np.minimum(dist,t.min(axis=(-1,-2)))
            crowd+=(np.linalg.norm(w.mean(axis=-2),axis=-1)**2)+np.mean((r-.4)**2,axis=-1)
        for l,r in groups:
            dist=np.minimum(dist,np.linalg.norm(w[:,:,l]-w[:,:,r],axis=-1))
        sat=np.minimum(dist,0.36)
        score=np.log(sat)+0.16*np.minimum(arc,0.7)-0.06*penalty-0.4*crowd
        a,b=np.unravel_index(score.argmax(),score.shape)
        yield (score[a,b],dist[a,b],A/sc[b],origins[a],w[a,b],v)

def transformed(F,M,offset):
    # Evaluate the new coefficients in high precision before tracing in doubles.
    with localcontext() as ctx:
        ctx.prec=75
        a,b,c,d=map(D,M.ravel().tolist())
        det=a*d-b*c
        assert det>0
        ux,uy,vx,vy=d/det,-c/det,-b/det,a/det
        x,y=map(D,offset.tolist())
        def row(f):
            z,l,m,p,q,r=map(D,f)
            X,Y=l+2*p*x+q*y,m+q*x+2*r*y
            return [z+x*(l+p*x)+y*(m+q*x+r*y),
                X*ux+Y*uy,X*vx+Y*vy,p*ux**2+q*ux*uy+r*uy**2,
                2*p*ux*vx+q*(ux*vy+uy*vx)+2*r*uy*vy,p*vx**2+q*vx*vy+r*vy**2]
        U,V=map(row,F)
        R=[[g*x+h*y for x,y in zip(U,V)] for g,h in [(a,b),(c,d)]]
        scale=max(abs(v) for r in R for v in r)
        return [[float(t/scale) for t in r] for r in R]

def run(folder):
    frameset=json.loads((folder/'scenes.json').read_text())
    for j,s in enumerate(frameset,1):
        _,gap,M,origin,w,v=max(frames(s),key=lambda x:x[0])
        s.update(gap=float(gap),map=M.tolist(),o=origin.tolist(),G=transformed(s['f'],M,origin))
        for e,k in zip(s['zeros']+s['poles'],list(w)+list(v)):e['pt']=k.tolist()
        if s['size'][0]>s['size'][1]>0:
            # Compress large finite orbits without merging them with the rim.
            s['power']=12
            for e in s['zeros']:
                q=np.array(e['pt'])
                r=np.linalg.norm(q)
                if not r: continue
                target=r/(1-r*r)
                lo,hi=0,1
                for _ in range(55):
                    t=(lo+hi)/2
                    if t*.91**11<target*(1-t*t)**12: lo=t
                    else:hi=t
                e['pt']=(q*(lo/r)).tolist()
        if gap<.105:print(j,s['weak_limit'] or s['integer'],gap)
    print('Minimum separation score',min(s['gap'] for s in frameset))
    (folder/'frames.json').write_text(json.dumps(frameset),encoding='utf-8')

if __name__=='__main__':run(Path(sys.argv[1]))
