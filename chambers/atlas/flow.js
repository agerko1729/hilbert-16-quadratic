/* Flow in a stereographic chart on the compactified hemisphere. */
const fs=require("node:fs");
const folder=process.argv[2], scenes=JSON.parse(fs.readFileSync(folder+"/frames.json","utf8"));
function unit(x,y) {
    let d=Math.sqrt(x*x+y*y);
    return [x/d,y/d,d]
}
function quad(r,x,y,z) {
    return z*(z*r[0]+x*r[1]+y*r[2])+x*(x*r[3]+y*r[4])+y*y*r[5]
}
const dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
function field(s,x,y) {
    let r=x*x+y*y, m=s.power||1, z=m==1?1-r:(1-r)**m/.91**(m-1), a=quad(s.G[0],2*x,2*y,z), b=quad(s.G[1],2*x,2*y,z);
    let d=2*m*(x*a+y*b)/(1+(2*m-1)*r);
    return unit(a-x*d,b-y*d)
}
function rk(f,x,y,h) {
    let a=f(x,y), b=f(x+h*a[0]/2,y+h*a[1]/2),
        c=f(x+h*b[0]/2,y+h*b[1]/2), d=f(x+h*c[0],y+h*c[1]);
    return [x+h*(a[0]+2*b[0]+2*c[0]+d[0])/6,y+h*(a[1]+2*b[1]+2*c[1]+d[1])/6]
}
// For the 2+1 and 3+1 arcs, B is a strong focus with a finite orbit.
// Integrate in the direction in which B repels and detect returns to its ray.
function companion(s,ds) {
    let e=s.zeros.find(p=>p.tag=="B"&&!p.small)
    if(!e)return [];
    let [x,y]=e.pt, f=(X,Y)=>field(s,X,Y), point=[x+.007,y],orbit=[];
    let last=0,returns=0,hitStart=0;
    for(let j=0;j<4e6;j++) {
        let [X,Y]=point;
        let h=e.st*Math.min(ds,dist(point,e.pt)*.035);
        point=rk(f,X,Y,h);
        if((Y-y)*(point[1]-y)<=0&&point[0]>x&&e.spin*e.st*(point[1]-Y)>0&&j>hitStart+3) {
            hitStart=j;
            let a=0,b=1;
            for(let l=0;l<45;l++) {
                let t=(a+b)/2;
                if((rk(f,X,Y,t*h)[1]-y)*e.spin*e.st>0)b=t;
                else a=t
            }
            let hX=rk(f,X,Y,a*h)[0];
            if(Math.abs(hX-last)<1e-10&&returns>1) {
                if(orbit.length<8)throw Error("Short orbit");
                orbit.push([hX,y]);
                return e.st<0?orbit.reverse():orbit
            }
            last=hX;returns++;
            orbit=[[hX,y]];
        }
        if(!(point[0]**2+point[1]**2<1))break;
        if(returns)orbit.push(point)
    }
    throw Error("No convergence "+s.key+" "+returns+" "+last)
}
function exterior(s) {
    let a=companion(s,.0006);
    if(!a.length)return a;
    let b=companion(s,.0003);
    let err=dist(a[0],b[0]);
    let maxR=c=>c.reduce((h,p)=>Math.max(h,Math.hypot(...p)),0);
    const delta=Math.abs(maxR(a)-maxR(b));
    console.log(s.weak_limit, maxR(b),delta,err);
    if(err>1e-6||delta>.0005||maxR(b)>.97)throw Error("Return did not converge: "+err);
    return b
}
function grid() {
    const g=Array.from({length:400},()=>[]);
    const m=v=>Math.max(0,Math.min(19,Math.floor((1+v)*10)));
    return {
        put(p){g[m(p[0])+20*m(p[1])].push(p)},
        touch([x,y],r,id=-Infinity){
            let low=m(x-r),high=m(x+r),yr=m(y+r),d=r*r;
            for(let b=m(y-r);b<=yr;b++)for(let a=low;a<=high;a++){
                let db=g[20*b+a];
                for(let k=0;k<db.length;k++){
                    let p=db[k];
                    if((p[0]-x)**2+(p[1]-y)**2<d&&Math.abs(id-(p[2]??0))>.06)return true
                }
            }
            return false
        }
    }
}
function flow(s,cycle) {
    let used=grid(),paths=[];
    const f=(x,y)=>field(s,x,y);
    for(let i=0;i<cycle.length;i+=12)used.put(cycle[i])
    const near=(x,y)=>s.zeros.some(p=>(p.pt[0]-x)**2+(p.pt[1]-y)**2<.024**2);
    function each(seed,local,sign){
        let [x,y]=seed,points=[],t=0;
        while(points.length<1300) {
            let a=f(x,y),h=.011;
            if(!Number.isFinite(a[0]))break;
            let v;
            for(;;) {
                v=rk(f,x,y,h*sign);
                const b=f(v[0],v[1]);
                if(dist(a,b)<.12&&dist(v,[x,y])>h*.996&&Math.abs(a[2]-b[2])<.38*a[2])break;
                h/=2;if(h<.000035)return points
            }
            t+=h*sign;
            [x,y]=v;
            if(x*x+y*y>.981**2||near(x,y)||used.touch(v,.031)||local.touch(v,.027,t))break;
            local.put([x,y,t]);
            points.push(v)
        }
        return points
    }
    // Deterministic seeds, with secondary seeds beside the accepted lines.
    let seeds=[[0,0],[.26,.12],[-.16,-.27]];
    for(const z of s.zeros)if(z.spin)seeds.push([z.pt[0]+.095,z.pt[1]]);
    for(let j=0;j<1300;j++) {
        let r=Math.sqrt((j+.5)/1300);
        seeds.push([r*Math.cos(2.39996323*j),r*Math.sin(2.39996323*j)])
    }
    const next=[];
    let i=0,k=0;
    while(k<next.length||i<seeds.length) {
        let v=k<next.length?next[k++]:seeds[i++];
        if(v[0]**2+v[1]**2>.968**2||near(v[0],v[1])||used.touch(v,.057))continue;
        const local=grid();local.put([v[0],v[1],0]);
        let right=each(v,local,1),left=each(v,local,-1);
        let path=[...left.reverse(),v,...right];
        if(path.length<12||path.reduce((t,p,i)=>t+(i?dist(p,path[i-1]):0),0)<.12)continue;
        for(let p of path)used.put(p);
        for(let j=3;j<path.length;j+=10){
            let [x,y]=path[j],a=f(x,y);
            next.push([x+.069*a[1],y-.069*a[0]],[x-.069*a[1],y+.069*a[0]])
        }
        paths.push(path)
    }
    return paths
}
function thin(points,tolerance) {
    const out=[];
    function branch(i,j){
        let a=points[i],b=points[j],dx=b[0]-a[0],dy=b[1]-a[1],sq=dx*dx+dy*dy,m=-1,best=tolerance**2;
        for(let k=i+1;k<j;k++){
            let x=points[k][0]-a[0],y=points[k][1]-a[1];
            let f=sq?Math.max(0,Math.min(1,(x*dx+y*dy)/sq)):0;
            let d=(x-dx*f)**2+(y-dy*f)**2;
            if(d>best){best=d;m=k}
        }
        if(m===-1){out.push(b);return}
        branch(i,m);branch(m,j)
    }
    if(points.length){
        out.push(points[0]);branch(0,points.length-1)
    }
    return out.map(p=>p.map(x=>Math.round(x*1e6)/1e6))
}

const file=fs.openSync(folder+"/flow.jsonl","w");
for(let s of scenes){
    let cycle=exterior(s), curves=flow(s,cycle);
    fs.writeSync(file,JSON.stringify({key:s.key,
        cycle:thin(cycle,.00015),lines:curves.map(c=>thin(c,.0004))})+"\n")
}
fs.closeSync(file)
