"""Vector atlas. Run after scenes.py, frames.py and flow.js."""
from pathlib import Path
import sys
import bisect
import json
import math as m
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

W,H=792,601
CX,CY,R=266,296,221
LEFT,RIGHT=531,754
NAVY='#153447'
MUTED='#4E6574'
LIGHT='#E1E8ED'
FLOW='#6895AD'
HEAD='#2D6481'
SOURCE='#BF4828'
SINK='#08766E'
SADDLE='#6F427B'
WHITE='#FFFFFF'
BOLD='Helvetica-Bold'
SANS='Helvetica'
MONO='Courier-Bold'

def fill(color): c.setFillColor(HexColor(color))
def pen(color,w):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)

def text(x,y,line,size=11,font=SANS,color=NAVY,align='l'):
    fill(color)
    c.setFont(font,size)
    {'l':c.drawString,'r':c.drawRightString,'c':c.drawCentredString}[align](x,y,line)

def upper(x,y,s,color=MUTED,size=8.8,tracking=1.1):
    c.saveState()
    t=c.beginText(x,y)
    t.setFont(BOLD,size)
    t.setFillColor(HexColor(color))
    t.setCharSpace(tracking)
    t.textOut(s)
    c.drawText(t)
    c.restoreState()

def rule(y,l=LEFT,r=RIGHT):
    pen(LIGHT,.83)
    c.line(l,y,r,y)

def polyline(points,filled=False):
    t=c.beginPath()
    t.moveTo(*points[0])
    for p in points[1:]: t.lineTo(*p)
    if filled: t.close()
    c.drawPath(t,fill=int(filled),stroke=int(not filled))

def point(p): return (round(CX+R*p[0],2),round(CY+R*p[1],2))

def arrow(x,y,vx,vy,col,size):
    h=m.hypot(vx,vy)
    if h==0:return
    u,v=size*vx/h,size*vy/h
    fill(col)
    polyline([(x+.65*u,y+.65*v),(x-.5*u-.42*v,y-.5*v+.42*u),
              (x-.26*u,y-.26*v),(x-.5*u+.42*v,y-.5*v-.42*u)],True)

def path_arrows(P,color,size,step,seed=.5):
    pos=[0]
    for p,q in zip(P,P[1:]):pos.append(pos[-1]+m.dist(p,q))
    n=max(1,round(pos[-1]/step))
    for i in range(n):
        target=pos[-1]*(i+seed)/n
        j=bisect.bisect_right(pos,target)
        if j==len(pos):continue
        x,y=P[j-1]
        u,v=P[j][0]-x,P[j][1]-y
        t=(target-pos[j-1])/(pos[j]-pos[j-1])
        arrow(x+t*u,y+t*v,u,v,color,size)

def eq(x,y,st):
    fill(WHITE);c.circle(x,y,4.9,stroke=0,fill=1)
    if st>0:
        pen(SOURCE,1.65)
        c.circle(x,y,3.25,stroke=1,fill=1)
    elif st<0:
        fill(SINK);c.circle(x,y,4,stroke=0,fill=1)
    else:
        pen(SADDLE,1.85)
        for d in [-3,3]:c.line(x-3,y-d,x+3,y+d)

def cycle_col(st):return SINK if st>0 else SOURCE
def style(st,width):
    pen(cycle_col(st),width)
    if st<0: c.setDash(4,2.8)
    else:c.setDash()

def labels(points,orbit):
    avoid=[(point(z['pt']),7) for z in points]
    avoid.extend((p,4.7) for p in orbit)
    for z in points:
        if not z.get('tag'):continue
        x,y=point(z['pt'])
        def candidates():
            for radius in (14,17,20,25,29):
                for j in range(16):
                    theta=(j+2)*m.pi/8
                    q=(x+radius*m.cos(theta),y+radius*m.sin(theta))
                    room=min(R-m.dist(q,(CX,CY))-3,min(m.dist(q,p)-e for p,e in avoid))
                    yield (min(6.7,room)-.02*j-.04*radius,q,room)
        _,(a,b),room=max(candidates())
        assert room>=5.8
        avoid.append(((a,b),7))
        pen(MUTED,.55);c.line(x,y,a,b)
        eq(x,y,z['st'])
        fill(NAVY);pen(WHITE,.4);c.circle(a,b,6.4,stroke=1,fill=1)
        text(a,b-2.7,z['tag'],7.9,BOLD,WHITE,'c')

def disk(s,t):
    pen('#334F63',1.3);fill('#FAFCFD')
    c.circle(CX,CY,R,stroke=1,fill=1)
    for j,path in enumerate(t['lines']):
        arr=[point(k) for k in path]
        pen(FLOW,.68)
        polyline(arr)
        path_arrows(arr,HEAD,4.4,98,.25+.5*((.618034*j)%1))
    orbit=[point(k) for k in t['cycle']]
    if orbit:
        signs=[z['st'] for z in s['zeros'] if z['tag']=='B']
        st,=signs
        style(st,2.15);polyline(orbit);c.setDash()
        path_arrows(orbit,cycle_col(st),6.3,108)
    # Each oriented end with positive tangential derivative sends
    # both boundary arcs away from it.
    a=sorted((m.atan2(z['pt'][1],z['pt'][0]),z['tan']) for z in s['poles'])
    for j,(x,v) in enumerate(a):
        y,w=a[(j+1)%len(a)]
        assert v==-w
        d=(y-x)%(2*m.pi)
        n=max(1,round(d*R/175))
        for i in range(n):
            theta=x+(i+.5)*d/n
            t,u=m.cos(theta),m.sin(theta)
            arrow(*point((t,u)),-u*v,t*v,NAVY,min(6.6,.42*d*R))
    z=s['zeros']+s['poles']
    for k in z:eq(*point(k['pt']),k['st'])
    labels(z,orbit)
    caption="Numerical flow at the weak limit" if s['weak_limit'] else "Numerical flow of the integer field"
    text(CX,49,caption,10.6,SANS,MUTED,'c')

def nest(z,x,y,r):
    st=z['st'];k=z['k']
    for i in range(k):
        u=r*m.sqrt((1+i)/k)
        style(st,1.65)
        c.circle(x,y,u,stroke=1,fill=0);c.setDash()
        for theta in (.6+i*.48,.6+i*.48+m.pi):
            v,w=m.cos(theta),m.sin(theta)
            arrow(x+u*v,y+u*w,-w*z['spin'],v*z['spin'],cycle_col(st),6.9)
        st=-st
    eq(x,y,z['st'])
    text(x,y-17,z['tag'],9.5,BOLD,NAVY,'c')

def nest_panel(s):
    z=sorted((z for z in s['zeros'] if z['k']),key=lambda d:d['tag'])
    upper(LEFT,500,'CYCLE NESTS')
    text(RIGHT,500,'Schematic',10,SANS,MUTED,'r')
    rule(489)
    if len(z)==1:
        nest(z[0],(LEFT+RIGHT)/2,400,66)
    else:
        nest(z[0],LEFT+52,401,46)
        nest(z[1],RIGHT-52,401,46)
    for i,(name,st) in enumerate([('Attracting',1),('Repelling',-1)]):
        x=LEFT+12+i*117
        style(st,1.55);c.line(x,303,x+22,303);c.setDash()
        arrow(x+15,303,1,0,cycle_col(st),5.4)
        text(x+30,299.5,name,10.8,SANS,NAVY)

def expression(f):
    out=''
    for v,n in zip(f,['','x','y','x²','xy','y²']):
        if not v:continue
        sign=(' + ' if v>0 else ' - ') if out else ('' if v>0 else '-')
        out+=sign+('' if abs(v)==1 and n else str(abs(v)))+n
    return out or '0'

def field_panel(s):
    upper(LEFT,500,'INTEGER FIELD')
    rule(489)
    for j,q in enumerate(('x','y')):
        y=445-j*77
        text(LEFT+12,y,'d'+q+' / dt',11,'Times-Italic',MUTED)
        value=expression(s['f'][j])
        font='Times-Italic'
        size=min(19,202/c.stringWidth(value,font,1))
        text(LEFT+12,y-27,value,size,font)
def counts(s):
    upper(LEFT,251,'EQUILIBRIA')
    if s['weak_limit']:
        text(RIGHT,251,'After unfolding',10,SANS,MUTED,'r')
    rule(240)
    u,v=LEFT+139,RIGHT-22
    text(u,218,'Plane',10,BOLD,MUTED,'c')
    text(v,218,'Rim',10,BOLD,MUTED,'c')
    for j,(label,st) in enumerate([('Source',1),('Sink',-1),('Saddle',0)]):
        y=186-34*j
        rule(y-13)
        eq(LEFT+11,y+4,st)
        text(LEFT+27,y,label,12)
        for x,k in [(u,'zeros'),(v,'poles')]:
            n=sum(p['st']==st for p in s[k])
            text(x,y,str(n),12,MONO,NAVY if n else MUTED,'c')
    k=len(s['poles'])//2
    text(LEFT,80,('One direction' if k==1 else 'Three directions')+' at infinity',11.3,BOLD)
    text(LEFT,62,'Both ends of each direction appear on the rim.',10,SANS,MUTED)
def page(s,t,n):
    c.setLineJoin(1);c.setLineCap(1)
    title=['No periodic orbits','One periodic orbit','Two periodic orbits','Three periodic orbits','Four periodic orbits'][sum(s['size'])]
    text(38,554,title,25,'Times-Roman')
    upper(LEFT,558,'QUADRATIC FIELDS',NAVY,9.3,1.3)
    text(RIGHT,557,'%03d / 261'%n,12,MONO,NAVY,'r')
    rule(538,38,RIGHT)
    disk(s,t)
    if s['size'][0]:nest_panel(s)
    else:field_panel(s)
    counts(s)
    rule(36,38,RIGHT)
    upper(38,16,'KEY',size=7.5)
    text(69,15.2,s['key'],9.8,MONO)
    if s['weak_limit']:
        upper(238,16,'FAMILY',size=7.5)
        text(284,15.2,s['weak_limit'],9.8,MONO)
    upper(424,16,'MATCHED ROW' if s['weak_limit'] else 'INTEGER ROW',size=7.5)
    assert c.stringWidth(s['integer'],MONO,9.5)<RIGHT-501
    text(501,15.2,s['integer'],9.5,MONO)
    name='p%03d'%n
    c.bookmarkPage(name)
    if n in (1,40,124,222,254):
        c.bookmarkPage('group'+name)
        c.addOutlineEntry(title,'group'+name,level=0,closed=True)
    c.addOutlineEntry('%03d   %s'%(n,s['key']),name,level=1)
    c.showPage()
def run(folder,out):
    global c
    scenes=json.loads((folder/'frames.json').read_text('utf-8'))
    paths=[json.loads(line) for line in (folder/'flow.jsonl').open()]
    assert len(scenes)==len(paths)==261
    c=canvas.Canvas(str(out),pagesize=(W,H),invariant=1,pageCompression=1)
    c.setTitle('Planar quadratic vector fields | 261 phase portraits')
    c.setAuthor('')
    c.setSubject('Numerical compactified flow and schematic cycle nests for the chamber catalogue')
    for n,(s,t) in enumerate(zip(scenes,paths),1):
        assert s['key']==t['key']
        page(s,t,n)
    c.save()

if __name__=='__main__':run(Path(sys.argv[1]),Path(sys.argv[2]))
