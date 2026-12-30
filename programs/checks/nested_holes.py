"""High-precision float check (not part of the proof).  Repeated mirror holes: a vertex star -> every crease replaced by N parallel folds,
tip reflected -> the new vertices (tip, boundary vertices) -> again, to a given depth, on random branches.
At every vertex: a frame c with all rays strictly on one side exists (LP), a positive equilibrium exists (LP), the new sheet closes and is isometric."""
import sys,random
import numpy as np
from mpmath import mp,mpf,sin,cos,tan,acos,atan2,sqrt,pi,matrix
from scipy.optimize import linprog
mp.dps=150
add=lambda a,b:[x+y for x,y in zip(a,b)];sub=lambda a,b:[x-y for x,y in zip(a,b)];mul=lambda t,a:[t*x for x in a];dot=lambda a,b:sum(x*y for x,y in zip(a,b));nr=lambda a:sqrt(dot(a,a))
cross=lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];unit=lambda a:mul(1/nr(a),a);perp=lambda e:[-e[1],e[0]]
def paper(G):      # unfold the star
    a=[acos(dot(G[k],G[(k+1)%len(G)])) for k in range(len(G))];t=mpf(0);e=[]
    for x in a:e.append([cos(t),sin(t)]);t+=x
    return e,t-2*pi
def frame(e,G):
    n=len(G);N=[unit(cross(G[k],G[(k+1)%n])) for k in range(n)];m=[mpf(0)]*3
    for v in N:m=add(m,v)
    m=unit(m);u=unit(sub(G[0],mul(dot(G[0],m),m)));v=cross(m,u);H=[[dot(g,u),dot(g,v),dot(g,m)] for g in G]
    L=[nr(h[:2]) for h in H];w=[h[2]/l for h,l in zip(H,L)];th=max(abs(x) for x in w);A=[[float(h[0]/l),float(h[1]/l)] for h,l in zip(H,L)]
    # refine reference plane by LP: s*(w/th - l.x) >= margin
    best=None
    for s in(1,-1):
        r=linprog([0,0,-1],A_ub=[[s*a[0],s*a[1],1] for a in A],b_ub=[s*float(x/th) for x in w],bounds=[(-9,9),(-9,9),(None,None)])
        if r.status==0 and (best is None or -r.fun>best[0]):best=(-r.fun,s,r.x[:2])
    def flatframe():
        mg,s,l=best;c=unit(add(m,add(mul(-th*mpf(l[0]),u),mul(-th*mpf(l[1]),v))));return mg,mul(mpf(s),c),th,min(dot(cross(G[k],G[(k+1)%n]),c) for k in range(n))>0
    if th>mpf(1)/2 or best is None or not flatframe()[3]:      # steep vertex: LP for c in space, G_k.c>0 and (G_k x G_k+1).c>0
        C=[[float(x) for x in g] for g in G]+[[float(x) for x in cross(G[k],G[(k+1)%n])] for k in range(n)];bb=None
        for s in(1,-1):
            sg=[1]*n+[s]*n;r=linprog([0,0,0,-1],A_ub=[[-q*x for x in a]+[float(np.linalg.norm(a))] for q,a in zip(sg,C)],b_ub=[0]*2*n,bounds=[(-1,1)]*3+[(None,None)])
            if r.status==0 and (bb is None or -r.fun>bb[0]):bb=(-r.fun,s,r.x[:3])
        mg,s,x=bb;return mg,unit([mpf(t) for t in x]),mpf(1),mg>0
    return flatframe()
def step(G,rho,N):
    e,err=paper(G);n=len(G);mg,c,th,ok=frame(e,G)
    if not(ok and mg>0):return None,mg,th,err,None
    r=linprog([0]*n+[-1],A_eq=[[float(x[0]) for x in e]+[0],[float(x[1]) for x in e]+[0],[1]*n+[0]],b_eq=[0,0,1],A_ub=[[-float(i==k) for i in range(n)]+[1] for k in range(n)],b_ub=[0]*n,bounds=[(0,1)]*n+[(None,None)])
    if r.status or -r.fun<=0:return None,mg,th,err,-r.fun
    D=[mpf(x) for x in r.x[:n]]         # make the equilibrium exact in two entries
    k1=int(np.argmax(r.x[:n]));k2=max((k for k in range(n) if k!=k1),key=lambda k:abs(float(e[k1][0]*e[k][1]-e[k1][1]*e[k][0])))
    sx=sum(D[k]*e[k][0] for k in range(n) if k not in(k1,k2));sy=sum(D[k]*e[k][1] for k in range(n) if k not in(k1,k2));de=e[k1][0]*e[k2][1]-e[k1][1]*e[k2][0]
    D[k1]=(-sx*e[k2][1]+sy*e[k2][0])/de;D[k2]=(-e[k1][0]*sy+e[k1][1]*sx)/de
    size=th*th*rho;D=[size*x for x in D]
    # crease lines: paper a+t e, space A+t G ; facet i lies between crease i and i+1, translated by u_i
    lines=[];ui=[mpf(0),mpf(0)]
    for k in range(n):
        g=G[k];f0=unit(sub(G[(k-1)%n],mul(dot(G[(k-1)%n],g),g)));f1=unit(sub(G[(k+1)%n],mul(dot(G[(k+1)%n],g),g)))  # in-facet normals to the crease, pointing into facets k-1 and k
        t0=mul(mpf(-1),f0);ph=acos(dot(t0,f1));nn=unit(sub(f1,mul(cos(ph),t0)));R=D[k]/(2*tan(ph/2)-2*N*tan(ph/2/N))
        ek=e[k];ep=perp(ek);side=2*R*tan(ph/2/N);y=-R*tan(ph/2);P=mul(y,t0);py=y  # start on facet k-1
        pos=add(P,mul(side/2,t0));yy=y+side/2
        for q in range(N):
            lines.append((add(ui,mul(yy,ep)),ek,pos,g,(k,q)))
            a=(q+1)*ph/N;tq=add(mul(cos(a),t0),mul(sin(a),nn));pos=add(pos,mul(side,tq));yy+=side
        ui=add(ui,mul(-D[k],ep))
    p=[mpf(0)]*2;H=mpf(1);cc=mul(H,c)
    H=th;cc=mul(H,c)          # hole of size about 1
    V=[]
    for a,ek,A,g,lab in lines:
        q=sub(A,cc);r_=sub(a,p);t=(dot(q,q)-dot(r_,r_))/(2*(dot(ek,r_)-dot(g,q)));V.append((add(a,mul(t,ek)),add(A,mul(t,g)),ek,g,t))
    M=len(V);iso=max(abs(nr(sub(V[i][0],V[(i+1)%M][0]))-nr(sub(V[i][1],V[(i+1)%M][1]))) for i in range(M))
    star=all(V[i][0][0]*V[(i+1)%M][0][1]-V[i][0][1]*V[(i+1)%M][0][0]>0 for i in range(M)) and all(v[4]>0 for v in V)
    if not star:return None,mg,th,(err,iso,'not star-shaped'),-r.fun
    out=[]
    for i in range(M):
        m,X=V[i][0],V[i][1];out.append([unit(sub(V[(i+1)%M][1],X)),unit(sub(cc,X)),unit(sub(V[i-1][1],X)),V[i][3]])
    tip=[unit(sub(v[1],cc)) for v in V]
    return (out,tip),mg,th,max(abs(err),iso,nr(ui)),-r.fun
def miura(g,b):
    g,b=g*pi/180,b*pi/180;a=cos(g)/cos(b);h=sqrt(1-a*a);return [[a,mpf(0),h],[cos(b),sin(b),mpf(0)],[-a,mpf(0),h],[cos(b),-sin(b),mpf(0)]]
def flat(name,d):       # bundle vertices of the equal-length unit, exact cone obtained by adjusting one height
    S=dict(P0=[(-1.25+.25,-.20384613),None]);z=(-.25,-.10192306659103,.32380260304057,.56894594391222)
    def P(nm,j):
        b=.5**j
        if nm=='P0':return (j+z[0],z[1]*b,0.)
        if nm=='P1':return (j+z[2],z[3]*b,(13/12-z[2]/16+z[3]-1.5)*b*b)
        i=int(nm[1:]);return (float(j),(i+.5)*b,((i+.5)**2/2-1/24)*b*b)
    nb={'P0':[('P0',1),('P1',1),('P1',0),('P0',-1)],'P1':[('P1',1),('B1',1),('B1',0),('P1',-1),('P0',-1),('P0',0)],'B1':[('B2',1),('B3',1),('B2',0),('P1',-1),('P1',0)],'B2':[('B4',1),('B5',1),('B3',0),('B1',-1),('B1',0)]}[name]
    o=P(name,0);v=[[mpf(x-y) for x,y in zip(P(*q),o)] for q in nb]
    def mk(t):
        G=[unit([a[0],a[1],d*(a[2]+(t if i==0 else 0))]) for i,a in enumerate(v)];return G
    t=mp.findroot(lambda t:paper(mk(t))[1]/d**2,(mpf(0),mpf(10)**-3),tol=mpf(10)**-250);return mk(t)
if __name__=="__main__":
    rng=random.Random(int(sys.argv[1]));N=int(sys.argv[2]);rho=mpf(sys.argv[3]);depth=int(sys.argv[4])
    import time;t0=time.time()
    starts={'Miura 65/35':miura(65,35),'Miura 80/15':miura(80,15)};starts.update({'%s d=%s'%(n,d):flat(n,mpf(d)) for n in('P0','P1','B1','B2') for d in('0.05','0.002')})
    for nm,G in starts.items():
        if len(sys.argv)>5 and sys.argv[5] not in nm:continue
        stat=[[] for _ in range(depth+1)];bad=[]
        for branch in range(3 if len(sys.argv)<7 else int(sys.argv[6])):
            cur=G
            for lev in range(depth+1):
                res,mg,th,err,eq=step(cur,rho**(3**lev),N);stat[lev].append((mg,eq))
                if res is None:bad.append((lev,hist if lev else [],'%.1e'%mg,'%.1e'%(eq or -1),str(err)[-20:]));break
                out,tip=res;e_=float(err);assert e_<1e-90,e_
                if branch==0 and lev<depth:          # all new vertices at this level: frame and equilibrium
                    pass
                kind='tip' if rng.random()<.35 else 'edge';hist=(hist if lev else [])+[kind];cur=tip if kind=='tip' else rng.choice(out)
        print(nm,'| margin(frame), min equilibrium weight by generation:',[('%.1e'%min(a for a,_ in x),'%.1e'%min((b if b is not None else -1) for _,b in x)) for x in stat if x],'| failures',bad,'| %.0fs'%(time.time()-t0),flush=True)
