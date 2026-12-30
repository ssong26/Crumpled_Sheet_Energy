"""Assembled multi-level sheet (high precision floating point, not part of the proof).
Start: Miura patch (nx x ny interior vertices) with positive equilibrium forces.  One step: every crease -> n parallel equal folds (inscribed
prism, shift D_E = rho*force), every interior vertex -> hole (tip c, fan).  New positive forces from the explicit formula (Lemma on the fan).
Repeat.  rho is chosen with the help of a double-precision separation estimate G; the decision is D1+D2, a direct test of the sheet itself.
Every force used here is one global set, folds are parallel; K tests the cones for independent forces.  Not included: doubling rows.
Usage: assemble3.py gamma beta nx ny n1,n2,n3 eps1,eps2,eps3
Separate checks at every level:
 E1 bundle exists: folds of every bundle in order, width small against the hole, every fold longer than the two holes it joins
 E2 same bundle at both ends (one set of lines is used; E2 = holes at both ends cut the lines in the right order)
 I  isometry: every edge length and every facet diagonal, paper against space;  C closing of the paper (shift field, forces)
 S  local injectivity: around every vertex the new sheet is a one-to-one graph over the plane nu^perp (proper local homeomorphism)
 K  cones for independent forces at the two ends exist
 D1 star of every interior vertex is a one-to-one graph   D2 no two facets without common vertex meet (250 digits)
 F  new forces positive on every crease, balanced at every vertex"""
import sys,time
import numpy as np
from mpmath import mp,mpf,sin,cos,tan,acos,atan2,sqrt,pi
from pathlib import Path;sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from nested_holes import add,sub,mul,dot,nr,cross,unit,perp,frame as frame0
mp.dps=260
def frame(e,G):
    """direction c with G_k.c>0 and (G_k x G_k+1).c of one sign; float LP first, then checked in full precision; if that fails, all extreme rays of the cone in full precision"""
    m=len(G)
    def test(c):
        w=[dot(cross(G[k],G[(k+1)%m]),c) for k in range(m)];return min(dot(g,c) for g in G)>0 and (all(x>0 for x in w) or all(x<0 for x in w))
    try:
        mg,c,th,ok=frame0(e,G)
        if ok and mg>1e-7 and test(c):return mg,c,max(dot(g,c) for g in G),True
    except (ZeroDivisionError,TypeError,ValueError):pass
    C0=[cross(G[k],G[(k+1)%m]) for k in range(m)]
    for s in(1,-1):
        A=[unit(g) for g in G]+[unit(mul(mpf(s),x)) for x in C0];rays=[]
        for i in range(len(A)):
            for j in range(i):
                r=cross(A[i],A[j]);l=nr(r)
                if l<mpf(10)**-150:continue
                r=mul(1/l,r)
                for q in(1,-1):
                    if all(q*dot(a,r)>=0 for k,a in enumerate(A) if k not in(i,j)):rays.append(mul(mpf(q),r))
        if len(rays)>=3:
            c=[mpf(0)]*3
            for r in rays:c=add(c,r)
            c=unit(c)
            if test(c):return float(min(dot(a,c) for a in A)),c,max(dot(g,c) for g in G),True
    return 0,None,mpf(1),False
def miura_patch(g,b,nx,ny):
    g,b=g*pi/180,b*pi/180;a=cos(g)/cos(b);h=sqrt(1-a*a);P={};X={}
    A=[[mpf(0)]*3];B=[[mpf(0)]*3];pb=[[mpf(0)]*2]
    for i in range(nx+1):A.append(add(A[-1],[a,mpf(0),h if i%2 else -h]))
    for j in range(ny+1):
        s=1 if j%2 else -1;B.append(add(B[-1],[s*cos(b),sin(b),mpf(0)]));pb.append(add(pb[-1],[s*cos(g),sin(g)]))
    idx=lambda i,j:(i,j)
    for i in range(nx+2):
        for j in range(ny+2):P[i,j]=add([mpf(i),mpf(0)],pb[j]);X[i,j]=add(A[i],B[j])
    F=[[(i,j),(i+1,j),(i+1,j+1),(i,j+1)] for i in range(nx+1) for j in range(ny+1)]
    I={(i,j) for i in range(1,nx+1) for j in range(1,ny+1)};W={}
    for j in range(1,ny+1):
        # x-component of the two zigzag edges at row j: up edge s_up, down edge -(s_down)
        su=1 if j%2 else -1;k=2*su*cos(g);c=mpf(1)+2*nx*cos(g)   # force on (i,j)-(i+1,j): c_{i} ; balance c_i - c_{i-1} + k*1 = 0
        for i in range(nx+1):W[(i,j),(i+1,j)]=c;c-=k
    for i in range(1,nx+1):
        for j in range(ny+1):W[(i,j),(i,j+1)]=mpf(1)
    return P,X,F,I,W
class Sheet:
    def __init__(s,P,X,F,I,W):
        s.P,s.X,s.F,s.I,s.W=P,X,F,I,W;s.L={}
        for f,c in enumerate(F):
            for q in range(len(c)):s.L[c[q-1],c[q]]=f          # facet to the left of the directed edge
        s.nb={}
        for v in I:                                            # ccw neighbours
            st=[(a if a[0]==v else (a[1],a[0])) for a in W if v in a] if len(I)<1 else None
        inc={}
        for (a,b) in W:inc.setdefault(a,[]).append(b);inc.setdefault(b,[]).append(a)
        for v in I:
            nx={}
            for b in inc[v]:
                f=F[s.L[v,b]];q=f.index(v);nx[b]=f[q-1]        # facet left of v->b: previous corner is the next crease ccw
            r=[inc[v][0]]
            while len(r)<len(inc[v]):r.append(nx[r[-1]])
            assert nx[r[-1]]==r[0] and len(set(r))==len(r);s.nb[v]=r
def isometry(S):
    w=mpf(0)
    for c in S.F:
        for i in range(len(c)):
            for k in range(i):
                a=nr(sub(S.P[c[i]],S.P[c[k]]));w=max(w,abs(nr(sub(S.X[c[i]],S.X[c[k]]))/a-1))
    return w
def balance(S):
    w=mpf(0)
    for v in S.I:
        t=[mpf(0)]*2;m=mpf(0)
        for b in S.nb[v]:
            om=S.W[(v,b)] if (v,b) in S.W else S.W[b,v];t=add(t,mul(om,unit(sub(S.P[b],S.P[v]))));m=max(m,om)
        w=max(w,nr(t)/m)
    return w
def step(S,n,eps,log,shrink=mpf(1)):
    T=[time.time()];P,X=S.P,S.X;nor=[unit(cross(sub(X[c[1]],X[c[0]]),sub(X[c[2]],X[c[1]]))) for c in S.F]
    fr={};sizes={};rat=mpf(0);mg_min=9
    Wd=lambda a,b:S.W[(a,b)] if (a,b) in S.W else S.W[b,a]
    ph={}
    for (a,b) in S.W:ph[a,b]=2*mp.asin(nr(sub(nor[S.L[a,b]],nor[S.L[b,a]]))/2);ph[b,a]=ph[a,b]
    failframe=0
    for v in S.I:
        G=[unit(sub(X[b],X[v])) for b in S.nb[v]];e=[unit(sub(P[b],P[v])) for b in S.nb[v]];m=len(G)
        mg,c,th,ok=frame(e,G)
        if not(ok and mg>0):failframe+=1;continue
        cs=[abs(dot(cross(e[k]+[mpf(0)],e[(k+1)%m]+[mpf(0)]),[0,0,1])) for k in range(m)]
        need=mpf(0)
        for k,b in enumerate(S.nb[v]):
            t=th/(2*dot(G[k],c));wd=12*Wd(v,b)/ph[v,b]**2;need=max(need,wd/(eps*t*min(cs[k],cs[k-1])))
        fr[v]=(c,th,need);mg_min=min(mg_min,mg)
        for k,b in enumerate(S.nb[v]):rat=max(rat,need*th/(2*dot(G[k],c))/nr(sub(X[b],X[v])))
    if failframe:log('   frame fails at',failframe);return None
    rho=shrink*mpf('0.05')/rat
    # separation first: displacement bound = twice the hole radius bound (hole radius in paper <= 3*size)
    # shifts of the facets
    D={k:rho*w for k,w in S.W.items()};u={0:[mpf(0)]*2};st=[0];adjf={}
    for (a,b) in S.W:
        l,r=S.L[a,b],S.L[b,a];q=mul(-D[a,b],perp(unit(sub(P[b],P[a]))));adjf.setdefault(r,[]).append((l,q));adjf.setdefault(l,[]).append((r,mul(-1,q)))
    clos=mpf(0);Dm=max(D.values())
    while st:
        f=st.pop()
        for g,q in adjf[f]:
            t=add(u[f],q)
            if g in u:clos=max(clos,nr(sub(t,u[g]))/Dm)
            else:u[g]=t;st.append(g)
    # bundles
    B={};wmax=mpf(0);psum=mpf(0)
    for (a,b) in S.W:
        l,r=S.L[a,b],S.L[b,a];g=unit(sub(X[b],X[a]));e=unit(sub(P[b],P[a]));nl,nrr=nor[l],nor[r]
        f1=cross(nl,g);t0=cross(nrr,g)                         # unit, in facet l pointing away from the crease; travel direction in facet r towards it
        if dot(f1,sub(add(*[X[x] for x in S.F[l][:2]]),mul(2,X[a])))+dot(f1,sub(add(*[X[x] for x in S.F[l][2:4]]) if len(S.F[l])>3 else mul(2,X[S.F[l][2]]),mul(2,X[a])))<0:f1=mul(-1,f1);t0=mul(-1,t0)
        p_=ph[a,b];nn=unit(sub(f1,mul(cos(p_),t0)));R=D[a,b]/(2*tan(p_/2)-2*n*tan(p_/2/n));side=2*R*tan(p_/2/n);y=-R*tan(p_/2)
        pos=mul(y+side/2,t0);yy=y+side/2;base=add(P[a],u[r]);pp=perp(e);ln=[]
        for q in range(n):
            ln.append((add(base,mul(yy,pp)),e,add(X[a],pos),g));al=(q+1)*p_/n;pos=add(pos,mul(side,add(mul(cos(al),t0),mul(sin(al),nn))));yy+=side
        # exact tangency to facet l: last fold must lie in the plane of l, first in the plane of r
        psum=max(psum,abs(dot(sub(ln[-1][2],X[a]),nl))/D[a,b],abs(dot(sub(ln[0][2],X[a]),nrr))/D[a,b],abs(dot(sub(ln[-1][0],add(P[a],u[l])),pp)-dot(sub(ln[-1][2],X[a]),f1))/D[a,b])
        B[a,b]=ln
    NP,NX,NW,NI,NF={}, {}, {}, set(),[];zz={}
    star=graph=0;kfail=0;smin=mpf('inf');foldmin=mpf('inf');cnt=0;disp={};fmin=mpf('inf');wr=mpf(0);loopc=mpf(0)
    for v in S.I:
        c,th,need=fr[v];sg=need*rho;cc=add(X[v],mul(sg*th,c));nbs=S.nb[v]
        p=add(P[v],u[S.L[nbs[-1],v]] if False else u[S.L[v,nbs[-1]]]);cid=('c',cnt);cnt+=1;NP[cid]=p;NX[cid]=cc;NI.add(cid);ring=[]
        for b in nbs:
            key=(v,b) if (v,b) in B else (b,v);rng=range(n) if key[0]==v else range(n-1,-1,-1);s=1 if key[0]==v else -1
            for q in rng:
                pa,e,sa,g=B[key][q];A=sub(sa,cc);a2=sub(pa,p);z=(dot(A,A)-dot(a2,a2))/(2*(dot(e,a2)-dot(g,A)))
                m=('m',key,q,v);m=(key,q,s);NP[m]=add(pa,mul(z,e));NX[m]=add(sa,mul(z,g));NI.add(m);zz[key,q,s]=z
                ring.append((m,mul(s,e),mul(s,g),Wd(v,b)/n,b))
        M=len(ring);ref=c
        # projected graph test
        tu=unit(sub(ring[0][2],mul(dot(ring[0][2],ref),ref)));tv=cross(ref,tu);pr=lambda x:(dot(x,tu),dot(x,tv));cx=lambda a,b:a[0]*b[1]-a[1]*b[0]
        q3=[pr(sub(NX[r[0]],cc)) for r in ring];gd=[pr(r[2]) for r in ring];turn=mpf(0);turng=mpf(0);sgn=None;okk=True
        ori=1 if cx(q3[0],q3[1])>0 else -1;pt=[sub(NP[r[0]],p) for r in ring];tp=mpf(0)
        for i in range(M):
            k=(i+1)%M;d=(q3[k][0]-q3[i][0],q3[k][1]-q3[i][1]);same=ring[i][4]==ring[k][4]
            v1=ori*cx(q3[i],q3[k]);v2=ori*cx(gd[i],gd[k]);v3=ori*cx(gd[i],d);v4=ori*cx(gd[k],d);v5=cx(pt[i],pt[k])
            if not(v1>0 and v3>0 and v4>0 and (same or v2>0)):okk=False
            if not v5>0:star+=1
            turn+=atan2(v1,q3[i][0]*q3[k][0]+q3[i][1]*q3[k][1]);tp+=atan2(v5,dot(pt[i],pt[k]))
            turng+=mpf(0) if same else atan2(v2,gd[i][0]*gd[k][0]+gd[i][1]*gd[k][1])
            smin=min(smin,v5/(nr(pt[i])*nr(pt[k])))
        if not okk or abs(turn-2*pi)>mpf(10)**-20 or abs(turng-2*pi)>mpf(10)**-20:graph+=1
        if abs(tp-2*pi)>mpf(10)**-20:star+=1
        rad=max(nr(x) for x in pt);disp[v]=max(rad,sg*th)*2
        # forces: affine functions outside, value at p
        af=[mpf(0)]*2;hc=mpf(0);out=[];val=[]
        for (m,e,g,w,b) in ring:
            val.append(dot(af,sub(NP[m],p))+hc);nu=perp(e);af=add(af,mul(w,nu));hc-=w*dot(nu,sub(NP[m],p));out.append(hc)
        wm=max(r[3] for r in ring);loopc=max(loopc,nr(af)/wm,abs(hc)/(wm*rad))
        lo=max(out);hi=mpf('inf');sp=[]
        def ingrad(i,kap):      # gradient inside triangle (p,m_i,m_i+1): value kap at p
            k=(i+1)%M;a,b=pt[i],pt[k];dt=cx(a,b);fa,fb=val[i]-kap,val[k]-kap;return [(fa*b[1]-fb*a[1])/dt,(a[0]*fb-b[0]*fa)/dt]
        for i in range(M):
            nu=perp(unit(pt[i]));s0=dot(sub(ingrad(i,mpf(0)),ingrad(i-1,mpf(0))),nu);s1=dot(sub(ingrad(i,mpf(1)),ingrad(i-1,mpf(1))),nu)-s0;sp.append((s0,s1))
            if s1<0:hi=min(hi,-s0/s1)
            elif s1>0:lo=max(lo,-s0/s1)
        if not hi>lo:kfail+=1;continue
        kap=lo+(hi-lo)*mpf('0.3') if hi<mpf('inf') else lo+wm*rad
        for i in range(M):
            k=(i+1)%M;a,b=pt[i],pt[k];Lg=nr(sub(b,a));dist=cx(a,b)/Lg;be=(kap-out[i])/dist
            NW[ring[i][0],ring[k][0]]=be;NW[cid,ring[i][0]]=sp[i][0]+kap*sp[i][1];fmin=min(fmin,be/wm,(sp[i][0]+kap*sp[i][1])/wm)
            NF.append([cid,ring[i][0],ring[k][0]])
    # bundle existence / order
    bad=0;gap=mpf('inf');wl=mpf(0)
    for (a,b),ln in B.items():
        L=nr(sub(X[b],X[a]))
        for q in range(n):
            if b not in S.I:
                m=((a,b),q,-1);NP[m]=add(ln[q][0],mul(L,ln[q][1]));NX[m]=add(ln[q][2],mul(L,ln[q][3]));zz[(a,b),q,-1]=L
            if a not in S.I:
                m=((a,b),q,1);NP[m]=ln[q][0];NX[m]=ln[q][2];zz[(a,b),q,1]=mpf(0)
            z1,z2=zz[(a,b),q,1],zz[(a,b),q,-1];gap=min(gap,(z2-z1)/L)
            if not(z2>z1 and (a not in S.I or z1>0) and (b not in S.I or z2<L)):bad+=1
            NW[((a,b),q,1),((a,b),q,-1)]=S.W[a,b]/n
        wl=max(wl,nr(sub(ln[-1][0],ln[0][0]))/L)
        for q in range(n-1):NF.append([((a,b),q,1),((a,b),q,-1),((a,b),q+1,-1),((a,b),q+1,1)])
    for f in S.F:
        poly=[]
        for q in range(len(f)):
            v,pv,nx=f[q],f[q-1],f[(q+1)%len(f)]
            for x,y,first in((pv,v,0),(v,nx,1)):
                if (x,y) in B:poly.append(((x,y),n-1,1 if first else -1))
                elif (y,x) in B:poly.append(((y,x),0,-1 if first else 1))
            if (pv,v) not in B and (v,pv) not in B and (v,nx) not in B and (nx,v) not in B:
                k=('k',f[0],v);poly.append(k);NP[k]=add(P[v],u[S.L[pv,v]]);NX[k]=X[v]
        NF.append(poly)
    # planarity+paper orientation of the remaining facets
    pol=0
    for c in NF:
        q=[NP[x] for x in c]
        for i in range(len(c)):
            a,b,d=q[i-2],q[i-1],q[i]
            if (b[0]-a[0])*(d[1]-b[1])-(b[1]-a[1])*(d[0]-b[0])<=0:pol+=1
    # rename
    ids={x:i for i,x in enumerate(NP)};R=Sheet({ids[k]:x for k,x in NP.items()},{ids[k]:x for k,x in NX.items()},[[ids[x] for x in c] for c in NF],{ids[x] for x in NI},{(ids[a],ids[b]):w for (a,b),w in NW.items()})
    gs=separation(S,disp)
    if gs[1]!='inf' and float(gs[1])<2 and shrink==1:log('  (separation/displacement %s at rho %s: rho reduced and step repeated)'%(gs[1],mp.nstr(rho,3)));return step(S,n,eps,log,shrink*mpf(max(float(gs[1]),1e-7))/3)
    f=lambda x:mp.nstr(x,3)
    log('  creases replaced %d, holes %d, folds per bundle %d, rho %s'%(len(B),len(S.I),n,f(rho)))
    log('  E  bundles that do not exist (order/length): %d; tangency error/D %s; max width/length %s; shortest remaining fold/length %s'%(bad,f(psum),f(wl),f(gap)))
    log('  C  closing of shifts/D %s, of forces %s'%(f(clos),f(loopc)))
    log('  S  holes not star-shaped: %d (min sin of fan angle %s); vertices where the new sheet is not a one-to-one graph: %d; frame margin %.1e'%(star,f(smin),graph,mg_min))
    log('  G  facet pairs without common vertex: %d, min distance/(allowed displacement) = %s, (double precision, only used to choose rho)'%gs[:2])
    log('  F  holes without positive forces: %d; min force/bundle force %s'%(kfail,f(fmin)))
    log('  new sheet: %d vertices, %d creases, %d facets; facets not convex on paper: %d'%(len(R.P),len(R.W),len(R.F),pol))
    ok=not(bad or star or graph or kfail or pol)
    log('  isometry error %s   new force balance %s   (%.0fs)   LEVEL %s'%(f(isometry(R)),f(balance(R)) if not kfail else '-',time.time()-T[0],'OK' if ok else 'FAILED'))
    return R if ok else None
def separation(S,disp):
    ids=sorted(S.P);ix={v:i for i,v in enumerate(ids)};hi=np.array([[float(x) for x in S.X[v]] for v in ids]);lo=np.array([[float(x-mpf(float(x))) for x in S.X[v]] for v in ids])
    tri=[];par=[]
    for f,c in enumerate(S.F):
        for k in range(1,len(c)-1):tri.append([ix[c[0]],ix[c[k]],ix[c[k+1]]]);par.append(f)
    tri=np.array(tri);par=np.array(par);fd=np.array([max([float(disp[v]) for v in c if v in disp] or [0]) for c in S.F])
    vs=[set(c) for c in S.F];nf=len(S.F);share=np.zeros((nf,nf),bool);byv={}
    for f,c in enumerate(S.F):
        for v in c:byv.setdefault(v,[]).append(f)
    for v,l in byv.items():share[np.ix_(l,l)]=True
    n=len(tri);best=np.inf;npairs=0;inter=0
    for i in range(n):
        J=np.arange(i+1,n);J=J[~share[par[i],par[J]]]
        if not len(J):continue
        npairs+=len(J);o=tri[i][0]
        A=(hi[tri[i]]-hi[o])+(lo[tri[i]]-lo[o]);Q=(hi[tri[J]]-hi[o])+(lo[tri[J]]-lo[o]);al=2*(fd[par[i]]+fd[par[J]])
        # quick bound: boxes
        g=np.maximum(0,np.maximum(Q.min(1)-A.max(0),A.min(0)-Q.max(1)));lb=np.sqrt((g**2).sum(1));m=lb<best*al
        if not m.any():continue
        Q=Q[m];al=al[m];d,x=tridist(np.repeat(A[None],len(Q),0),Q);inter+=int(x.sum());best=min(best,float((d/al).min()))
    return (npairs,'%.3g'%best if best<np.inf else 'inf',inter)
def segdist(p,q,r,s):
    d1=q-p;d2=s-r;w=p-r;a=(d1*d1).sum(-1);e=(d2*d2).sum(-1);f=(d2*w).sum(-1);c=(d1*w).sum(-1);b=(d1*d2).sum(-1);den=a*e-b*b
    s_=np.where(den>1e-14*a*e,np.clip((b*f-c*e)/np.where(den==0,1,den),0,1),0);t=(b*s_+f)/e;t2=np.clip(t,0,1);s_=np.where(t2!=t,np.clip((b*t2-c)/a,0,1),s_)
    return np.linalg.norm(w+d1*s_[...,None]-d2*t2[...,None],axis=-1)
def ptri(p,T):
    a,b,c=T[:,0],T[:,1],T[:,2];n=np.cross(b-a,c-a);nn=(n*n).sum(-1);ins=np.ones(len(p),bool)
    for x,y in((a,b),(b,c),(c,a)):ins&=(np.cross(y-x,p-x)*n).sum(-1)>=0
    return np.where(ins,np.abs(((p-a)*n).sum(-1))/np.sqrt(nn),np.inf)
def pierce(p,q,T):
    a,b,c=T[:,0],T[:,1],T[:,2];vol=lambda w,x,y,z:(np.cross(x-w,y-w)*(z-w)).sum(-1)
    s1,s2=vol(a,b,c,p),vol(a,b,c,q);t=[vol(p,q,a,b),vol(p,q,b,c),vol(p,q,c,a)];return (s1*s2<0)&(((t[0]>0)&(t[1]>0)&(t[2]>0))|((t[0]<0)&(t[1]<0)&(t[2]<0)))
def tridist(A,B):
    d=np.full(len(A),np.inf);x=np.zeros(len(A),bool)
    for i in range(3):
        for k in range(3):d=np.minimum(d,segdist(A[:,i],A[:,(i+1)%3],B[:,k],B[:,(k+1)%3]))
        d=np.minimum(d,np.minimum(ptri(A[:,i],B),ptri(B[:,i],A)));x|=pierce(A[:,i],A[:,(i+1)%3],B)|pierce(B[:,i],B[:,(i+1)%3],A)
    return d,x
def cones(S,rho,log):
    """every vertex takes its own multiple lam_v of the (balanced) forces; the crease then needs a rotation (D-D')/L; does the tangent circular cone exist?"""
    import random
    R=random.Random(1);lam={v:mpf(R.uniform(.5,2)) for v in S.P};bad=0;wr=mpf(0);nor=[unit(cross(sub(S.X[c[1]],S.X[c[0]]),sub(S.X[c[2]],S.X[c[1]]))) for c in S.F];wl=mpf(0);fm=mpf(9)
    for (a,b),w in S.W.items():
        L=nr(sub(S.X[b],S.X[a]));f=2*mp.asin(nr(sub(nor[S.L[a,b]],nor[S.L[b,a]]))/2);need=rho*w*abs(lam[a]-lam[b])/L;g=pi/3
        r=mp.atan(sin(g)*mp.cot(f/2));om=atan2(sin(g),cos(g)*sin(r));mx=2*g-2*om*sin(r);bad+=not need<mx;wr=max(wr,need/f**2);wl=max(wl,24*rho*w/f**2/L);fm=min(fm,f)
    log('  K  cones for independent forces at the two ends: %d creases, %d cones do not exist, max rotation/fold^2 %s, max width/length %s, smallest fold %s'%(len(S.W),bad,mp.nstr(wr,3),mp.nstr(wl,3),mp.nstr(fm,3)))
    return bad
def direct(S,log,workers=1,part=0):
    """direct proof-like check of injectivity of the sheet itself: star of every interior vertex + every pair of facets without common vertex"""
    t0=time.time();bad=0;mm=mpf(9)
    for v in S.I:
        G=[unit(sub(S.X[b],S.X[v])) for b in S.nb[v]];e=[unit(sub(S.P[b],S.P[v])) for b in S.nb[v]];m=len(G);mg,c,th,ok=frame(e,G);mm=min(mm,mg)
        if not ok:bad+=1;continue
        tu=unit(sub(G[0],mul(dot(G[0],c),c)));tv=cross(c,tu);q=[(dot(g,tu),dot(g,tv)) for g in G]
        w=[q[k][0]*q[(k+1)%m][1]-q[k][1]*q[(k+1)%m][0] for k in range(m)];o_=1 if w[0]>0 else -1;w=[o_*x for x in w];tr=sum(atan2(w[k],q[k][0]*q[(k+1)%m][0]+q[k][1]*q[(k+1)%m][1]) for k in range(m))
        if not(ok and mg>0 and all(x>0 for x in w) and abs(tr-2*pi)<mpf(10)**-20 and all(dot(g,c)>0 for g in G)):bad+=1
    log('  D1 star of every interior vertex is a one-to-one graph: %d vertices, %d fail, smallest margin %.1e (%.0fs)'%(len(S.I),bad,mm,time.time()-t0))
    import gmpy2;gmpy2.get_context().precision=880;cv=lambda x:gmpy2.mpfr(mp.nstr(x,255))
    ids=sorted(S.X);ix={v:i for i,v in enumerate(ids)};XX=[[cv(x) for x in S.X[v]] for v in ids];XF=np.array([[float(x) for x in r] for r in XX])
    FF=[[ix[v] for v in c] for c in S.F];nf=len(FF);lo=np.array([XF[c].min(0) for c in FF]);hi=np.array([XF[c].max(0) for c in FF]);byv={}
    for f,c in enumerate(FF):
        for v in c:byv.setdefault(v,[]).append(f)
    # unit float normals from exact arithmetic for a fast separating plane test with float margin
    def nrm(c):
        a,b,d=XX[c[0]],XX[c[1]],XX[c[2]];n=cross(sub(b,a),sub(d,a));l=gmpy2.sqrt(dot(n,n));return [x/l for x in n]
    N=[nrm(c) for c in FF];Nf=np.array([[float(x) for x in n] for n in N]);off=np.array([float(dot(n,XX[c[0]])) for n,c in zip(N,FF)])
    mx=max(map(len,FF));IDX=np.array([c+[c[-1]]*(mx-len(c)) for c in FF]);cnt=[0,0,0];hit=[]
    side=lambda n,p,c:[dot(n,sub(XX[v],p)) for v in c]
    for f in range(part,nf,workers):
        nb=set(g for v in FF[f] for g in byv[v]);J=np.flatnonzero(((lo[f+1:]<=hi[f]+1e-13)&(hi[f+1:]>=lo[f]-1e-13)).all(1))+f+1
        cnt[0]+=nf-f-1
        if not len(J):continue
        d=XF[IDX[J]]@Nf[f]-off[f];sep=(d>1e-13).all(1)|(d<-1e-13).all(1);J=J[~sep]
        if not len(J):continue
        d=np.einsum('jk,vk->jv',Nf[J],XF[FF[f]])-off[J][:,None];sep=(d>1e-13).all(1)|(d<-1e-13).all(1);J=J[~sep]
        for g in J:
            if g in nb:continue
            cnt[1]+=1;s1=side(N[f],XX[FF[f][0]],FF[g])
            if min(s1)>0 or max(s1)<0:continue
            s2=side(N[g],XX[FF[g][0]],FF[f])
            if min(s2)>0 or max(s2)<0:continue
            # both cross the other's plane: intervals on the common line
            cnt[2]+=1;ln=cross(N[f],N[g])
            def iv(c,s):
                t=[]
                for i in range(len(c)):
                    a,b=s[i-1],s[i]
                    if a==0:t.append(dot(ln,sub(XX[c[i-1]],XX[FF[f][0]])))
                    if a*b<0:t.append(dot(ln,sub(add(XX[c[i-1]],mul(a/(a-b),sub(XX[c[i]],XX[c[i-1]]))),XX[FF[f][0]])))
                return min(t),max(t)
            a,b=iv(FF[g],s1);c_,d_=iv(FF[f],s2)
            if not(b<c_ or d_<a):hit.append((f,int(g)))
    return bad,cnt,hit,time.time()-t0
def dw(k):return direct(GS,(lambda *a:print(*a,flush=True)) if k==0 else (lambda *a:None),4,k)
def rho2(S):      # admissible forces scale for the next step: width/length <= 1e-3 for every crease
    nor=[unit(cross(sub(S.X[c[1]],S.X[c[0]]),sub(S.X[c[2]],S.X[c[1]]))) for c in S.F]
    return min(nr(sub(S.X[b],S.X[a]))*(2*mp.asin(nr(sub(nor[S.L[a,b]],nor[S.L[b,a]]))/2))**2/(24*w) for (a,b),w in S.W.items())*mpf('0.01')
step.rho2=rho2
if __name__=='__main__':
    a=sys.argv;log=lambda *x:print(*x,flush=True)
    log('== Miura',a[1],a[2],'patch',a[3],'x',a[4],' folds',a[5],' eps',a[6])
    S=Sheet(*miura_patch(mpf(a[1]),mpf(a[2]),int(a[3]),int(a[4])));log('start: force balance',mp.nstr(balance(S),3),'isometry',mp.nstr(isometry(S),3))
    for lev,(n,e) in enumerate(zip(a[5].split(','),a[6].split(','))):
        log(' LEVEL %d'%(lev+1));S=step(S,int(n),mpf(e),log)
        if S is None:break
        cones(S,mpf(10)**-1*step.rho2(S),log)
        import multiprocessing as mpp;W=4 if len(S.F)>2000 else 1
        SS=S
        if W==1:r=[direct(S,log)]
        else:
            globals()['GS']=S;pool=mpp.get_context('fork').Pool(W);r=pool.map(dw,range(W));pool.close()
        c=[sum(x[1][k] for x in r) for k in range(3)];h=sum((x[2] for x in r),[])
        log('  D2 all %d facet pairs: %d undecided in double precision and without common vertex, compared with 250 digits; %d needed the interval test; INTERSECTING: %d   (%.0fs)'%(c[0],c[1],c[2],len(h),max(x[3] for x in r)))

