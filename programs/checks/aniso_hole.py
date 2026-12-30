"""Lemma 11 and Lemma 12 on concrete admissible vertices of any aspect ratio a=t/l (150 digits; float check, NOT part of the proof).
Start: a vertex of the scaling family U=(l X, t Y, theta t W) whose angle sum is exactly 2 pi (one height is solved for).  Every crease -> N parallel folds,
shift D=rho tau theta^2 a |E| with positive balanced tau; tip at c = v + theta t nu.  Checked at the tip and at EVERY hole vertex:
 good vertex: some nu with G.nu>0, (G x G').nu of one sign, one turn (search in the scaled coordinates (X,Y,W));   Lemma 12: explicit forces positive.
Separately: the bundles exist (folds in order, width against hole), isometry, Gamma star-shaped."""
import sys
from nested_holes import *
import numpy as np
def base(name):
    if name=='Miura':return [(1,0,1),(.4,1,0),(-1,0,1),(.4,-1,0)]
    z=(-.25,-.10192306659103,.32380260304057,.56894594391222)
    def P(nm,j):
        b=.5**j
        if nm=='P0':return (j+z[0],z[1]*b,0.)
        if nm=='P1':return (j+z[2],z[3]*b,(13/12-z[2]/16+z[3]-1.5)*b*b)
        i=int(nm[1:]);return (float(j),(i+.5)*b,((i+.5)**2/2-1/24)*b*b)
    nb={'P0':[('P0',1),('P1',1),('P1',0),('P0',-1)],'P1':[('P1',1),('B1',1),('B1',0),('P1',-1),('P0',-1),('P0',0)],'B1':[('B2',1),('B3',1),('B2',0),('P1',-1),('P1',0)],'B2':[('B4',1),('B5',1),('B3',0),('B1',-1),('B1',0)]}[name]
    o=P(name,0);return [tuple(x-y for x,y in zip(P(*q),o)) for q in nb]
def tilt(S):     # max-min over l of W-l.X, S scaled directions
    A=np.array([[float(x) for x in s] for s in S]);r=linprog([0,0,-1],A_ub=np.c_[A[:,:2],np.ones(len(A))],b_ub=A[:,2],bounds=[(-50,50)]*2+[(None,None)]);return -r.fun,r.x[:2]
def good(G,l,t,th):   # G: unit space directions, scaled frame given by l,t,th
    S=[]
    for g in G:
        s=[g[0]/l,g[1]/t,g[2]/(th*t)];n=sqrt(s[0]**2+s[1]**2);S.append([x/n for x in s])
    best=(-9,None)
    for sg in(1,-1):
        m,q=tilt([[s[0],s[1],sg*s[2]] for s in S])
        if m>best[0]:best=(m,unit([-mpf(q[0])*th*t/l*1,-mpf(q[1])*th,mpf(sg)]) if sg==1 else unit([-mpf(q[0])*th*t/l,-mpf(q[1])*th,mpf(-1)]))
    nu=best[1];k=len(G);w=[dot(cross(G[i],G[(i+1)%k]),nu) for i in range(k)]
    ang=[mp.atan2(s[1],s[0]) for s in S];tot=sum(((ang[(i+1)%k]-ang[i]+pi)%(2*pi))-pi for i in range(k))
    return min(dot(g,nu) for g in G)>0 and (all(x>0 for x in w) or all(x<0 for x in w)) and abs(abs(tot)-2*pi)<1e-20,best[0]
def run(name,a,big,rho,N,kap=mpf('0.1')):
    l,t=(mpf(1),mpf(a)) if a<=1 else (1/mpf(a),mpf(1));th=mpf(big)/max(1,mpf(a));S=base(name);n=len(S)
    mk=lambda q:[unit([l*mpf(s[0]),t*mpf(s[1]),th*t*(mpf(s[2])+(q if i==0 else 0))]) for i,s in enumerate(S)]
    q=mp.findroot(lambda q:paper(mk(q))[1]/(th**2*t/l),(mpf(0),mpf(10)**-3),tol=mpf(10)**-240);assert abs(q)<.2;G=mk(q);e,err=paper(G)
    S=[(s[0],s[1],s[2]+(float(q) if i==0 else 0)) for i,s in enumerate(S)];mg,lt=tilt(S);nu=unit([-mpf(lt[0])*th*t/l,-mpf(lt[1])*th,mpf(1)])
    E=[sqrt((l*mpf(s[0]))**2+(t*mpf(s[1]))**2+(th*t*mpf(s[2]))**2) for s in S]
    r=linprog([0]*n+[-1],A_eq=[[s[0] for s in S]+[0],[s[1] for s in S]+[0],[1]*n+[0]],b_eq=[0,0,1],A_ub=[[-float(i==k) for i in range(n)]+[1] for k in range(n)],b_ub=[0]*n,bounds=[(0,1)]*n+[(None,None)])
    D=[rho*th**2*t/l*mpf(x)*ee for x,ee in zip(r.x[:n],E)]
    # exact balance in two entries; scaled paper directions
    k1=int(np.argmax(r.x[:n]));k2=max((k for k in range(n) if k!=k1),key=lambda k:abs(S[k1][0]*S[k][1]-S[k1][1]*S[k][0]))
    sx=sum(D[k]*e[k][0] for k in range(n) if k not in(k1,k2));sy=sum(D[k]*e[k][1] for k in range(n) if k not in(k1,k2));de=e[k1][0]*e[k2][1]-e[k1][1]*e[k2][0]
    D[k1]=(-sx*e[k2][1]+sy*e[k2][0])/de;D[k2]=(-e[k1][0]*sy+e[k1][1]*sx)/de;assert min(D)>0
    lines=[];ui=[mpf(0)]*2;width=0
    for k in range(n):
        g=G[k];f0=unit(sub(G[k-1],mul(dot(G[k-1],g),g)));f1=unit(sub(G[(k+1)%n],mul(dot(G[(k+1)%n],g),g)));t0=mul(mpf(-1),f0);ph=acos(dot(t0,f1));nn=unit(sub(f1,mul(cos(ph),t0)))
        R=D[k]/(2*tan(ph/2)-2*N*tan(ph/2/N));assert R>0;ek=e[k];ep=perp(ek);side=2*R*tan(ph/2/N);yy=-R*tan(ph/2)+side/2;pos=mul(yy,t0)
        for q_ in range(N):
            lines.append((add(ui,mul(yy,ep)),ek,pos,g,D[k]/N));al=(q_+1)*ph/N;pos=add(pos,mul(side,add(mul(cos(al),t0),mul(sin(al),nn))));yy+=side
        ui=add(ui,mul(-D[k],ep))
    assert nr(ui)<mpf(10)**-120
    c=mul(th*t,nu);V=[];M=len(lines)
    for p0,ek,A,g,om in lines:
        q_=sub(A,c);x=(dot(q_,q_)-dot(p0,p0))/(2*(dot(ek,p0)-dot(g,q_)));V.append((add(p0,mul(x,ek)),add(A,mul(x,g)),ek,g,om,x))
    ratio=0
    for k in range(n):
        A=V[k*N][0];B=V[k*N+N-1][0];ratio=max(ratio,float(sqrt((sub(A,B)[0]/1)**2+sub(A,B)[1]**2)/nr(A)))
    iso=max(abs(nr(sub(V[i][0],V[i-1][0]))-nr(sub(V[i][1],V[i-1][1])))/nr(sub(V[i][0],V[i-1][0])) for i in range(M))
    star=all(v[5]>0 for v in V) and all(V[i-1][0][0]*V[i][0][1]-V[i-1][0][1]*V[i][0][0]>0 for i in range(M))
    out=dict(iso=float(iso),star=star)
    if not star:return out
    tip=good([unit(sub(v[1],c)) for v in V],l,t,th);ed=[good([unit(sub(V[(i+1)%M][1],V[i][1])),unit(sub(c,V[i][1])),unit(sub(V[i-1][1],V[i][1])),V[i][3]],l,t,th) for i in range(M)]
    out.update(tip=tip[0],tipm=float(tip[1]),edge='%d/%d'%(sum(x[0] for x in ed),M),edgem=float(min(x[1] for x in ed)))
    # Lemma 12 in scaled paper coordinates
    # sheared paper frame: first axis = chart of the paper, scale by l,t (paper frame rotated so that e[0] matches S[0])
    ph0=mp.atan2(t*mpf(S[0][1]),l*mpf(S[0][0]));ro=lambda v:[(cos(ph0)*v[0]-sin(ph0)*v[1])/l,(sin(ph0)*v[0]+cos(ph0)*v[1])/t]
    m=[ro(v[0]) for v in V];g=[mpf(0)]*2;k0=mpf(0);fac=[]          # facet left of line i: gradient, const
    cr=[]
    for i,v in enumerate(V):
        d=ro(v[2]);tau=v[4]/(rho*th**2*t/l);nn=[-d[1]*tau,d[0]*tau]     # jump tau*(-beta,alpha), positive = convex
        g2=add(g,nn);k2_=k0-dot(nn,m[i]);cr.append((g,k0,g2,k2_));g,k0=g2,k2_
    clos=max(abs(g[0]),abs(g[1]),abs(k0));aa=[];beta=[]
    for i in range(M):                                             # triangle p,m_i,m_{i+1}; outside facet = cr[i][2:]
        go,ko=cr[i][2],cr[i][3];A,B=m[i],m[(i+1)%M];fa,fb=dot(go,A)+ko,dot(go,B)+ko;de=A[0]*B[1]-A[1]*B[0]
        gi=[((fa-kap)*B[1]-(fb-kap)*A[1])/de,((fb-kap)*A[0]-(fa-kap)*B[0])/de];aa.append(gi);T=sub(B,A);no=[T[1],-T[0]];beta.append(dot(sub(go,gi),no)/nr(T))
    jm=[dot(sub(aa[i],aa[i-1]),[-m[i][1],m[i][0]])/nr(m[i]) for i in range(M)]
    out.update(clos=float(clos),gamma=float(min(beta)),fan=float(min(jm)*N));return out
if __name__=='__main__':
    print('aspect sweep, rho=1e-4, folds per crease N, largest fold scale 0.05, kappa 0.1')
    for nm in('Miura','P0','P1','B1','B2'):
        for a in('1e-6','1e-3','1','1e3','1e6'):
            for N in(4,16):print(nm,a,N,{k:(v if not isinstance(v,float) else float('%.2g'%v)) for k,v in run(nm,mpf(a),.05,mpf('1e-4'),N).items()},flush=True)
    print('rho sweep, N=8')
    for nm in('Miura','P0','P1','B1','B2'):
        for a in('1e-3','1','1e3'):
            for rho in('1e-3','1e-2','3e-2','1e-1','3e-1','1'):print(nm,a,rho,{k:(v if not isinstance(v,float) else float('%.2g'%v)) for k,v in run(nm,mpf(a),.05,mpf(rho),8).items()},flush=True)
