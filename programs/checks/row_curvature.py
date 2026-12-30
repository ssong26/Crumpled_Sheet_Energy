"""High-precision float check (not part of the proof).  One half of a cylindrical fold bundle, equal-length doubling unit, rows 1..J.
Next-level displacements D_E(u) are chosen VERTEX BY VERTEX (no global stress); they prescribe a small angle defect at every vertex.
Checks: (1) the bundle with these defects exists and its scaled change is O(s) uniformly in the row;
(2) going across the bundle near the hole gives no rotation and displacement D_left = D_mid - c, c = axial sum of the next-level D on the creases crossed."""
import sys
from mpmath import mp,mpf,sin,cos,tan,acos,atan,sqrt,pi,matrix,lu_solve,atan2
mp.dps=70
phi=mpf(sys.argv[1])*pi/180;k0=int(sys.argv[2]);J=int(sys.argv[3]);j0=int(sys.argv[4]);s=mpf(sys.argv[5]);x0=mpf(sys.argv[6])
d=[phi/k0/2**j for j in range(J+2)];z=[x0*j for j in range(J+3)]
S=[mpf(a) for a in('-0.25','-0.10192306659103','0.32380260304057','0.56894594391222')]
sub=lambda a,b:[x-y for x,y in zip(a,b)];dot=lambda a,b:sum(x*y for x,y in zip(a,b));nr=lambda a:sqrt(dot(a,a))
def ang(u,a,b):p=sub(a,u);q=sub(b,u);return acos(dot(p,q)/nr(p)/nr(q))
def solve_plane(a,b,c,z_,y_):   # w with (z_,y_,w) on plane abc
    p=sub(b,a);q=sub(c,a);det=p[0]*q[1]-p[1]*q[0];A=((z_-a[0])*q[1]-(y_-a[1])*q[0])/det;B=(p[0]*(y_-a[1])-p[1]*(z_-a[0]))/det
    return a[2]+A*p[2]+B*q[2]
def bulk(rad,j,i):t=(i+mpf(1)/2)*d[j];return [z[j],rad[j]*sin(t),1-rad[j]*cos(t)]
def radii(sig):        # sig[j]: rotation of the bulk creases of segment j;  Delta_j=-2 sig_j
    rad=[None]*(J+1);rad[J]=d[J]/2/sin(d[J]/2)
    for j in range(J-1,-1,-1):
        def f(r):
            Dn=2*rad[j+1]*sin(d[j+1]/2);an=rad[j+1]*cos(d[j+1]/2);Dj=2*r*sin(d[j]/2);aj=r*cos(d[j]/2)
            return 2*atan(Dn/2/sqrt(x0**2+(r-an)**2))-2*atan((Dj-Dn)/2/sqrt(x0**2+(aj-an)**2))+2*sig[j]
        rad[j]=mp.findroot(f,(rad[j+1],rad[j+1]*(1+mpf(10)**-9)),tol=mpf(10)**-120,maxsteps=60)
    return rad
def verts(q,rad):
    V={}
    for j in range(J+1):
        for i in range(1,8):V['B%d'%i,j]=bulk(rad,j,i)
    for j in range(J+1):
        x=q[j]
        if x is None:continue
        V['P0',j]=[z[j]+x0*x[0],d[j]*x[1],mpf(0)];zz,yy=z[j]+x0*x[2],d[j]*x[3]
        V['P1',j]=[zz,yy,solve_plane(V['B1',j],V['B1',j+1],V['B2',j+1],zz,yy) if j<J else d[j]**2*(mpf(13)/12-x[2]/16+x[3]-mpf(3)/2)]
    return V
def star(u,j):   # cyclic list of neighbours (None = far point of face A direction handled separately); returns creases in order with sector angles
    B=lambda i,k:('B%d'%i,k)
    if u=='P0':r=[('P0',j+1),('P1',j+1),('P1',j),('P0',j-1)]
    if u=='P1':r=[('P1',j+1),B(1,j+1),B(1,j),('P1',j-1),('P0',j-1),('P0',j)]
    if u=='B1':r=[B(2,j+1),B(3,j+1),B(2,j),('P1',j-1),('P1',j)]
    if u=='B2':r=[B(4,j+1),B(5,j+1),B(3,j),B(1,j-1),B(1,j)]
    return r
def sectors(V,u,j):
    st=star(u,j);v=V[u,j];pts=[]
    for a in st:
        if a[1]==J+1:            # beyond the last row: creases parallel to the axis
            w=V[(u,j)] ;pts.append(None if a[0]!=u else [w[0]+1,w[1],w[2]])
        else:pts.append(V[a])
    if u=='B1' and j==J:pts=[[v[0]+1,v[1],v[2]],None]+pts[2:]
    keep=[k for k,p in enumerate(pts) if p is not None];st=[st[k] for k in keep];pts=[pts[k] for k in keep];n=len(st)
    a=[ang(v,pts[k],pts[(k+1)%n]) for k in range(n)]
    if u=='P0':              # sector of face A (plane w=0), may exceed pi
        p,q=sub(pts[-1],v),sub(pts[0],v);t=atan2(q[1],q[0])-atan2(p[1],p[0]);a[-1]=t if t>0 else t+2*pi
    return st,a
# default tensions per length (certify_mu1.py, item D); None = solved from closure
half=mpf(1)/2
TAB={'P0':{('P0',1):1,('P1',1):mpf(1)/20,('P1',0):None,('P0',-1):None},
     'P1':{('P1',1):2,('B1',1):2,('B1',0):None,('P1',-1):None,('P0',-1):1,('P0',0):half},
     'B2':{('B4',1):1,('B5',1):1,('B3',0):6,('B1',-1):None,('B1',0):None}}
def length(V,a,b):return nr(sub(V[a],V[b]))
def forces(V,sg):
    """D[u,j,neighbour,k] for rows 1..j0 from exact closure around u (midline directions), given current rotations sg"""
    F={}
    for j in range(1,j0+1):
        un=s*d[j]**3/x0
        def close(u,given,free):
            st,a=sectors(V,u,j);n=len(st);psi=mpf(0);dirs=[]
            for k in range(n):
                dirs.append(psi)
                psi+=a[k]+(sg.get((u,j)+st[k],0)+sg.get((u,j)+st[(k+1)%n],0))/2
            err=psi-2*pi
            val={}
            sx=sy=mpf(0)
            for k,c in enumerate(st):
                if c not in free:val[c]=given[c];sx+=given[c]*cos(dirs[k]);sy+=given[c]*sin(dirs[k])
            (c1,k1),(c2,k2)=[(c,k) for k,c in enumerate(st) if c in free]
            a1,b1,a2,b2=cos(dirs[k1]),sin(dirs[k1]),cos(dirs[k2]),sin(dirs[k2]);det=a1*b2-b1*a2
            val[c1]=(-sx*b2+sy*a2)/det;val[c2]=(-a1*sy+b1*sx)/det
            for c in st:F[(u,j)+c]=val[c]
            return err
        for u in('B2','P0','P1'):
            g={};fr=[]
            for (nme,dj),t in TAB[u].items():
                c=(nme,j+dj)
                if t is None:fr.append(c)
                else:g[c]=t*un*length(V,(u,j),c)
            close(u,g,fr)
        g={('B2',j+1):F['B2',j,'B4',j+1],('B3',j+1):F['B2',j,'B5',j+1],('B2',j):F['B2',j,'B1',j]}
        close('B1',g,[('P1',j-1),('P1',j)])
    return F
def rotations(V,F):
    sg={}
    for key,val in F.items():
        u,j,w,k=key
        if k==0:continue                 # segment 0 belongs to the core: constant displacement
        if u[0]==w[0]=='B' and not (u=='B2' and w=='B1' and k==j-1):
            if k==j:continue             # bulk crease inside a row: equal ends
            bs=(F['B2',j,'B4',j+1]-(F['B2',j+1,'B1',j] if j+1<=j0 else 0))/length(V,('B2',j),('B4',j+1))
            sg[key]=bs;continue
        if u=='B2' and w=='B1' and k==j-1:
            sg[key]=(val-F['B2',j-1,'B4',j])/length(V,('B2',j-1),('B4',j));continue
        o=F.get((w,k,u,j),mpf(0));sg[key]=(val-o)/length(V,(u,j),(w,k))
        if (w,k,u,j) not in F:sg[(w,k,u,j)]=-sg[key]
    return sg
def solve(kap,rad,q0):
    q=[None]*(J+1);q[J]=q0[J]
    for j in range(J,0,-1):
        def res(x):
            q[j-1]=[S[0],x[0],x[1],x[2]];V=verts(q,rad);r=[]
            for u in('P0','P1','B1'):
                st,a=sectors(V,u,j);r.append((2*pi-sum(a)-kap.get((u,j),0))*x0/d[j]**3)
            return r
        x=list(q0[j-1][1:])
        for it in range(12):
            r=res(x);A=matrix(3,3);h=mpf(10)**-25
            for c in range(3):
                y=list(x);y[c]+=h;rr=res(y)
                for i in range(3):A[i,c]=(rr[i]-r[i])/h
            dx=lu_solve(A,matrix([-t for t in r]));x=[a+b for a,b in zip(x,dx)]
            if max(abs(t) for t in dx)<mpf(10)**-38:break
        else:raise Exception('no convergence row %d'%j)
        q[j-1]=[S[0]]+x
    return q
def across(V,left):
    """develop from face A to the symmetric facet in segment 0 (left) or beyond row J; return (y of midline, slope)"""
    n=k0//2
    if left:
        rad=V['rad'];b=lambda i,j:bulk(rad,j,i)
        tri=[(V['P0',0],V['P0',1],V['P1',1]),(V['P0',0],V['P1',1],V['P1',0]),(V['P1',0],V['P1',1],b(1,1)),(V['P1',0],b(1,1),b(1,0)),(b(1,0),b(1,1),b(2,1))]
        for i in range(1,n):
            tri.append((b(i,0),b(2*i,1),b(2*i+1,1)));tri.append((b(i,0),b(2*i+1,1),b(i+1,0)));tri.append((b(i+1,0),b(2*i+1,1),b(2*i+2,1)))
        # last trapezoid used: centre at angle n d0: vertices b(n-1,0),b(n,0) / b(2n-1,1),b(2n,1)
        P2={tuple(V['P0',0]):(V['P0',0][0],V['P0',0][1]),tuple(V['P0',1]):(V['P0',1][0],V['P0',1][1])}
        for t in tri:
            kn=[p for p in t if tuple(p) in P2];nw=[p for p in t if tuple(p) not in P2]
            if not nw:continue
            a,c=kn;p=nw[0];A,C=P2[tuple(a)],P2[tuple(c)];L=nr(sub(c,a));e=[(C[0]-A[0])/L,(C[1]-A[1])/L]
            pa=sub(p,a);u=dot(pa,sub(c,a))/L;h=sqrt(dot(pa,pa)-u*u)
            # new point lies on the +y side of the line
            nn=(-e[1],e[0]) if e[0]>0 else (e[1],-e[0])
            P2[tuple(p)]=(A[0]+u*e[0]+h*nn[0],A[1]+u*e[1]+h*nn[1])
        g=lambda p:P2[tuple(p)]
        m0=[(x+y)/2 for x,y in zip(g(b(n-1,0)),g(b(n,0)))];m1=[(x+y)/2 for x,y in zip(g(b(2*n-1,1)),g(b(2*n,1)))]
        return m0[1],(m1[1]-m0[1])/(m1[0]-m0[0])
    N=n*2**J;y=V['P0',J][1];pl=['P0','P1','B1'];
    for a,c in zip(pl,pl[1:]):
        p,q=V[a,J],V[c,J];y+=sqrt((p[1]-q[1])**2+(p[2]-q[2])**2)
    side=2*V['rad'][J]*sin(d[J]/2);return y+(N-mpf(3)/2)*side-side*0+(-side*0),mpf(0)
if __name__=="__main__":
    zJ=[mpf('-0.3'),mpf('-0.38'),mpf('0.13'),mpf('0.45')]
    q0=[list(S) for _ in range(J)]+[zJ];rad=radii([mpf(0)]*(J+1))
    for j,v in zip(range(J-1,J-5,-1),[(-.19,.0918,.5176),(-.2171,.1685,.5383),(-.2041,.216,.5471),(-.184,.2435,.5523)]):q0[j]=[S[0]]+[mpf(a) for a in v]
    q=solve({},rad,q0);V=verts(q,rad);V['rad']=rad;base=q
    yl,sl=across(V,True);ye,_=across(V,False);print('no defects: left rotation %s, y_left-y_mid %s'%(mp.nstr(sl,3),mp.nstr(yl-ye,3)),' D/R=%s  2tan-phi=%s'%(mp.nstr(2*(tan(phi/2)-ye),6),mp.nstr(2*tan(phi/2)-phi,6)))
    sg={};old=None
    for it in range(25):
        F=forces(V,sg);sg=rotations(V,F)
        sb=[mpf(0)]*(J+1)
        for j in range(1,j0+1):sb[j]=sg['B2',j,'B4',j+1]
        rad=radii(sb)
        kap={}
        for key,val in sg.items():kap[key[:2]]=kap.get(key[:2],0)+val
        qn=solve(kap,rad,q);ch=max(abs(a-b) for x,y in zip(q,qn) for a,b in zip(x,y));q=qn;V=verts(q,rad);V['rad']=rad
        if ch<mpf(10)**-30:break
    print('iterations',it+1,'all D positive:',all(v>0 for v in F.values()),' min/max scaled tension by row:',[(mp.nstr(min(v/length(V,k[:2],k[2:]) for k,v in F.items() if k[1]==j)/(s*d[j]**3/x0),3),mp.nstr(max(v/length(V,k[:2],k[2:]) for k,v in F.items() if k[1]==j)/(s*d[j]**3/x0),3)) for j in range(1,j0+1)])
    print('scaled change of row j divided by s:',[mp.nstr(max(abs(a-b) for a,b in zip(x,y))/s,3) for x,y in zip(q,base)])
    yl,sl=across(V,True);ye,_=across(V,False)
    # axial sum of next-level D over creases crossed in segment 0 (one half), direction = angle with the developed midline (= z axis)
    fb=F['B2',1,'B1',0];lb=length(V,('B1',0),('B2',1));c=(k0//2-1)*2*fb*0
    ax=lambda a,b:V[b][0]-V[a][0]
    c=mpf(0)
    B0=V['B1',0];hb=sqrt(lb**2-(rad[1]*sin(d[1]/2))**2)      # height of the bulk triangle
    c+=2*(k0//2-1)*fb*hb/lb
    # edge creases: angles in the development relative to the z axis
    def dirz():
        P={};a,b_,e=V['P0',0],V['P0',1],V['P1',1];out={}
        def put(a,A,c_,C,p):
            L=nr(sub(c_,a));e=[(C[0]-A[0])/L,(C[1]-A[1])/L];pa=sub(p,a);u=dot(pa,sub(c_,a))/L;h=sqrt(dot(pa,pa)-u*u);nn=(-e[1],e[0]) if e[0]>0 else (e[1],-e[0]);return [A[0]+u*e[0]+h*nn[0],A[1]+u*e[1]+h*nn[1]]
        A0=a[:2];A1=b_[:2];Q1=put(a,A0,b_,A1,e);Q0=put(a,A0,e,Q1,V['P1',0]);R1=put(V['P1',0],Q0,e,Q1,V['B1',1])
        for nme,p,q_ in(('P0P0',A0,A1),('P0P1',A0,Q1),('P1P1',Q0,Q1),('P1B1',Q0,R1)):out[nme]=(q_[0]-p[0])/sqrt((q_[0]-p[0])**2+(q_[1]-p[1])**2)
        return out
    o=dirz();c+=F['P0',1,'P0',0]*o['P0P0']+F['P1',1,'P0',0]*o['P0P1']+F['P1',1,'P1',0]*o['P1P1']+F['B1',1,'P1',0]*o['P1B1']
    DL,DM=2*(tan(phi/2)-yl),2*(tan(phi/2)-ye)
    print('left rotation %s;  (D_mid-D_left)=%s, axial sum of next-level D=%s, difference %s'%(mp.nstr(sl,3),mp.nstr(DM-DL,12),mp.nstr(2*c,12),mp.nstr(DM-DL-2*c,3)))
