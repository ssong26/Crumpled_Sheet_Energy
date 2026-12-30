"""Do the circular cones of Lemma 8 exist in cells of any aspect ratio a=t/l?
Limit unit of Lemma 5, rows 0,1 (all rows alike).  For each crease with scaled vector (X,Y): gradient jump = c*(-Y,X), true fold = c*theta*|E|/l,
|E|^2=l^2X^2+t^2Y^2, rotation = s*|tau-tau'|*theta^2*a, so rotation/(s*fold^2) = |dtau|/(c^2(X^2/a+aY^2)) <= |dtau|/(2c^2|XY|).
c is computed from the facets, not assumed.  Also solves the tangent circular cone (spherical trigonometry) for true angles.  Floating point."""
from mpmath import *
mp.dps=50
Y0,x1,Y1=mpf('-0.10192306659103'),mpf('0.32380260304057'),mpf('0.56894594391222')
def V(n,j):
    k=mpf(2)**-j
    if n=='P0':p=(mpf(-1)/4,Y0,mpf(0))
    elif n=='P1':p=(x1,Y1,mpf(13)/12-x1/16+Y1-mpf(3)/2)
    else:i=int(n[1:]);p=(mpf(0),i+mpf(1)/2,(i+mpf(1)/2)**2/2-mpf(1)/24)
    return (j+p[0],p[1]*k,p[2]*k*k)
def grad(A,B,C):
    a,b=[(Q[0]-A[0],Q[1]-A[1],Q[2]-A[2]) for Q in(B,C)];d=a[0]*b[1]-a[1]*b[0];return ((a[2]*b[1]-b[2]*a[1])/d,(a[0]*b[2]-b[0]*a[2])/d)
A=(mpf(0),mpf(0))
v=lambda n,j:V(n,j)
tri1=grad(v('P0',0),v('P1',0),v('P1',1));tri0=grad(v('P0',0),v('P0',1),v('P1',1));tri2=grad(v('P1',0),v('P1',1),v('B1',1))
q=grad(v('P1',0),v('B1',1),v('B2',1));T=grad(v('B1',0),v('B2',1),v('B3',1));Q=grad(v('B1',0),v('B3',1),v('B4',1))
up=grad(v('P0',-1),v('P0',0),v('P1',0)) ;ub=grad(v('P1',-1),v('P1',0),v('B1',0));uq=grad(v('P1',-1),v('B1',0),v('B2',0));uT=grad(v('B1',-1),v('B2',0),v('B3',0))
# crease: name, ends, tau at each end (rows of Lemma 5(vi)), facets either side
L=[('P0-P0+',('P0',0),('P0',1),1,mpf('1.116'),A,tri0),('P0-P1+',('P0',0),('P1',1),mpf('.05'),1,tri0,tri1),
 ('P1-P1+',('P1',0),('P1',1),2,mpf('1.289'),tri1,tri2),('P1-B1+',('P1',0),('B1',1),2,mpf('5.528'),tri2,q),
 ('B-B+',('B1',0),('B2',1),1,2,q,T),('B-B+2',('B1',0),('B3',1),1,2,T,Q)]
S=[('P0P1',('P0',0),('P1',0),mpf('.0648'),mpf('.5'),up,tri1),('P1B1',('P1',0),('B1',0),mpf('.6245'),mpf('5.368'),ub,q)]
def sig(g,p):
    r=atan(sin(g)*cot(p/2));om=atan2(sin(g),cos(g)*sin(r));return 2*g-2*om*sin(r)
s=mpf(10)**-6;th=mpf(10)**-3;avals=[mpf(10)**k for k in range(-6,7)]
bad=0;W=0
for nm,u,w,tu,tw,f1,f2 in L+S:
    p,r=V(*u),V(*w);X,Y=r[0]-p[0],r[1]-p[1];jx,jy=f2[0]-f1[0],f2[1]-f1[1]
    c=sqrt((jx*jx+jy*jy)/(X*X+Y*Y));chk=abs(jx*X+jy*Y)
    same=(nm,u,w,tu,tw,f1,f2) in S
    dt={'both':abs(tu-tw/(1 if same else 8))}
    if not same:dt['far end 0']=mpf(tu)
    for kind,d in dt.items():
        bound=d/(2*c*c*abs(X*Y));out=[]
        for a in avals:
            t=th if a<1 else th/a   # keep theta, theta*a <= 1e-3
            fold=2*atan(c*t*sqrt(X*X+a*a*Y*Y)/2);need=s*d*t*t*a
            ok=sig(pi/3,fold)>need;bad+=not ok;out.append(need/(s*fold*fold))
        W=max(W,max(out));print('%-7s %-10s X=%s Y=%s c=%s (jump.crease=%s)  max over a of rot/(s fold^2)=%s  bound %s'%(nm,kind,nstr(X,4),nstr(Y,4),nstr(c,5),nstr(chk,2),nstr(max(out),4),nstr(bound,4)))
print('bulk same-row creases: X=0 but tau equal at both ends (cylinder).  cones that fail to exist (s=1e-6, a=1e-6..1e6):',bad,' worst ratio',nstr(W,4))
