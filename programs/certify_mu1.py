"""Ball-arithmetic certificate for the equal-length doubling unit (length ratio 1 per doubling). Needs python-flint only (no numpy, no scipy).
Row j: vertex = (j+xi, 2^-j Y, 4^-j W).  P0=(xi0,Y0,0), P1=(xi1,Y1,W1) on the plane of trapezoid 1, B_i=(0,i+1/2,(i+1/2)^2/2-1/24).
A row is z=(xi0,Y0,xi1,Y1); xi0=-1/4 except in the last row."""
from math import inf, nextafter
from flint import arb, fmpq, arb_mat, ctx
ctx.prec=900
Q=lambda p,q=1:arb(fmpq(p,q))
class D:
    __slots__=("v","d")
    def __init__(s,v,d):s.v=v;s.d=d
    def __add__(a,b):return D(a.v+b.v,[x+y for x,y in zip(a.d,b.d)]) if isinstance(b,D) else D(a.v+b,a.d)
    __radd__=__add__
    def __neg__(a):return D(-a.v,[-x for x in a.d])
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return (-a)+b
    def __mul__(a,b):return D(a.v*b.v,[x*b.v+a.v*y for x,y in zip(a.d,b.d)]) if isinstance(b,D) else D(a.v*b,[x*b for x in a.d])
    __rmul__=__mul__
    def inv(a):i=1/a.v;return D(i,[-x*i*i for x in a.d])
    def __truediv__(a,b):return a*b.inv() if isinstance(b,D) else a*(1/arb(b))
    def __rtruediv__(a,b):return a.inv()*b
XI=Q(-1,4)
W1=lambda x,Y:Q(13,12)-x*Q(1,16)+(Y-Q(3,2))
def pt(R,v):
    n,j=v;b=arb(2)**(-j)
    if n=='P0':z=R[j];return (z[0]+j,z[1]*b,arb(0))
    if n=='P1':z=R[j];return (z[2]+j,z[3]*b,W1(z[2],z[3])*b*b)
    i=int(n[1:]);return (arb(j),Q(2*i+1,2)*b,(Q((2*i+1)**2,8)-Q(1,24))*b*b)
sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
def grad(a,b,c):
    u,v=sub(b,a),sub(c,a);cr=u[0]*v[1]-u[1]*v[0];return ((u[2]*v[1]-v[2]*u[1])/cr,(u[0]*v[2]-v[0]*u[2])/cr)
wedge=lambda p,q:p[0]*q[1]-p[1]*q[0]
def loop(l):
    s=arb(0)
    for i in range(len(l)):s=s+wedge(l[i],l[(i+1)%len(l)])
    return s
def E(R,prism=False):
    """twice the signed areas of the gradient polygons at P0,P1,B1 of row 0"""
    p=lambda n,j:pt(R,(n,j));g=lambda *f:grad(*[p(*q) for q in f]);z=(arb(0),arb(0))
    a0=g(('P0',-1),('P0',0),('P1',0));a1=g(('P0',-1),('P1',0),('P1',-1));a2=g(('P1',-1),('P1',0),('B1',0));a3=g(('B1',-1),('B1',0),('B2',0))
    if prism:
        s=lambda a,b:(arb(0),(p(b,0)[2]-p(a,0)[2])/(p(b,0)[1]-p(a,0)[1]));b1,b3,b5=s('P0','P1'),s('P1','B1'),s('B1','B2')
        return [loop([z,b1,a0]),loop([b1,b3,a2,a1,a0]),loop([b3,b5,a3,a2])]
    b0=g(('P0',0),('P0',1),('P1',1));b1=g(('P0',0),('P1',1),('P1',0));b2=g(('P1',0),('P1',1),('B1',1));b3=g(('B1',0),('B1',1),('B2',1));b4=g(('B1',0),('B2',1),('B3',1));b5=g(('B2',0),('B3',1),('B4',1))
    return [loop([z,b0,b1,a0]),loop([b1,b2,b3,a2,a1,a0]),loop([b3,b4,b5,a3,a2])]
mid=lambda a:a.mid()
# floats rounded outward: up is a true upper bound of |a|, lo a true lower bound of a
up=lambda a:nextafter(float(abs(a).upper()),inf)
lo=lambda a:nextafter(float(a.lower()),-inf)
def inverse(A):
    n=len(A);C=arb_mat([[mid(q) for q in r] for r in A]).inv();return arb_mat([[mid(C[i,k]) for k in range(n)] for i in range(n)])
def krawczyk(F,x0,rad):
    n=len(x0);var=lambda x:[D(a,[arb(int(i==k)) for k in range(n)]) for i,a in enumerate(x)];x=[arb(a) for a in x0];rad=arb(rad)
    for _ in range(60):
        r=F(var(x));C=inverse([q.d for q in r]);dx=C*arb_mat([[mid(q.v)] for q in r]);x=[mid(a-dx[i,0]) for i,a in enumerate(x)]
        if max(up(dx[i,0]) for i in range(n))<1e-200:break
    r=F(var(x));C=inverse([q.d for q in r]);f=C*arb_mat([[q.v] for q in r]);box=[a+rad*arb(0,1) for a in x];G=C*arb_mat([q.d for q in F(var(box))])
    for i in range(n):
        k=abs(f[i,0])+sum((abs(arb(int(i==m))-G[i,m]) for m in range(n)),arb(0))*rad;assert k<rad,(k,rad)
    return box
F3=[[('P0',0),('P0',1),('P1',1)],[('P0',0),('P1',1),('P1',0)],[('P1',0),('P1',1),('B1',1)],[('P1',0),('B1',1),('B2',1)],[('P1',0),('B2',1),('B1',0)]]
def facets(R):
    r=[]
    for t in F3:u,v=sub(pt(R,t[1]),pt(R,t[0])),sub(pt(R,t[2]),pt(R,t[0]));r.append(lo(u[0]*v[1]-u[1]*v[0]))
    return min(r)
def turn(R,a,b,c):u,v=sub(pt(R,b),pt(R,a)),sub(pt(R,c),pt(R,b));return u[0]*v[1]-u[1]*v[0]
def quad(R):       # the quadrilateral P1 B1' B2' B1 has four convex corners
    q=[('P1',0),('B1',1),('B2',1),('B1',0)];return min(lo(turn(R,q[i],q[(i+1)%4],q[(i+2)%4])) for i in range(4))
def corners(R):    # rows 0,1,2: face A (Y below the chain P0) turns convexly at P0 of row 1
    return lo(-turn(R,('P0',0),('P0',1),('P0',2))),quad(R)
if __name__=="__main__":
    full=lambda q:[XI,q[0],q[1],q[2]]
    S=krawczyk(lambda x:E({k:full(x) for k in(-1,0,1)}),[-.1019,.3238,.5689],arb(10)**-230);RS=full(S);RR={k:RS for k in range(-2,3)}
    print("(A) xi0=-1/4; Y0,xi1,Y1 =",[a.str(14) for a in S],"2*facet area >= %.4f"%facets(RR))
    c1,c2=corners(RR);cv=[(c1,c2)]
    assert facets(RR)>.306 and all(abs(a-Q(b,10**5))<Q(1,10**5) for a,b in zip(S,(-10192,32380,56895)))
    # (B) backward recursion (q^j,q^{j+1}) -> (q^{j-1},q^j) contracts in a fixed norm |s|_T=max|(T s)_i| on R^6
    def ev(rad,T=None):          # Jacobian of E w.r.t. (q-1,q0,q1) over the box |T(q0,q1)|<=rad and |q-1|<=sup of |q| there
        if T is None:qv=[S]*3;r3=[arb(0)]*3
        else:
            Ti=T.inv();ra=[sum((abs(Ti[i,m]) for m in range(6)),arb(0))*rad for i in range(6)];r3=[ra[i].max(ra[i+3]) for i in range(3)]
        qv=[[D(S[i]+arb(0,1)*r3[i],[arb(int(m==3*k+i)) for m in range(9)]) for i in range(3)] for k in range(3)]
        return E({k-1:full(qv[k]) for k in range(3)})
    e=ev(0);A=arb_mat([q.d[:3] for q in e]);C=inverse([q.d[:3] for q in e]);BC=C*arb_mat([q.d[3:] for q in e])
    # the norm: a fixed rational matrix T, found from a scaled Schur form of the floating-point derivative; any invertible T is admissible
    T=arb_mat([[Q(a,10**9) for a in r] for r in [[6265990, -16148931, -2113591, 21164080, -54544811, -7138888], [64506427, -80577636, -25225273, 215821027, 129143142, -100531013], [-34493231, 103635423, 26958215, 97121738, -9109279, 84837020], [-90491151, -341418215, -98762871, 31694539, 56882961, 381485507], [-407642622, -317991950, 1000000000, 35283093, 39431463, -131209920], [977369666, 684532, 447309066, -84595240, 15725260, 352939366]]]);assert not T.det().contains(0);Ti=T.inv()
    ok=None
    for e10 in range(3,16):
        rad=Q(1,10**e10)          # exact decimal radius
        try:
            J=ev(rad,T);G=C*arb_mat([q.d[:3] for q in J]);H=C*arb_mat([q.d[3:] for q in J])
            a=max(sum((abs(G[i,k]-int(i==k)) for k in range(3)),arb(0)) for i in range(3))
            assert a<Q(1,2)
            # exact derivative of the recursion: -(CA)^-1 (CB|CC)
            Mx=arb_mat(6,6);N=G.inv()*H
            for i in range(3):
                for k in range(6):Mx[i,k]=-N[i,k]
                Mx[i+3,i]=arb(1)
            Z=T*Mx*Ti;b=max(up(sum((abs(Z[i,k]) for k in range(6)),arb(0))) for i in range(6))
        except (AssertionError,ZeroDivisionError):print("(B) box 1e-%d: no"%e10);continue
        print("(B) box |T(s-s*)|<=1e-%d: contraction <= %.4f  (|I-CA|<=%.3f)"%(e10,b,up(a)))
        if e10>=6 and arb(b)<Q(795,1000):ok=(rad,b);break
    assert ok;RAD=ok[0]
    # (C) end rows: last row fixed, then a cross-section that no longer changes
    zJ=[Q(-3,10),Q(-38,100),Q(13,100),Q(45,100)];rows=[zJ];x0=[-.2,.2,.53];mn=9
    dev=lambda a,b:T*arb_mat([[p-q] for r in(a,b) for p,q in zip(r[1:],S)])
    for k in range(60):
        rr=arb(10)**(-225)*arb(1000)**k
        x=krawczyk(lambda x:E({-1:full(x),0:rows[-1]} if k==0 else {-1:full(x),0:rows[-1],1:rows[-2]},k==0),x0,rr);x0=[mid(a) for a in x];rows.append(full(x))
        mn=min(mn,facets({0:rows[-1],1:rows[-2]}))
        cv.append(corners({0:rows[-1],1:rows[-2],2:rows[-3]}) if k else (9,quad({0:rows[-1],1:rows[-2]})))
        if k<4:print("(C) row J-%d:"%(k+1),[a.str(6) for a in rows[-1]])
        if k:
            t=dev(rows[-1],rows[-2]);nrm=max(up(t[i,0]) for i in range(6))
            if arb(nrm)<RAD/2:print("(C) row J-%d: |T(s-s*)|<=%.1e, inside the box"%(k+1,nrm),"radius of enclosure %.0e"%up(rr));break
    else:raise AssertionError
    print("    2*facet area, end rows >= %.4f"%mn);assert mn>.306 and k==48
    c1,c2=min(c[0] for c in cv),min(c[1] for c in cv);print("(C) corners of face A at P0 >= %.4f, of the quadrilateral >= %.4f (q* and the end rows)"%(c1,c2));assert c1>.02 and c2>.1
    # (D) positive equilibrium at every vertex of a row (paper directions in scaled coordinates)
    B=lambda i,j:('B%d'%i,j);P=lambda v:pt(RR,v)
    nb={'P0':[('P0',-1),('P0',1),('P1',1),('P1',0)],'P1':[('P0',-1),('P1',-1),('P0',0),('P1',1),('B1',1),('B1',0)],'B1':[('P1',-1),('P1',0),B(2,1),B(3,1),B(2,0)],
        'B2':[('B1',-1),('B1',0),B(4,1),B(5,1),B(3,0)],'B3':[('B1',-1),('B2',0),B(6,1),B(7,1),B(4,0)]}
    # prescribed positive forces; the two entries None are solved for.  bulk: right creases 1 each, left 2, triangle base 6, trapezoid top 6-+...
    def solve(n,f):
        d=[sub(P(q),P((n,0)))[:2] for q in nb[n]];k=[i for i,a in enumerate(f) if a is None];r=[sum((arb(a)*q[c] for a,q in zip(f,d) if a is not None),arb(0)) for c in(0,1)]
        u,v=d[k[0]],d[k[1]];de=u[0]*v[1]-u[1]*v[0];s=[(-r[0]*v[1]+r[1]*v[0])/de,(-u[0]*r[1]+u[1]*r[0])/de];f=[arb(a) if a is not None else None for a in f];f[k[0]],f[k[1]]=s;return f
    b2=solve('B2',[None,None,1,1,6]);b3=solve('B3',[None,6,1,1,None])
    out={'B2':b2,'B3':b3,'B1':solve('B1',[None,None,1,1,b2[1]]),'P0':solve('P0',[None,1,Q(1,20),None]),'P1':solve('P1',[1,None,Q(1,2),2,2,None])}
    for n,f in out.items():print("(D) tensions/length at",n,[a.str(4) for a in f]);assert all(a>Q(1,100) for a in f)
    assert abs(b2[0]-b3[0])<1e-9 and abs(b3[4]-b2[1])<1e-9
    # (E) W(v)-W(0)-l.v>0 for all neighbours, l as listed
    L={'P0':(-87,1132),'P1':(-673,4224),'B1':(-1134,19322)}      # units 1e-4, as printed in Lemma 5(iv)
    for n in('P0','P1','B1'):
        v=[sub(P(q),P((n,0))) for q in nb[n]];a,b=Q(L[n][0],10**4),Q(L[n][1],10**4)
        m=[x[2]-a*x[0]-b*x[1] for x in v];assert all(q>dict(P0=Q(28,10**4),P1=Q(88,1000),B1=Q(67,1000))[n] for q in m);print("(E)",n,"min %.5f"%min(lo(q) for q in m))
    d4=2*S[1];print("(G) determinant of the row-1 system, 2 xi1 =",d4.str(6));assert d4>Q(6,10)
    # (F) fold sizes, and the hole boundary at xi=0.54 in segment 0
    g=lambda *f:grad(*[P(q) for q in f]);G=[(arb(0),arb(0)),g(('P0',0),('P0',1),('P1',1)),g(('P0',0),('P1',1),('P1',0)),g(('P1',0),('P1',1),('B1',1)),g(('P1',0),('B1',1),('B2',1))]
    n2=lambda p,q:((p[0]-q[0])**2+(p[1]-q[1])**2).sqrt();fo=[n2(a,b) for a,b in zip(G,G[1:])]+[n2(G[2],g(('P0',-1),('P0',0),('P1',0))),n2(G[4],g(('P1',-1),('P1',0),('B1',0)))]
    print("(F) folds P0P0',P0P1',P1P1',P1B1',P0P1,P1B1:",[a.str(4) for a in fo]);assert all(a>Q(16,1000) for a in fo)
    X=Q(54,100);cr=[]
    for a,b in [(('P0',0),('P0',1)),(('P0',0),('P1',1)),(('P1',0),('P1',1)),(('P1',0),('B1',1)),(('B1',0),('B2',1)),(('B1',0),('B3',1)),(('B2',0),('B4',1)),(('B2',0),('B5',1))]:
        p,q=P(a),P(b);assert p[0]<Q(33,100) and q[0]>Q(74,100);cr.append(p[1]+(X-p[0])/(q[0]-p[0])*(q[1]-p[1]))
    gp=[lo(b-a) for a,b in zip(cr,cr[1:])];print("(F) ordinates at xi=0.54:",[a.str(4) for a in cr],"min gap %.3f"%min(gp));assert min(gp)>.11
    # (C) corners for all remaining rows, i.e. for any rows in the box |T(s-s*)|<=1e-6 of (B); it contains (q^(J-49),q^(J-48)) and is invariant
    ni=max(up(sum((abs(Ti[i,k]) for k in range(6)),arb(0))) for i in range(6));assert ni<17
    W=lambda:[XI]+[S[i]+arb(0,1)*Q(17,10**6) for i in range(3)]
    c1,c2=corners({0:W(),1:W(),2:W()});print("(C) the same corners for rows in the box: >= %.4f, >= %.4f"%(c1,c2));assert c1>.02 and c2>.1
    # (H) in every row the chain P0,P1,B1 is increasing in Y (all end rows, q* and the box of (B))
    assert all(z[1]<z[3]-Q(3,10) and z[3]<Q(3,2)-Q(3,10) for z in rows+[RS,W()]);print("(H) Y0 < Y1 < 3/2 in all rows, with margin 0.3")
    print("ALL CHECKS PASSED")
