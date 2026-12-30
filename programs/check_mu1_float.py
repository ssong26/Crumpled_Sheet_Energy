"""Plain floating-point re-check of Lemma 5 (doubling unit, length ratio 1). NOT part of the proof; numpy only.
Written separately from certify_mu1.py: here the sheet is a graph W over a triangulated strip, and the residual at a vertex is
half the signed area of the polygon of facet gradients."""
import numpy as np
bulk=lambda i:(0.,i+.5,(i+.5)**2/2-1/24)
def vertex(rows,name,j):
    """scaled coordinates in the frame of row 0"""
    x0,y0,x1,y1=rows[j]
    if name=='A':x,y,w=x0,y0,0.                                  # P0, on face A
    elif name=='P':x,y,w=x1,y1,13/12-x1/16+(y1-1.5)              # P1, in the plane of trapezoid 1
    else:x,y,w=bulk(name)
    return np.array([x+j,y/2**j,w/4**j])
def grad(rows,*v):
    p=[vertex(rows,*q) for q in v];M=np.array([p[1]-p[0],p[2]-p[0]]);return np.linalg.solve(M[:,:2],M[:,2])
area=lambda P:.5*sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(P,P[1:]+P[:1]))
def segment(rows,j):                                             # facet gradients between rows j and j+1
    g=lambda *v:grad(rows,*v);A,P=('A',j),('P',j);a,p,b1,b2=('A',j+1),('P',j+1),(1,j+1),(2,j+1)
    return dict(t0=g(A,a,p),t1=g(A,p,P),t2=g(P,p,b1),q1=g(P,b1,b2),t3=g((1,j),b2,(3,j+1)),q2=g((1,j),(3,j+1),(4,j+1)))
def residual(rows,last=False):
    z=np.zeros(2);L=segment(rows,-1)
    if last:                                                     # beyond row 0 a cylinder: gradients (0, slope of the cross-section)
        s=lambda u,v:np.array([0,(vertex(rows,v,0)[2]-vertex(rows,u,0)[2])/(vertex(rows,v,0)[1]-vertex(rows,u,0)[1])])
        a,b,c=s('A','P'),s('P',1),s(1,2);return np.array([area([z,a,L['t0']]),area([a,b,L['t2'],L['t1'],L['t0']]),area([b,c,L['q1'],L['t2']])])
    R=segment(rows,0)
    return np.array([area([z,R['t0'],R['t1'],L['t0']]),area([R['t1'],R['t2'],R['q1'],L['t2'],L['t1'],L['t0']]),area([R['q1'],R['t3'],R['q2'],L['q1'],L['t2']])])
def jac(f,x,h=1e-6):return np.array([(f(x+h*e)-f(x-h*e))/(2*h) for e in np.eye(len(x))]).T
def newton(f,x):
    for _ in range(50):
        d=np.linalg.solve(jac(f,x),f(x));x=x-d
        if abs(d).max()<1e-13:break
    return x
full=lambda q:[-.25,*q]
if __name__=='__main__':
    q=newton(lambda x:residual({k:full(x) for k in(-1,0,1)}),np.array([-.1,.32,.57]));print('(i)   Y0,xi1,Y1 =',q)
    F=lambda s:residual({-1:full(s[:3]),0:full(s[3:6]),1:full(s[6:])});J=jac(F,np.tile(q,3))
    M=np.zeros((6,6));M[:3]=-np.linalg.solve(J[:,:3],J[:,3:]);M[3:,:3]=np.eye(3)
    print('(ii)  det dE/dq^(j-1) =',np.linalg.det(J[:,:3]),' |eigenvalues| =',np.sort(abs(np.linalg.eigvals(M)))[::-1].round(4),'(<1: some norm contracts)')
    rows=[[-.3,-.38,.13,.45]];x=newton(lambda x:residual({-1:full(x),0:rows[0]},True),np.array([-.2,.1,.52]));rows.append(full(x))
    for k in range(48):
        x=newton(lambda x:residual({-1:full(x),0:rows[-1],1:rows[-2]}),x);rows.append(full(x))
    print('(iii) rows J-1..J-4:',np.round([r[1:] for r in rows[1:5]],5).tolist(),' row J-49 minus q* =',abs(np.array(rows[-1][1:])-q).max())
    def twice(a):
        r={0:rows[a],1:rows[a-1]};A,P=('A',0),('P',0);T=[(A,('A',1),('P',1)),(A,('P',1),P),(P,('P',1),(1,1)),(P,(1,1),(2,1)),(P,(2,1),(1,0))];m=[]
        for t in T:u,v,w=[vertex(r,*n)[:2] for n in t];m.append((v-u)[0]*(w-u)[1]-(v-u)[1]*(w-u)[0])
        return min(m)
    print('      min 2*facet area, all rows:',min(twice(a) for a in range(1,len(rows))))
    S={k:full(q) for k in range(-1,2)}
    nb={'A':[('A',-1),('A',1),('P',1),('P',0)],'P':[('A',-1),('P',-1),('A',0),('P',1),(1,1),(1,0)],1:[('P',-1),('P',0),(2,1),(3,1),(2,0)]}
    l={'A':(-.0087,.1132),'P':(-.0673,.4224),1:(-.1134,1.9322)}
    ten={'A':(1.116,1,.05,.0648),'P':(1,1.289,.5,2,2,.6245),1:(5.528,5.368,1,1,7)}
    for v in nb:
        d=np.array([vertex(S,*n)-vertex(S,v,0) for n in nb[v]]);print('(iv)(vi)',{'A':'P0','P':'P1',1:'B1'}[v],'W-l at the neighbours:',(d[:,2]-d[:,:2]@l[v]).round(4),' sum of forces:',(np.array(ten[v])@d[:,:2]).round(4))
    pts=[vertex(S,n,j)[0] for n in('A','P',1) for j in(0,1)];print('(v)   xi of rows 0,1:',np.round(pts,4));o=[]
    for a,b in[('A','A'),('A','P'),('P','P'),('P',1),(1,2),(1,3),(2,4),(2,5)]:
        u,v=vertex(S,a,0),vertex(S,b,1);o.append(u[1]+(.54-u[0])/(v[0]-u[0])*(v[1]-u[1]))
    print('      Y at xi=0.54:',np.round(o,4),' min gap',np.diff(o).min().round(4))
    R=segment(S,0);L=segment(S,-1);n=np.linalg.norm;z=np.zeros(2)
    print('(i)   scaled folds P0P0\',P0P1\',P1P1\',P1B1\',P0P1,P1B1:',[round(float(n(a-b)),4) for a,b in((z,R['t0']),(R['t0'],R['t1']),(R['t1'],R['t2']),(R['t2'],R['q1']),(R['t1'],L['t0']),(R['q1'],L['t2']))])
