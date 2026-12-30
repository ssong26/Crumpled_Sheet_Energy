"""Check of the obliqueness condition (N) for holes (150 digits, float check, not part of the proof).
Q_E := |alpha|/mu^2, mu^2=alpha^2+a^2 beta^2 (a<=1; roles exchanged for a>=1), scaled direction (alpha,beta) of unit length.
span := (axial variation of Gamma across the bundle of E)/(rho |E|); a row spacing Xi rho|E| can only absorb it if span <= C.
1) the counterexample to the hole lemma without (N): Q ~ 1/a, span ~ 1/a.  2) unit vertices: Q bounded.  3) new vertices of holes at unit vertices, holes punched there again."""
import sys
from aniso_hole import *
def scaled(G,l,t,th):
    S=[]
    for g in G:
        s=[g[0]/l,g[1]/t,g[2]/(th*t)];n=sqrt(s[0]**2+s[1]**2);S.append([x/n for x in s])
    return S
def Q(s,a):
    al,be=abs(s[0]),abs(s[1])
    if a>1:al,be,a=be,al,1/a
    return al/(al**2+a**2*be**2)
def punch(G,l,t,th,rho,N,shift=(0,0)):
    a=t/l;S=scaled(G,l,t,th);n=len(G);mg,lt=tilt(S);sg=1
    if mg<=0:S2=[[x,y,-w] for x,y,w in S];mg,lt=tilt(S2);sg=-1
    if mg<=0:return None
    lt=[lt[0]+shift[0]*mg,lt[1]+shift[1]*mg];nu=unit([-mpf(lt[0])*th*t/l,-mpf(lt[1])*th,mpf(1)])
    if sg<0:nu=[nu[0],nu[1],-nu[2]]
    e,err=paper(G);E=[sqrt((l*s[0])**2+(t*s[1])**2+(th*t*s[2])**2) for s in S]
    F=[[float(s[0]),float(s[1])] for s in S]
    r=linprog([0]*n+[-1],A_eq=[[f[0] for f in F]+[0],[f[1] for f in F]+[0],[1]*n+[0]],b_eq=[0,0,1],A_ub=[[-float(i==k) for i in range(n)]+[1] for k in range(n)],b_ub=[0]*n,bounds=[(0,1)]*n+[(None,None)])
    if -r.fun<=0:return None
    c0=rho*th**2*a;D=[c0*mpf(x)*q for x,q in zip(r.x[:n],E)];x=r.x[:n]
    k1,k2=max(((i,j) for i in range(n) for j in range(i)),key=lambda p:abs(F[p[0]][0]*F[p[1]][1]-F[p[0]][1]*F[p[1]][0])*min(x[p[0]],x[p[1]]))
    sx=sum(D[k]*e[k][0] for k in range(n) if k not in(k1,k2));sy=sum(D[k]*e[k][1] for k in range(n) if k not in(k1,k2));de=e[k1][0]*e[k2][1]-e[k1][1]*e[k2][0]
    D[k1]=(-sx*e[k2][1]+sy*e[k2][0])/de;D[k2]=(-e[k1][0]*sy+e[k1][1]*sx)/de
    if min(D)<=0:return None
    lines=[];ui=[mpf(0)]*2
    for k in range(n):
        g=G[k];f0=unit(sub(G[k-1],mul(dot(G[k-1],g),g)));f1=unit(sub(G[(k+1)%n],mul(dot(G[(k+1)%n],g),g)));t0=mul(mpf(-1),f0);ph=acos(dot(t0,f1));nn=unit(sub(f1,mul(cos(ph),t0)))
        R=D[k]/(2*tan(ph/2)-2*N*tan(ph/2/N));ek=e[k];ep=perp(ek);side=2*R*tan(ph/2/N);yy=-R*tan(ph/2)+side/2;pos=mul(yy,t0)
        for q_ in range(N):
            lines.append((add(ui,mul(yy,ep)),ek,pos,g));al=(q_+1)*ph/N;pos=add(pos,mul(side,add(mul(cos(al),t0),mul(sin(al),nn))));yy+=side
        ui=add(ui,mul(-D[k],ep))
    c=mul(th*t,nu);V=[];M=len(lines)
    for p0,ek,A,g in lines:
        q_=sub(A,c);z=(dot(q_,q_)-dot(p0,p0))/(2*(dot(ek,p0)-dot(g,q_)));V.append((add(p0,mul(z,ek)),add(A,mul(z,g)),ek,g,z))
    star=all(v[4]>0 for v in V) and all(V[i-1][0][0]*V[i][0][1]-V[i-1][0][1]*V[i][0][0]>0 for i in range(M))
    info=[]
    for k in range(n):
        zz=[V[k*N+i][4] for i in range(N)];info.append((float(Q(S[k],a)),float((max(zz)-min(zz))/(rho*E[k]))))
    if not star:return dict(star=False,info=info)
    new=[[unit(sub(v[1],c)) for v in V]]+[[unit(sub(V[(i+1)%M][1],V[i][1])),unit(sub(c,V[i][1])),unit(sub(V[i-1][1],V[i][1])),V[i][3]] for i in range(M)]
    return dict(star=True,info=info,new=new,G=G)
def start(S,a,big):
    l,t=(mpf(1),mpf(a)) if a<=1 else (1/mpf(a),mpf(1));th=mpf(big)/max(1,mpf(a))
    mk=lambda q:[unit([l*mpf(s[0]),t*mpf(s[1]),th*t*(mpf(s[2])+(q if i==0 else 0))]) for i,s in enumerate(S)]
    q=mp.findroot(lambda q:paper(mk(q))[1]/(th**2*t/l),(mpf(0),mpf(10)**-3),tol=mpf(10)**-240);return mk(q),l,t,th
def noN(a,th):
    a,th=mpf(a),mpf(th);mk=lambda b:[unit([mpf(x),a*y,a*th*w]) for x,y,w in((1,0,1),(a,1,b),(-1,0,mpf('.1')),(1,-1,b))]
    b=mp.findroot(lambda b:paper(mk(b))[1]/(th**2*a),(mpf('.22'),mpf('.23')),tol=mpf(10)**-240);return mk(b),mpf(1),a,th
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='noN':
        for a in('1e-2','1e-4','1e-6','1e-8'):
            G,l,t,th=noN(a,'.01');r=punch(G,l,t,th,mpf('1e-12'),8);print('noN a',a,'crease 2: Q=%.3g span=%.3g'%r['info'][1],'others',['%.2g/%.2g'%x for i,x in enumerate(r['info']) if i!=1],flush=True)
    else:
        nm=mode;N=4
        for a in('1e-6','1e-3','1','1e3','1e6'):
            G,l,t,th=start(base(nm),mpf(a),.05);r=punch(G,l,t,th,mpf('1e-5'),N,(.13,.21))
            new=r['new'];o=[punch(g,l,t,th,mpf('1e-14'),N,(.13,.21)) for g in new];ok=[x for x in o if x and x['star']]
            S=[s for g in new for s in scaled(g,l,t,th)];print(nm,'a',a,'gen1 maxQ %.3g span %.3g'%(max(x[0] for x in r['info']),max(x[1] for x in r['info'])),'| new vertices: min|al| %.2g min|be| %.2g maxQ %.3g'%(min(abs(float(s[0])) for s in S),min(abs(float(s[1])) for s in S),max(float(Q(s,t/l)) for s in S)),'| gen2 star %d/%d max span %.3g'%(len(ok),len(o),max(x[1] for y in ok for x in y['info'])),flush=True)
