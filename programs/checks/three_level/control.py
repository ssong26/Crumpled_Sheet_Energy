"""control: does the crossing test report a sheet that does cross itself?  Move the tip of one hole sideways by k hole radii."""
import assemble3 as A
from mpmath import mpf
S=A.Sheet(*A.miura_patch(mpf(65),mpf(35),1,1));S=A.step(S,4,mpf('1e-2'),lambda *a:None);S=A.step(S,4,mpf('1e-3'),lambda *a:None)
tips=[v for v in S.I if len(S.nb[v])>4]
for k in('0','0.5','3','10'):
    X=dict(S.X);v=tips[3];w=S.nb[v][0];d=A.sub(X[w],X[v]);S.X[v]=A.add(X[v],A.mul(mpf(k),d));r=A.direct(S,lambda *a:None);print('tip moved by',k,'radii: stars that fail',r[0],' crossing facet pairs',len(r[2]),flush=True);S.X=X
